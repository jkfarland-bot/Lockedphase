module

public import LockedPhase.Prob.Chernoff

@[expose] public section

/-!
# The tail of the model series: Chernoff's upper bound and the forcing lower bound

For coordinates `f n : Fin 4 → ℝ` with mean zero and `|f n k| ≤ 1 / r n`, where `r` increases,
write `b n` for the largest value of `f n`, `A N = ∑_{n ≤ N} b n` and
`T N = ∑_{n > N} 1 / r n ^ 2`. Then, with `t = r N`,

* `P(Y ≥ W) ≤ exp(-t W + t A N + t² T N)` (Chernoff), and
* `P(Y ≥ A N - η) ≥ 4^{-(N+1)} (1 - T N / η²)` (force the first `N + 1` coordinates to their
  largest values; Chebyshev for the rest).
-/

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace LockedPhase

/-- The largest value of `f n`. -/
def top (f : ℕ → Fin 4 → ℝ) (n : ℕ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (f n)

/-- `A N = ∑_{n ≤ N} top f n`. -/
def Acc (f : ℕ → Fin 4 → ℝ) (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), top f n

/-- `T N = ∑_{n > N} 1 / r n ^ 2`. -/
def Tl (r : ℕ → ℝ) (N : ℕ) : ℝ := ∑' n, if N < n then 1 / r n ^ 2 else 0

lemma le_top (f : ℕ → Fin 4 → ℝ) (n : ℕ) (k : Fin 4) : f n k ≤ top f n :=
  Finset.le_sup' (f n) (Finset.mem_univ k)

lemma exists_top (f : ℕ → Fin 4 → ℝ) (n : ℕ) : ∃ k, f n k = top f n := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (f n)
  exact ⟨k, hk.symm⟩

lemma mgf_local_le_top (f : ℕ → Fin 4 → ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 4) * ∑ k, Real.exp (t * f n k) ≤ Real.exp (t * top f n) := by
  have : ∑ k : Fin 4, Real.exp (t * f n k) ≤ ∑ _k : Fin 4, Real.exp (t * top f n) :=
    Finset.sum_le_sum (fun k _ => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_top f n k) ht))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  linarith

lemma mgf_local_le_sq (g : Fin 4 → ℝ) (hg : ∑ k, g k = 0) {t m : ℝ} (ht : 0 ≤ t)
    (hm : ∀ k, |g k| ≤ m) (htm : t * m ≤ 1) :
    (1 / 4) * ∑ k, Real.exp (t * g k) ≤ Real.exp (t ^ 2 * m ^ 2) := by
  have hx : ∀ k, |t * g k| ≤ 1 := fun k => by
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left (hm k) ht).trans htm
  have hsq : ∀ k, (t * g k) ^ 2 ≤ t ^ 2 * m ^ 2 := fun k => by
    rw [mul_pow, ← sq_abs (g k)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hm k) 2) (sq_nonneg t)
  have hexp : ∀ k, Real.exp (t * g k) ≤ 1 + t * g k + t ^ 2 * m ^ 2 := fun k => by
    have := Real.abs_exp_sub_one_sub_id_le (hx k)
    have := (abs_le.mp this).2
    linarith [hsq k]
  calc (1 / 4) * ∑ k, Real.exp (t * g k)
      ≤ (1 / 4) * ∑ k, (1 + t * g k + t ^ 2 * m ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hexp k)) (by norm_num)
    _ = 1 + t ^ 2 * m ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hg]
        simp; ring
    _ ≤ Real.exp (t ^ 2 * m ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2 * m ^ 2)]


/-- The standing hypotheses on the coordinates and the scale `r`. -/
structure Hyp (f : ℕ → Fin 4 → ℝ) (r : ℕ → ℝ) : Prop where
  mean : ∀ n, ∑ k, f n k = 0
  pos : ∀ n, 0 < r n
  mono : StrictMono r
  bound : ∀ n k, |f n k| ≤ 1 / r n
  summ : Summable (fun n => 1 / r n ^ 2)

lemma Hyp.summable_sq {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (h : Hyp f r) :
    Summable (fun n => ∑ k, f n k ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg (fun k _ => sq_nonneg _))
    (fun n => ?_) (h.summ.mul_left 4)
  have : ∀ k, f n k ^ 2 ≤ 1 / r n ^ 2 := fun k => by
    rw [← sq_abs, one_div, ← inv_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by rw [← one_div]; exact h.bound n k) 2
  calc ∑ k, f n k ^ 2 ≤ ∑ _k : Fin 4, 1 / r n ^ 2 := Finset.sum_le_sum (fun k _ => this k)
    _ = 4 * (1 / r n ^ 2) := by simp

lemma Hyp.summable_Tl {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (h : Hyp f r) (N : ℕ) :
    Summable (fun n => if N < n then 1 / r n ^ 2 else 0) :=
  Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
    (fun n => by split_ifs <;> simp [sq_nonneg]) h.summ

lemma Hyp.sum_Ico_le_Tl {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (h : Hyp f r) (N M : ℕ) :
    ∑ n ∈ Finset.Ico (N + 1) (M + 1), 1 / r n ^ 2 ≤ Tl r N := by
  have hs := h.summable_Tl N
  calc ∑ n ∈ Finset.Ico (N + 1) (M + 1), 1 / r n ^ 2
      = ∑ n ∈ Finset.Ico (N + 1) (M + 1), (if N < n then 1 / r n ^ 2 else 0) := by
        refine Finset.sum_congr rfl (fun n hn => ?_)
        have hNn : N < n := by simp at hn; omega
        exact (ite_eq_left_of_eq_true _ _ (eq_true hNn)).symm
    _ ≤ Tl r N := hs.sum_le_tsum _ (fun n _ => by split_ifs <;> positivity)

/-- The product of the local moment generating functions, at `0 ≤ t ≤ r N`. -/
lemma Hyp.prod_mgf_le {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (h : Hyp f r) {N M : ℕ} (hNM : N ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (htr : t ≤ r N) :
    ∏ n ∈ Finset.range (M + 1), (1 / 4) * ∑ k, Real.exp (t * f n k) ≤
      Real.exp (t * Acc f N + t ^ 2 * Tl r N) := by
  rw [← Finset.prod_range_mul_prod_Ico _ (by omega : N + 1 ≤ M + 1), Real.exp_add]
  have hnn : ∀ n, 0 ≤ (1 / 4 : ℝ) * ∑ k, Real.exp (t * f n k) := fun n => by positivity
  apply mul_le_mul _ _ (Finset.prod_nonneg (fun n _ => hnn n)) (Real.exp_pos _).le
  · calc ∏ n ∈ Finset.range (N + 1), (1 / 4) * ∑ k, Real.exp (t * f n k)
        ≤ ∏ n ∈ Finset.range (N + 1), Real.exp (t * top f n) :=
          Finset.prod_le_prod₀ (fun n _ => hnn n) (fun n _ => mgf_local_le_top f n ht)
      _ = Real.exp (t * Acc f N) := by
          rw [← Real.exp_sum, Acc, Finset.mul_sum]
  · calc ∏ n ∈ Finset.Ico (N + 1) (M + 1), (1 / 4) * ∑ k, Real.exp (t * f n k)
        ≤ ∏ n ∈ Finset.Ico (N + 1) (M + 1), Real.exp (t ^ 2 * (1 / r n) ^ 2) := by
          refine Finset.prod_le_prod₀ (fun n _ => hnn n) (fun n hn => ?_)
          have hNn : N < n := by simp at hn; omega
          apply mgf_local_le_sq (f n) (h.mean n) ht (h.bound n)
          rw [mul_one_div, div_le_one (h.pos n)]
          exact htr.trans (h.mono hNn).le
      _ = Real.exp (t ^ 2 * ∑ n ∈ Finset.Ico (N + 1) (M + 1), 1 / r n ^ 2) := by
          rw [← Real.exp_sum, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl (fun n _ => ?_); ring
      _ ≤ Real.exp (t ^ 2 * Tl r N) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h.sum_Ico_le_Tl N M) (sq_nonneg t))

/-- Chernoff's bound at `0 ≤ t ≤ r N`. -/
theorem Hyp.measure_ge_le {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (h : Hyp f r) (N : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (htr : t ≤ r N) (W : ℝ) :
    P {ω | W ≤ Y f ω} ≤ ENNReal.ofReal (Real.exp (-(t * W) + t * Acc f N + t ^ 2 * Tl r N)) := by
  have := measure_ge_Y_le f h.mean h.summable_sq ht W
    (Real.exp (t * Acc f N + t ^ 2 * Tl r N))
    (eventually_atTop.mpr ⟨N, fun M hM => h.prod_mgf_le hM ht htr⟩)
  rw [← Real.exp_add] at this
  convert this using 3; ring

end LockedPhase
