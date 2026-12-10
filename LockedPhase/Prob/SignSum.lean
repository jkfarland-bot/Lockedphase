module

public import LockedPhase.Prob.Mod

@[expose] public section

/-!
# Second moment of a signed series on a flip-invariant event

Let `W = ∑_n c n · ε(ω n)` and let `B` be an event that every flip leaves unchanged. The cross terms
of `E[1_B W²]` vanish by the flip symmetry, so `E[1_B W²] ≤ P(B) ∑ c n²`, and Chebyshev's inequality
on `B` follows.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

noncomputable section

namespace LockedPhase

/-- The signed coordinates `c n · ε(z)`. -/
def fSign (c : ℕ → ℝ) (n : ℕ) (k : Fin 4) : ℝ := c n * eps k

lemma fSign_mean (c : ℕ → ℝ) (n : ℕ) : ∑ k, fSign c n k = 0 := by
  simp [fSign, eps, Fin.sum_univ_four, ← Finset.mul_sum]

lemma summable_fSign_sq {c : ℕ → ℝ} (hc : Summable (fun n => c n ^ 2)) :
    Summable (fun n => ∑ k, fSign c n k ^ 2) := by
  refine (hc.mul_left 2).congr (fun n => ?_)
  show 2 * c n ^ 2 = ∑ k, fSign c n k ^ 2
  simp only [fSign, Fin.sum_univ_four, eps, mul_pow]; norm_num; ring

lemma S_flipAt_of_lt (f : ℕ → Fin 4 → ℝ) {M m : ℕ} (h : M < m) (ω : ℕ → Fin 4) :
    S f M (flipAt m ω) = S f M ω := by
  simp only [S, X]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have : n ≠ m := by simp at hn; omega
  simp [flipAt, this]

/-- `E[1_B (∑_{n ≤ M} c n ε(ω n))²] ≤ P(B) ∑_{n ≤ M} c n²`. -/
lemma integral_indicator_S_sign_sq (c : ℕ → ℝ) {B : Set (ℕ → Fin 4)} (hB : MeasurableSet B)
    (hinv : ∀ n ω, flipAt n ω ∈ B ↔ ω ∈ B) (M : ℕ) :
    ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω * S (fSign c) M ω ^ 2 ∂P ≤
      (P B).toReal * ∑ n ∈ Finset.range (M + 1), c n ^ 2 := by
  have hmI : Measurable (B.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hB
  have hPB : ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω ∂P = (P B).toReal := by
    rw [integral_indicator hB]; simp [Measure.real]
  have hIX : ∀ m, ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω * X (fSign c) m ω ^ 2 ∂P ≤
      (P B).toReal * c m ^ 2 := by
    intro m
    have hle : ∀ ω, B.indicator (fun _ => (1 : ℝ)) ω * X (fSign c) m ω ^ 2 ≤
        c m ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      simp only [X, fSign, mul_pow]
      have := eps_sq_le (ω m)
      by_cases h : ω ∈ B <;> simp [h] <;> nlinarith [sq_nonneg (c m)]
    have hint : Integrable (fun ω => B.indicator (fun _ => (1 : ℝ)) ω * X (fSign c) m ω ^ 2) P :=
      ((memLp_X (fSign c) m 2).integrable_sq).bdd_mul hmI.aestronglyMeasurable (c := 1)
        (Eventually.of_forall (fun ω => by by_cases h : ω ∈ B <;> simp [h]))
    calc ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω * X (fSign c) m ω ^ 2 ∂P
        ≤ ∫ ω, c m ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω ∂P :=
          integral_mono hint (((integrable_const (1 : ℝ)).indicator hB).const_mul (c m ^ 2)) hle
      _ = (P B).toReal * c m ^ 2 := by rw [integral_const_mul, hPB, mul_comm]
  induction M with
  | zero =>
    simp only [S, zero_add, Finset.range_one, Finset.sum_singleton]
    exact hIX 0
  | succ M ih =>
    have hsplit : ∀ ω, S (fSign c) (M + 1) ω = S (fSign c) M ω + X (fSign c) (M + 1) ω := by
      intro ω; simp only [S]; rw [Finset.sum_range_succ]
    have hexp : ∀ ω, B.indicator (fun _ => (1 : ℝ)) ω * S (fSign c) (M + 1) ω ^ 2 =
        B.indicator (fun _ => (1 : ℝ)) ω * S (fSign c) M ω ^ 2 +
        2 * c (M + 1) * (B.indicator (fun _ => (1 : ℝ)) ω * S (fSign c) M ω * eps (ω (M + 1))) +
        B.indicator (fun _ => (1 : ℝ)) ω * X (fSign c) (M + 1) ω ^ 2 := by
      intro ω; rw [hsplit]; simp only [X, fSign]; ring
    have hcross : ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω * S (fSign c) M ω *
        eps (ω (M + 1)) ∂P = 0 := by
      apply integral_mul_eps_eq_zero (M + 1)
      intro ω
      rw [S_flipAt_of_lt _ (Nat.lt_succ_self M),
        show B.indicator (fun _ => (1 : ℝ)) (flipAt (M + 1) ω) = B.indicator (fun _ => 1) ω by
          by_cases h : ω ∈ B
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hinv _ _).mpr h)]
          · rw [Set.indicator_of_notMem h,
              Set.indicator_of_notMem (fun h' => h ((hinv _ _).mp h'))]]
    have hbS : ∀ N, Integrable (fun ω => B.indicator (fun _ => (1 : ℝ)) ω * S (fSign c) N ω ^ 2) P :=
      fun N => ((memLp_S (fSign c) N 2).integrable_sq).bdd_mul hmI.aestronglyMeasurable (c := 1)
        (Eventually.of_forall (fun ω => by by_cases h : ω ∈ B <;> simp [h]))
    have i2 : Integrable (fun ω => 2 * c (M + 1) * (B.indicator (fun _ => (1 : ℝ)) ω *
        S (fSign c) M ω * eps (ω (M + 1)))) P := by
      have h1 : Integrable (fun ω => S (fSign c) M ω * X (fSign c) (M + 1) ω) P :=
        (memLp_S (fSign c) M 2).integrable_mul (memLp_X (fSign c) (M + 1) 2)
      have h2 : Integrable (fun ω => B.indicator (fun _ => (1 : ℝ)) ω *
          (S (fSign c) M ω * X (fSign c) (M + 1) ω)) P :=
        h1.bdd_mul hmI.aestronglyMeasurable (c := 1)
          (Eventually.of_forall (fun ω => by by_cases h : ω ∈ B <;> simp [h]))
      by_cases hc0 : c (M + 1) = 0
      · simp [hc0]
      · refine (h2.const_mul (2)).congr (Eventually.of_forall (fun ω => ?_))
        simp only [X, fSign]; ring
    have i3 : Integrable (fun ω => B.indicator (fun _ => (1 : ℝ)) ω *
        X (fSign c) (M + 1) ω ^ 2) P :=
      ((memLp_X (fSign c) (M + 1) 2).integrable_sq).bdd_mul hmI.aestronglyMeasurable (c := 1)
        (Eventually.of_forall (fun ω => by by_cases h : ω ∈ B <;> simp [h]))
    simp_rw [hexp]
    rw [integral_add (f := fun ω => B.indicator (fun _ => (1 : ℝ)) ω * S (fSign c) M ω ^ 2 +
        2 * c (M + 1) * (B.indicator (fun _ => (1 : ℝ)) ω * S (fSign c) M ω * eps (ω (M + 1))))
        (g := fun ω => B.indicator (fun _ => (1 : ℝ)) ω * X (fSign c) (M + 1) ω ^ 2)
        ((hbS M).add i2) i3,
      integral_add (f := fun ω => B.indicator (fun _ => (1 : ℝ)) ω * S (fSign c) M ω ^ 2)
        (g := fun ω => 2 * c (M + 1) * (B.indicator (fun _ => (1 : ℝ)) ω * S (fSign c) M ω *
          eps (ω (M + 1)))) (hbS M) i2, integral_const_mul, hcross,
      mul_zero, add_zero, Finset.sum_range_succ, mul_add]
    exact add_le_add ih (hIX (M + 1))


/-- Chebyshev's inequality on a flip-invariant event. -/
lemma measure_inter_abs_Y_sign_ge (c : ℕ → ℝ) (hc : Summable (fun n => c n ^ 2))
    {B : Set (ℕ → Fin 4)} (hB : MeasurableSet B) (hinv : ∀ n ω, flipAt n ω ∈ B ↔ ω ∈ B)
    {a : ℝ} (ha : 0 < a) :
    a ^ 2 * (P (B ∩ {ω | a ≤ |Y (fSign c) ω|})).toReal ≤ (P B).toReal * ∑' n, c n ^ 2 := by
  set F : (ℕ → Fin 4) → ENNReal := B.indicator (fun ω => ENNReal.ofReal (Y (fSign c) ω ^ 2))
  set FM : ℕ → (ℕ → Fin 4) → ENNReal :=
    fun M => B.indicator (fun ω => ENNReal.ofReal (S (fSign c) M ω ^ 2))
  have hmF : Measurable F := by
    refine Measurable.indicator ?_ hB
    have := measurable_Y (fSign c); fun_prop
  have hmFM : ∀ M, Measurable (FM M) := by
    intro M; refine Measurable.indicator ?_ hB
    have := measurable_S (fSign c) M; fun_prop
  have hsub : B ∩ {ω | a ≤ |Y (fSign c) ω|} ⊆ {ω | ENNReal.ofReal (a ^ 2) ≤ F ω} := by
    rintro ω ⟨hωB, hω⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    simp only [F, Set.indicator_of_mem hωB]
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs (Y (fSign c) ω)]
    exact pow_le_pow_left₀ ha.le hω 2
  have hmarkov : ENNReal.ofReal (a ^ 2) * P {ω | ENNReal.ofReal (a ^ 2) ≤ F ω} ≤
      ∫⁻ ω, F ω ∂P := mul_meas_ge_le_lintegral₀ (μ := P) hmF.aemeasurable _
  have hlim : ∀ᵐ ω ∂P, liminf (fun M => FM M ω) atTop = F ω := by
    filter_upwards [tendsto_Y (fSign c) (fSign_mean c) (summable_fSign_sq hc)] with ω hω
    apply Tendsto.liminf_eq
    by_cases hωB : ω ∈ B
    · simp only [FM, F, Set.indicator_of_mem hωB]
      have hcont : Continuous (fun y : ℝ => ENNReal.ofReal (y ^ 2)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      exact (hcont.tendsto _).comp hω
    · simp [FM, F, Set.indicator_of_notMem hωB]
  have hfatou : ∫⁻ ω, F ω ∂P ≤ liminf (fun M => ∫⁻ ω, FM M ω ∂P) atTop := by
    rw [← lintegral_congr_ae hlim]
    exact lintegral_liminf_le hmFM
  have hT : 0 ≤ ∑' n, c n ^ 2 := tsum_nonneg (fun n => sq_nonneg _)
  have hbound : ∀ M, ∫⁻ ω, FM M ω ∂P ≤ ENNReal.ofReal ((P B).toReal * ∑' n, c n ^ 2) := by
    intro M
    have heq : ∀ ω, FM M ω =
        ENNReal.ofReal (B.indicator (fun _ => (1 : ℝ)) ω * S (fSign c) M ω ^ 2) := by
      intro ω
      by_cases hωB : ω ∈ B <;> simp [FM, hωB]
    simp_rw [heq]
    have hint : Integrable
        (fun ω => B.indicator (fun _ => (1 : ℝ)) ω * S (fSign c) M ω ^ 2) P :=
      ((memLp_S (fSign c) M 2).integrable_sq).bdd_mul
        ((measurable_const.indicator hB).aestronglyMeasurable) (c := 1)
        (Eventually.of_forall (fun ω => by by_cases hωB : ω ∈ B <;> simp [hωB]))
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (fun ω => by
        by_cases hωB : ω ∈ B <;> simp [hωB, sq_nonneg]))]
    apply ENNReal.ofReal_le_ofReal
    refine (integral_indicator_S_sign_sq c hB hinv M).trans ?_
    exact mul_le_mul_of_nonneg_left (hc.sum_le_tsum _ (fun n _ => sq_nonneg _))
      ENNReal.toReal_nonneg
  have htot : ENNReal.ofReal (a ^ 2) * P (B ∩ {ω | a ≤ |Y (fSign c) ω|}) ≤
      ENNReal.ofReal ((P B).toReal * ∑' n, c n ^ 2) := by
    calc ENNReal.ofReal (a ^ 2) * P (B ∩ {ω | a ≤ |Y (fSign c) ω|})
        ≤ ENNReal.ofReal (a ^ 2) * P {ω | ENNReal.ofReal (a ^ 2) ≤ F ω} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ∫⁻ ω, F ω ∂P := hmarkov
      _ ≤ liminf (fun M => ∫⁻ ω, FM M ω ∂P) atTop := hfatou
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  rwa [ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg hT)] at this

end LockedPhase
