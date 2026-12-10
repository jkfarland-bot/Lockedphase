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
def fSign (F : FlipData) (c : ℕ → ℝ) (n : ℕ) (k : Fin 4) : ℝ := c n * F.e k

lemma fSign_mean (F : FlipData) (c : ℕ → ℝ) (n : ℕ) : ∑ k, fSign F c n k = 0 := by
  simp [fSign, ← Finset.mul_sum, F.e_sum]

lemma summable_fSign_sq (F : FlipData) {c : ℕ → ℝ} (hc : Summable (fun n => c n ^ 2)) :
    Summable (fun n => ∑ k, fSign F c n k ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg (fun k _ => sq_nonneg _))
    (fun n => ?_) (hc.mul_left 4)
  calc ∑ k, fSign F c n k ^ 2 ≤ ∑ _k : Fin 4, c n ^ 2 := Finset.sum_le_sum (fun k _ => by
        simp only [fSign, mul_pow]
        nlinarith [F.e_sq k, sq_nonneg (c n)])
    _ = 4 * c n ^ 2 := by simp

lemma S_flipAt_of_lt (F : FlipData) (f : ℕ → Fin 4 → ℝ) {M m : ℕ} (h : M < m)
    (ω : ℕ → Fin 4) : S f M (flipAt F m ω) = S f M ω := by
  simp only [S, X]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have : n ≠ m := by simp at hn; omega
  simp [flipAt, this]

/-- `E[1_B (∑_{n ≤ M} c n ε(ω n))²] ≤ P(B) ∑_{n ≤ M} c n²`. -/
lemma integral_indicator_S_sign_sq (F : FlipData) (c : ℕ → ℝ) {B : Set (ℕ → Fin 4)}
    (hB : MeasurableSet B) (hinv : ∀ n ω, flipAt F n ω ∈ B ↔ ω ∈ B) (M : ℕ) :
    ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω * S (fSign F c) M ω ^ 2 ∂P ≤
      (P B).toReal * ∑ n ∈ Finset.range (M + 1), c n ^ 2 := by
  have hmI : Measurable (B.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hB
  have hPB : ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω ∂P = (P B).toReal := by
    rw [integral_indicator hB]; simp [Measure.real]
  have hIX : ∀ m, ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω * X (fSign F c) m ω ^ 2 ∂P ≤
      (P B).toReal * c m ^ 2 := by
    intro m
    have hle : ∀ ω, B.indicator (fun _ => (1 : ℝ)) ω * X (fSign F c) m ω ^ 2 ≤
        c m ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      simp only [X, fSign, mul_pow]
      have := F.e_sq (ω m)
      by_cases h : ω ∈ B <;> simp [h] <;> nlinarith [sq_nonneg (c m)]
    have hint : Integrable (fun ω => B.indicator (fun _ => (1 : ℝ)) ω * X (fSign F c) m ω ^ 2) P :=
      ((memLp_X (fSign F c) m 2).integrable_sq).bdd_mul hmI.aestronglyMeasurable (c := 1)
        (Eventually.of_forall (fun ω => by by_cases h : ω ∈ B <;> simp [h]))
    calc ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω * X (fSign F c) m ω ^ 2 ∂P
        ≤ ∫ ω, c m ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω ∂P :=
          integral_mono hint (((integrable_const (1 : ℝ)).indicator hB).const_mul (c m ^ 2)) hle
      _ = (P B).toReal * c m ^ 2 := by rw [integral_const_mul, hPB, mul_comm]
  induction M with
  | zero =>
    simp only [S, zero_add, Finset.range_one, Finset.sum_singleton]
    exact hIX 0
  | succ M ih =>
    have hsplit : ∀ ω, S (fSign F c) (M + 1) ω = S (fSign F c) M ω + X (fSign F c) (M + 1) ω := by
      intro ω; simp only [S]; rw [Finset.sum_range_succ]
    have hexp : ∀ ω, B.indicator (fun _ => (1 : ℝ)) ω * S (fSign F c) (M + 1) ω ^ 2 =
        B.indicator (fun _ => (1 : ℝ)) ω * S (fSign F c) M ω ^ 2 +
        2 * c (M + 1) * (B.indicator (fun _ => (1 : ℝ)) ω * S (fSign F c) M ω * F.e (ω (M + 1))) +
        B.indicator (fun _ => (1 : ℝ)) ω * X (fSign F c) (M + 1) ω ^ 2 := by
      intro ω; rw [hsplit]; simp only [X, fSign]; ring
    have hcross : ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω * S (fSign F c) M ω *
        F.e (ω (M + 1)) ∂P = 0 := by
      apply integral_mul_e_eq_zero F (M + 1)
      intro ω
      rw [S_flipAt_of_lt F _ (Nat.lt_succ_self M),
        show B.indicator (fun _ => (1 : ℝ)) (flipAt F (M + 1) ω) = B.indicator (fun _ => 1) ω by
          by_cases h : ω ∈ B
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hinv _ _).mpr h)]
          · rw [Set.indicator_of_notMem h,
              Set.indicator_of_notMem (fun h' => h ((hinv _ _).mp h'))]]
    have hbS : ∀ N, Integrable (fun ω => B.indicator (fun _ => (1 : ℝ)) ω * S (fSign F c) N ω ^ 2) P :=
      fun N => ((memLp_S (fSign F c) N 2).integrable_sq).bdd_mul hmI.aestronglyMeasurable (c := 1)
        (Eventually.of_forall (fun ω => by by_cases h : ω ∈ B <;> simp [h]))
    have i2 : Integrable (fun ω => 2 * c (M + 1) * (B.indicator (fun _ => (1 : ℝ)) ω *
        S (fSign F c) M ω * F.e (ω (M + 1)))) P := by
      have h1 : Integrable (fun ω => S (fSign F c) M ω * X (fSign F c) (M + 1) ω) P :=
        (memLp_S (fSign F c) M 2).integrable_mul (memLp_X (fSign F c) (M + 1) 2)
      have h2 : Integrable (fun ω => B.indicator (fun _ => (1 : ℝ)) ω *
          (S (fSign F c) M ω * X (fSign F c) (M + 1) ω)) P :=
        h1.bdd_mul hmI.aestronglyMeasurable (c := 1)
          (Eventually.of_forall (fun ω => by by_cases h : ω ∈ B <;> simp [h]))
      by_cases hc0 : c (M + 1) = 0
      · simp [hc0]
      · refine (h2.const_mul (2)).congr (Eventually.of_forall (fun ω => ?_))
        simp only [X, fSign]; ring
    have i3 : Integrable (fun ω => B.indicator (fun _ => (1 : ℝ)) ω *
        X (fSign F c) (M + 1) ω ^ 2) P :=
      ((memLp_X (fSign F c) (M + 1) 2).integrable_sq).bdd_mul hmI.aestronglyMeasurable (c := 1)
        (Eventually.of_forall (fun ω => by by_cases h : ω ∈ B <;> simp [h]))
    simp_rw [hexp]
    rw [integral_add (f := fun ω => B.indicator (fun _ => (1 : ℝ)) ω * S (fSign F c) M ω ^ 2 +
        2 * c (M + 1) * (B.indicator (fun _ => (1 : ℝ)) ω * S (fSign F c) M ω * F.e (ω (M + 1))))
        (g := fun ω => B.indicator (fun _ => (1 : ℝ)) ω * X (fSign F c) (M + 1) ω ^ 2)
        ((hbS M).add i2) i3,
      integral_add (f := fun ω => B.indicator (fun _ => (1 : ℝ)) ω * S (fSign F c) M ω ^ 2)
        (g := fun ω => 2 * c (M + 1) * (B.indicator (fun _ => (1 : ℝ)) ω * S (fSign F c) M ω *
          F.e (ω (M + 1)))) (hbS M) i2, integral_const_mul, hcross,
      mul_zero, add_zero, Finset.sum_range_succ, mul_add]
    exact add_le_add ih (hIX (M + 1))


/-- Chebyshev's inequality on a flip-invariant event. -/
lemma measure_inter_abs_Y_sign_ge (F : FlipData) (c : ℕ → ℝ) (hc : Summable (fun n => c n ^ 2))
    {B : Set (ℕ → Fin 4)} (hB : MeasurableSet B) (hinv : ∀ n ω, flipAt F n ω ∈ B ↔ ω ∈ B)
    {a : ℝ} (ha : 0 < a) :
    a ^ 2 * (P (B ∩ {ω | a ≤ |Y (fSign F c) ω|})).toReal ≤ (P B).toReal * ∑' n, c n ^ 2 := by
  set G0 : (ℕ → Fin 4) → ENNReal := B.indicator (fun ω => ENNReal.ofReal (Y (fSign F c) ω ^ 2))
  set GM : ℕ → (ℕ → Fin 4) → ENNReal :=
    fun M => B.indicator (fun ω => ENNReal.ofReal (S (fSign F c) M ω ^ 2))
  have hmG0 : Measurable G0 := by
    refine Measurable.indicator ?_ hB
    have := measurable_Y (fSign F c); fun_prop
  have hmGM : ∀ M, Measurable (GM M) := by
    intro M; refine Measurable.indicator ?_ hB
    have := measurable_S (fSign F c) M; fun_prop
  have hsub : B ∩ {ω | a ≤ |Y (fSign F c) ω|} ⊆ {ω | ENNReal.ofReal (a ^ 2) ≤ G0 ω} := by
    rintro ω ⟨hωB, hω⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    simp only [G0, Set.indicator_of_mem hωB]
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs (Y (fSign F c) ω)]
    exact pow_le_pow_left₀ ha.le hω 2
  have hmarkov : ENNReal.ofReal (a ^ 2) * P {ω | ENNReal.ofReal (a ^ 2) ≤ G0 ω} ≤
      ∫⁻ ω, G0 ω ∂P := mul_meas_ge_le_lintegral₀ (μ := P) hmG0.aemeasurable _
  have hlim : ∀ᵐ ω ∂P, liminf (fun M => GM M ω) atTop = G0 ω := by
    filter_upwards [tendsto_Y (fSign F c) (fSign_mean F c) (summable_fSign_sq F hc)] with ω hω
    apply Tendsto.liminf_eq
    by_cases hωB : ω ∈ B
    · simp only [GM, G0, Set.indicator_of_mem hωB]
      have hcont : Continuous (fun y : ℝ => ENNReal.ofReal (y ^ 2)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      exact (hcont.tendsto _).comp hω
    · simp [GM, G0, Set.indicator_of_notMem hωB]
  have hfatou : ∫⁻ ω, G0 ω ∂P ≤ liminf (fun M => ∫⁻ ω, GM M ω ∂P) atTop := by
    rw [← lintegral_congr_ae hlim]
    exact lintegral_liminf_le hmGM
  have hT : 0 ≤ ∑' n, c n ^ 2 := tsum_nonneg (fun n => sq_nonneg _)
  have hbound : ∀ M, ∫⁻ ω, GM M ω ∂P ≤ ENNReal.ofReal ((P B).toReal * ∑' n, c n ^ 2) := by
    intro M
    have heq : ∀ ω, GM M ω =
        ENNReal.ofReal (B.indicator (fun _ => (1 : ℝ)) ω * S (fSign F c) M ω ^ 2) := by
      intro ω
      by_cases hωB : ω ∈ B <;> simp [GM, hωB]
    simp_rw [heq]
    have hint : Integrable
        (fun ω => B.indicator (fun _ => (1 : ℝ)) ω * S (fSign F c) M ω ^ 2) P :=
      ((memLp_S (fSign F c) M 2).integrable_sq).bdd_mul
        ((measurable_const.indicator hB).aestronglyMeasurable) (c := 1)
        (Eventually.of_forall (fun ω => by by_cases hωB : ω ∈ B <;> simp [hωB]))
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (fun ω => by
        by_cases hωB : ω ∈ B <;> simp [hωB, sq_nonneg]))]
    apply ENNReal.ofReal_le_ofReal
    refine (integral_indicator_S_sign_sq F c hB hinv M).trans ?_
    exact mul_le_mul_of_nonneg_left (hc.sum_le_tsum _ (fun n _ => sq_nonneg _))
      ENNReal.toReal_nonneg
  have htot : ENNReal.ofReal (a ^ 2) * P (B ∩ {ω | a ≤ |Y (fSign F c) ω|}) ≤
      ENNReal.ofReal ((P B).toReal * ∑' n, c n ^ 2) := by
    calc ENNReal.ofReal (a ^ 2) * P (B ∩ {ω | a ≤ |Y (fSign F c) ω|})
        ≤ ENNReal.ofReal (a ^ 2) * P {ω | ENNReal.ofReal (a ^ 2) ≤ G0 ω} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ∫⁻ ω, G0 ω ∂P := hmarkov
      _ ≤ liminf (fun M => ∫⁻ ω, GM M ω ∂P) atTop := hfatou
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  rwa [ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg hT)] at this

end LockedPhase
