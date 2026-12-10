module

public import LockedPhase.Prob.Series

@[expose] public section

/-!
# The limit of the model series, and Chernoff's bound for it

`Y f ω` is the limit of the partial sums `S f N ω` (and `0` where they diverge). For mean-zero
coordinates with summable second moments the partial sums converge almost surely, and
`P(Y ≥ W) ≤ e^{-tW} K` whenever `K` bounds `E e^{t S_M}` for all large `M`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace LockedPhase

/-- The limit of the model series (`0` where the partial sums diverge). -/
def Y (f : ℕ → Fin 4 → ℝ) (ω : ℕ → Fin 4) : ℝ := limUnder atTop (fun N => S f N ω)

lemma measurable_Y (f : ℕ → Fin 4 → ℝ) : Measurable (Y f) :=
  (StronglyMeasurable.limUnder (fun N => (measurable_S f N).stronglyMeasurable)).measurable

lemma tendsto_Y (f : ℕ → Fin 4 → ℝ) (hmean : ∀ n, ∑ k, f n k = 0)
    (hsq : Summable (fun n => ∑ k, f n k ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun N => S f N ω) atTop (𝓝 (Y f ω)) := by
  filter_upwards [ae_tendsto_S f hmean hsq] with ω ⟨c, hc⟩
  exact tendsto_nhds_limUnder ⟨c, hc⟩

lemma S_eq_sum_X (f : ℕ → Fin 4 → ℝ) (M : ℕ) :
    S f M = ∑ n ∈ Finset.range (M + 1), X f n := by
  funext ω; simp [S, Finset.sum_apply]

lemma mgf_X (f : ℕ → Fin 4 → ℝ) (n : ℕ) (t : ℝ) :
    mgf (X f n) P t = (1 / 4) * ∑ k, Real.exp (t * f n k) := by
  have := integral_X (fun n k => Real.exp (t * f n k)) n
  simpa [mgf, X] using this

lemma mgf_S (f : ℕ → Fin 4 → ℝ) (M : ℕ) (t : ℝ) :
    mgf (S f M) P t = ∏ n ∈ Finset.range (M + 1), (1 / 4) * ∑ k, Real.exp (t * f n k) := by
  rw [S_eq_sum_X, (iIndepFun_X f).mgf_sum (measurable_X f)]
  exact Finset.prod_congr rfl (fun n _ => mgf_X f n t)

/-- Chernoff's bound for the limit. -/
lemma measure_ge_Y_le (f : ℕ → Fin 4 → ℝ) (hmean : ∀ n, ∑ k, f n k = 0)
    (hsq : Summable (fun n => ∑ k, f n k ^ 2)) {t : ℝ} (ht : 0 ≤ t) (W K : ℝ)
    (hK : ∀ᶠ M in atTop, ∏ n ∈ Finset.range (M + 1), (1 / 4) * ∑ k, Real.exp (t * f n k) ≤ K) :
    P {ω | W ≤ Y f ω} ≤ ENNReal.ofReal (Real.exp (-(t * W)) * K) := by
  set g : (ℕ → Fin 4) → ENNReal := fun ω => ENNReal.ofReal (Real.exp (t * (Y f ω - W)))
  set gM : ℕ → (ℕ → Fin 4) → ENNReal :=
    fun M ω => ENNReal.ofReal (Real.exp (t * (S f M ω - W)))
  have hmg : Measurable g := by
    have := measurable_Y f; fun_prop
  have hmgM : ∀ M, Measurable (gM M) := by
    intro M; have := measurable_S f M; fun_prop
  have hsub : {ω | W ≤ Y f ω} ⊆ {ω | 1 ≤ g ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, g] at hω ⊢
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact Real.one_le_exp (mul_nonneg ht (by linarith))
  have hmarkov : P {ω | 1 ≤ g ω} ≤ ∫⁻ ω, g ω ∂P := by
    have := mul_meas_ge_le_lintegral₀ (μ := P) hmg.aemeasurable 1
    simpa using this
  have hlim : ∀ᵐ ω ∂P, liminf (fun M => gM M ω) atTop = g ω := by
    filter_upwards [tendsto_Y f hmean hsq] with ω hω
    apply Tendsto.liminf_eq
    have hc : Continuous (fun y : ℝ => ENNReal.ofReal (Real.exp (t * (y - W)))) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
    exact (hc.tendsto _).comp hω
  have hfatou : ∫⁻ ω, g ω ∂P ≤ liminf (fun M => ∫⁻ ω, gM M ω ∂P) atTop := by
    rw [← lintegral_congr_ae hlim]
    exact lintegral_liminf_le hmgM
  have hbdd : ∀ M, ∃ B, ∀ ω, |S f M ω| ≤ B := by
    intro M
    refine ⟨∑ n ∈ Finset.range (M + 1), ∑ k, |f n k|, fun ω => ?_⟩
    simp only [S]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun n _ => abs_X_le f n ω))
  have hint : ∀ M, Integrable (fun ω => Real.exp (t * S f M ω)) P := by
    intro M
    obtain ⟨B, hB⟩ := hbdd M
    have hm : Measurable (fun ω => Real.exp (t * S f M ω)) := by
      have := measurable_S f M; fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable
      (Real.exp (|t| * B)) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    apply Real.exp_le_exp.mpr
    calc t * S f M ω ≤ |t * S f M ω| := le_abs_self _
      _ = |t| * |S f M ω| := abs_mul _ _
      _ ≤ |t| * B := mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg _)
  have heqM : ∀ M, ∫⁻ ω, gM M ω ∂P = ENNReal.ofReal (Real.exp (-(t * W)) *
      ∏ n ∈ Finset.range (M + 1), (1 / 4) * ∑ k, Real.exp (t * f n k)) := by
    intro M
    rw [← mgf_S, mgf]
    rw [← integral_const_mul]
    rw [ofReal_integral_eq_lintegral_ofReal]
    · congr 1; funext ω
      rw [← Real.exp_add]
      simp only [gM]; congr 2; ring
    · exact (hint M).const_mul _
    · exact Eventually.of_forall (fun ω => by positivity)
  calc P {ω | W ≤ Y f ω} ≤ P {ω | 1 ≤ g ω} := measure_mono hsub
    _ ≤ ∫⁻ ω, g ω ∂P := hmarkov
    _ ≤ liminf (fun M => ∫⁻ ω, gM M ω ∂P) atTop := hfatou
    _ ≤ ENNReal.ofReal (Real.exp (-(t * W)) * K) := by
        simp_rw [heqM]
        apply liminf_le_of_frequently_le'
        apply Eventually.frequently
        filter_upwards [hK] with M hM
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le

end LockedPhase
