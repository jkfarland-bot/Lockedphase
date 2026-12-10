module

public import LockedPhase.Prob.DMod

@[expose] public section

/-!
# The pinning theorems in the coordinates of `L(1, χ̄)`

`thetaM = -arctan(1/2) - Y fArg` is the model argument `Θ` of `L(1, χ̄)` and `logL2` the model value of
`log |L(1, χ̄)|²`.

* `deep_crossing_pins_class_number'`: given `Θ ≤ -arctan(1/2) - V`, `log |L|² → log(π²/15)`.
* `large_L_pins_phase`, `small_L_pins_phase`: given `log |L|² ≥ T`, or `≤ -T`, `Θ → -arctan(1/2)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

noncomputable section

namespace LockedPhase

/-- The model argument `Θ` of `L(1, χ̄)`. -/
def thetaM (ω : ℕ → Fin 4) : ℝ := -arctan (1 / ((2 : ℕ) : ℝ)) - Y fArg ω

/-- **Theorem B(4).** Given `Θ ≤ -arctan(1/2) - V`, `log |L(1, χ̄)|²` converges in probability to
`log(π²/15)` as `V → ∞`, that is `h⁻/p → 1/30`. -/
theorem deep_crossing_pins_class_number' {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun V =>
      (P {ω | thetaM ω ≤ -arctan (1 / 2) - V ∧ ε < |logL2 ω - log (π ^ 2 / 15)|}).toReal /
      (P {ω | thetaM ω ≤ -arctan (1 / 2) - V}).toReal) atTop (𝓝 0) := by
  have h : ∀ V, {ω | thetaM ω ≤ -arctan (1 / 2) - V} = {ω | V ≤ Y fArg ω} := fun V => by
    ext ω; simp only [thetaM, Set.mem_ofPred_eq, Nat.cast_ofNat]; constructor <;> intro h <;> linarith
  have h' : ∀ V, {ω | thetaM ω ≤ -arctan (1 / 2) - V ∧ ε < |logL2 ω - log (π ^ 2 / 15)|} =
      {ω | V ≤ Y fArg ω ∧ ε < |logL2 ω - log (π ^ 2 / 15)|} := fun V => by
    ext ω; simp only [thetaM, Set.mem_ofPred_eq, Nat.cast_ofNat]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  simp_rw [h, h']
  exact deep_crossing_pins_class_number hε

lemma S_fMs (M : ℕ) (ω : ℕ → Fin 4) : S fMs M ω = S fM M ω / 7 := by
  simp [S, X, fMs, Finset.sum_div]

lemma S_fMn (M : ℕ) (ω : ℕ → Fin 4) : S fMn M ω = -(S fM M ω / 7) := by
  simp [S, X, fMn, fMs, Finset.sum_div]

lemma ae_Y_fMs : ∀ᵐ ω ∂P, Y fMs ω = Y fM ω / 7 := by
  filter_upwards [tendsto_Y fM fM_mean summable_fM_sq,
    tendsto_Y fMs growth_fMs.hyp.mean growth_fMs.hyp.summable_sq] with ω h1 h2
  refine tendsto_nhds_unique h2 ?_
  simp_rw [S_fMs]; exact h1.div_const 7

lemma ae_Y_fMn : ∀ᵐ ω ∂P, Y fMn ω = -(Y fM ω / 7) := by
  filter_upwards [tendsto_Y fM fM_mean summable_fM_sq,
    tendsto_Y fMn growth_fMn.hyp.mean growth_fMn.hyp.summable_sq] with ω h1 h2
  refine tendsto_nhds_unique h2 ?_
  simp_rw [S_fMn]; exact (h1.div_const 7).neg

/-- The constant part of `logL2`. -/
def cL : ℝ := log (4 / 5) + ∑' n, mM n

lemma logL2_eq (ω : ℕ → Fin 4) : logL2 ω = cL + Y fM ω := by simp [logL2, cL]

lemma thetaM_add (ω : ℕ → Fin 4) : |thetaM ω + arctan (1 / 2)| = |Y fArg ω| := by
  rw [thetaM, show -arctan (1 / ((2 : ℕ) : ℝ)) - Y fArg ω + arctan (1 / 2) = -Y fArg ω by
    push_cast; ring, abs_neg]

/-- **Theorem B(5), large values.** Given `log |L(1, χ̄)|² ≥ T`, the argument `Θ` converges in
probability to `-arctan(1/2)` as `T → ∞`. -/
theorem large_L_pins_phase {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (P {ω | T ≤ logL2 ω ∧ ε ≤ |thetaM ω + arctan (1 / 2)|}).toReal /
      (P {ω | T ≤ logL2 ω}).toReal) atTop (𝓝 0) := by
  have hlim := (extreme_modulus_pins_argument hε).comp
    ((tendsto_atTop_add_const_right _ (-cL) tendsto_id).atTop_div_const (by norm_num : (0:ℝ) < 7))
  refine hlim.congr (fun T => ?_)
  simp only [Function.comp, id]
  have e1 : P {ω | T ≤ logL2 ω} = P {ω | (T + -cL) / 7 ≤ Y fMs ω} := by
    apply measure_congr
    filter_upwards [ae_Y_fMs] with ω hω
    simp only [eq_iff_iff, Set.mem_ofPred_eq, logL2_eq, hω]
    rw [div_le_div_iff_of_pos_right (by norm_num)]; constructor <;> intro h <;> linarith
  have e2 : P {ω | T ≤ logL2 ω ∧ ε ≤ |thetaM ω + arctan (1 / 2)|} =
      P {ω | (T + -cL) / 7 ≤ Y fMs ω ∧ ε ≤ |Y fArg ω|} := by
    apply measure_congr
    filter_upwards [ae_Y_fMs] with ω hω
    simp only [eq_iff_iff, Set.mem_ofPred_eq, logL2_eq, hω, thetaM_add]
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  rw [e1, e2]

/-- **Theorem B(5), small values.** Given `log |L(1, χ̄)|² ≤ -T`, the argument `Θ` converges in
probability to `-arctan(1/2)` as `T → ∞`. -/
theorem small_L_pins_phase {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (P {ω | logL2 ω ≤ -T ∧ ε ≤ |thetaM ω + arctan (1 / 2)|}).toReal /
      (P {ω | logL2 ω ≤ -T}).toReal) atTop (𝓝 0) := by
  have hlim := (small_modulus_pins_argument hε).comp
    ((tendsto_atTop_add_const_right _ cL tendsto_id).atTop_div_const (by norm_num : (0:ℝ) < 7))
  refine hlim.congr (fun T => ?_)
  simp only [Function.comp, id]
  have e1 : P {ω | logL2 ω ≤ -T} = P {ω | (T + cL) / 7 ≤ Y fMn ω} := by
    apply measure_congr
    filter_upwards [ae_Y_fMn] with ω hω
    simp only [eq_iff_iff, Set.mem_ofPred_eq, logL2_eq, hω]
    constructor <;> intro h <;> linarith
  have e2 : P {ω | logL2 ω ≤ -T ∧ ε ≤ |thetaM ω + arctan (1 / 2)|} =
      P {ω | (T + cL) / 7 ≤ Y fMn ω ∧ ε ≤ |Y fArg ω|} := by
    apply measure_congr
    filter_upwards [ae_Y_fMn] with ω hω
    simp only [eq_iff_iff, Set.mem_ofPred_eq, logL2_eq, hω, thetaM_add]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  rw [e1, e2]

/-- The large tail of `log |L|²` has positive probability. -/
theorem large_L_tail_pos' (T : ℝ) : 0 < (P {ω | T ≤ logL2 ω}).toReal := by
  have e1 : P {ω | T ≤ logL2 ω} = P {ω | (T + -cL) / 7 ≤ Y fMs ω} := by
    apply measure_congr
    filter_upwards [ae_Y_fMs] with ω hω
    simp only [eq_iff_iff, Set.mem_ofPred_eq, logL2_eq, hω]
    rw [div_le_div_iff_of_pos_right (by norm_num)]; constructor <;> intro h <;> linarith
  rw [e1]; exact growth_fMs.measure_pos _

/-- The small tail of `log |L|²` has positive probability. -/
theorem small_L_tail_pos' (T : ℝ) : 0 < (P {ω | logL2 ω ≤ -T}).toReal := by
  have e1 : P {ω | logL2 ω ≤ -T} = P {ω | (T + cL) / 7 ≤ Y fMn ω} := by
    apply measure_congr
    filter_upwards [ae_Y_fMn] with ω hω
    simp only [eq_iff_iff, Set.mem_ofPred_eq, logL2_eq, hω]
    constructor <;> intro h <;> linarith
  rw [e1]; exact growth_fMn.measure_pos _

end LockedPhase
