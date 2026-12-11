module

public import LockedPhase

public section

/-!
# Proved solution

Every statement of `LockedPhase/Challenge.lean` is proved, with the same name and type, in the
development `LockedPhase/` that this module imports: `Local.lean` (the local factor), `Euler.lean`
(Euler products over the odd primes), `Model.lean` (the axis lemma, the rotation principle, the
joint mean and the rate function), `Constants.lean` (`Π_m`, the root-of-unity argument, the locking
and pinning constants) and `Steps.lean` (the thirteen-step count). The definitions are those of
`LockedPhase/Defs.lean`, compared by Comparator with the copies in `LockedPhase/Challenge.lean`
through the theorems listed in `comparator.json` whose statements use them.
-/

open Real Filter Topology
open Complex (I)

noncomputable section

namespace LockedPhase

/-- An algebraic identity under Lean's totalized inverse and division, for all `q` and `z`. For `q ≠ 0` and
`z ≠ q` it says that `R q z` is the squared phase `w / conj w` of `w = (1 - z/q)⁻¹`; at the pole `z = q`
both sides are `0` and there is no phase. -/
theorem R_eq_div_conj (q : ℝ) (z : ℂ) :
    R q z = (1 - z / q)⁻¹ / (starRingEnd ℂ) ((1 - z / q)⁻¹) := by
  apply R_eq_div_conj'

/-- `(1 + i x)/(1 - i x) = e^{2 i arctan x}`. -/
theorem phase_eq_exp (x : ℝ) :
    (1 + I * x) / (1 - I * x) = Complex.exp (2 * arctan x * I) := by
  apply phase_eq_exp'

/-- The factor at `2`: `(3 - 4i)/5 = e^{-2i arctan(1/2)}`. -/
theorem factor_at_two : ((3 - 4 * I) / 5 : ℂ) = Complex.exp (-(2 * arctan (1 / 2)) * I) := by
  apply factor_at_two'

/-- The centre of the locked phase: `arctan(3/4) = π/2 - 2 arctan(1/2)`. -/
theorem centre_eq : arctan (3 / 4) = π / 2 - 2 * arctan (1 / 2) := by
  apply centre_eq'

/-- `e^{i arctan(3/4)} = (4 + 3i)/5 = i (3 - 4i)/5`. -/
theorem exp_centre :
    Complex.exp (arctan (3 / 4) * I) = (4 + 3 * I) / 5 ∧ ((4 + 3 * I) / 5 : ℂ) = I * ((3 - 4 * I) / 5) := by
  apply exp_centre'

/-- **Per-prime means.** For `q > 1` and every `m`, the mean of `R_q^m` over `μ₄` is
`cos²(m arctan(1/q))`. -/
theorem R_mean_pow {q : ℝ} (hq : 1 < q) (m : ℕ) :
    avg4 (fun z => R q z ^ m) = ((Real.cos (m * arctan (1 / q))) ^ 2 : ℝ) := by
  apply R_mean_pow'
  assumption

/-- The mean of `R_q` over `μ₄` is `q²/(q² + 1)`. -/
theorem R_mean {q : ℝ} (hq : 1 < q) : avg4 (fun z => R q z) = ((q ^ 2 / (q ^ 2 + 1) : ℝ) : ℂ) := by
  apply R_mean'
  assumption

/-- At `z = 1` the Euler factor is the real number `(1 - 1/q)⁻¹`. Stated for every real `q` as an identity
of casts; it is an Euler factor for `q > 1`. -/
theorem axis_real_one (q : ℝ) : (1 - 1 / (q : ℂ))⁻¹ = (((1 - 1 / q)⁻¹ : ℝ) : ℂ) := by
  apply axis_real_one'

/-- At `z = -1` the Euler factor is the real number `(1 + 1/q)⁻¹`. Stated for every real `q`; it is an
Euler factor for `q > 1`. -/
theorem axis_real_neg_one (q : ℝ) : (1 - (-1) / (q : ℂ))⁻¹ = (((1 + 1 / q)⁻¹ : ℝ) : ℂ) := by
  apply axis_real_neg_one'

/-- At `z = εi` (`ε = ±1`) the Euler factor is `(1 + q⁻²)^{-1/2} e^{iε arctan(1/q)}`. Stated for every
real `q` (at `q = 0` both sides are `1`, since `1/0 = 0` in Lean); it is an Euler factor for `q > 1`. -/
theorem axis_imag (q : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (1 - ε * I / (q : ℂ))⁻¹ =
      (((√(1 + (1 / q) ^ 2))⁻¹ : ℝ) : ℂ) * Complex.exp ((ε * arctan (1 / q) : ℝ) * I) := by
  apply axis_imag'
  assumption

/-- **The rotation' principle.** Over independent uniform `z_q ∈ μ₄`, the law of `∑_q z_q w_q` is
invariant under multiplication by `i`: for every test function `F`, the sums of `F(i S)` and of
`F(S)` over all choices agree. -/
theorem rotation {T : Type*} [Fintype T] [DecidableEq T] {β : Type*} [AddCommMonoid β]
    (w : T → ℝ) (F : ℂ → β) :
    ∑ x : T → Fin 4, F (I * modelSum w x) = ∑ x : T → Fin 4, F (modelSum w x) := by
  apply rotation'

/-- The real and imaginary parts of the model sum have the same law. -/
theorem rotation_re_im {T : Type*} [Fintype T] [DecidableEq T] {β : Type*} [AddCommMonoid β]
    (w : T → ℝ) (G : ℝ → β) :
    ∑ x : T → Fin 4, G (modelSum w x).re = ∑ x : T → Fin 4, G (modelSum w x).im := by
  apply rotation_re_im'

/-- The law of the real part of the model sum is symmetric. -/
theorem rotation_symm {T : Type*} [Fintype T] [DecidableEq T] {β : Type*} [AddCommMonoid β]
    (w : T → ℝ) (G : ℝ → β) :
    ∑ x : T → Fin 4, G (-(modelSum w x).re) = ∑ x : T → Fin 4, G (modelSum w x).re := by
  apply rotation_symm'

/-- **Independence.** The model mean factors: it is `∏_q cos²(m arctan(1/r_q))`. -/
theorem phaseMean_eq {T : Type*} [Fintype T] [DecidableEq T] (r : T → ℝ) (hr : ∀ q, 1 < r q)
    (m : ℕ) :
    phaseMean r m = ((∏ q, Real.cos (m * arctan (1 / r q)) ^ 2 : ℝ) : ℂ) := by
  apply phaseMean_eq'
  assumption

/-- **The local moment generating function.** `E_{z ∈ μ₄} e^{t Re z / q} = cosh²(t/(2q))`. Stated for
every real `q`; at `q = 0` both sides are `1`, since `x/0 = 0` in Lean. -/
theorem mgf_local (t q : ℝ) :
    (1 / 4 : ℝ) * ∑ k : Fin 4, Real.exp (t * (mu4 k).re / q) = Real.cosh (t / (2 * q)) ^ 2 := by
  apply mgf_local'

/-- **The squared real rate.** `Λ₄(t) = 2 Λ₂(t/2)`. -/
theorem Lambda4_eq (t : ℝ) : Lambda4 t = 2 * Lambda2 (t / 2) := by
  apply Lambda4_eq'

/-- `∏_{q odd} (1 + q⁻²)⁻¹ = π²/12`, in the form `∏_{q odd} cos²(arctan(1/q))`. -/
theorem hasProd_Pi_one : HasProd (fun q : OddPrime => Real.cos (ang q) ^ 2) (π ^ 2 / 12) := by
  apply hasProd_Pi_one'

/-- `∏_{q odd} ((1 - q⁻²)/(1 + q⁻²))² = 4/9`, in the form `∏_{q odd} cos²(2 arctan(1/q))`. -/
theorem hasProd_Pi_two :
    HasProd (fun q : OddPrime => Real.cos (2 * ang q) ^ 2) (4 / 9) := by
  apply hasProd_Pi_two'

theorem Pi_one : Pi 1 = π ^ 2 / 12 := by
  apply Pi_one'

theorem Pi_two : Pi 2 = 4 / 9 := by
  apply Pi_two'

/-- **`(q + i)/(q - i)` is not a root of unity** for an integer `q ≥ 2`. Its trace
`z + z⁻¹ = 2(q² - 1)/(q² + 1)` lies strictly between `1` and `2`, so it is not an integer, while
the trace of a root of unity is an algebraic integer. -/
theorem not_rootOfUnity (q : ℤ) (hq : 2 ≤ q) {n : ℕ} (hn : 0 < n) :
    (((q : ℂ) + I) / ((q : ℂ) - I)) ^ n ≠ 1 := by
  apply not_rootOfUnity' <;> assumption

/-- `cos(m arctan(1/q)) ≠ 0` for every integer `q ≥ 2` and every `m`. -/
theorem cos_ne_zero (q : ℤ) (hq : 2 ≤ q) (m : ℕ) : Real.cos (m * arctan (1 / (q : ℝ))) ≠ 0 := by
  apply cos_ne_zero'
  assumption

/-- **`Π_m > 0` for every `m`.** -/
theorem Pi_pos (m : ℕ) : 0 < Pi m := by
  apply Pi_pos'

/-- **The model mean of `e^{2imΘ}` (without the factor at `2`) tends to `Π_m`.** -/
theorem tendsto_phaseMean (m : ℕ) :
    Tendsto (fun S : Finset OddPrime => phaseMeanS S m) atTop (𝓝 (Pi m : ℂ)) := by
  apply tendsto_phaseMean'

/-- **The locking constant** is `(π²/12)(4 + 3i)/5 = Π₁ e^{i arctan(3/4)}`. -/
theorem lockConst_eq :
    lockConst = ((π ^ 2 / 12 : ℝ) : ℂ) * ((4 + 3 * I) / 5) ∧
      lockConst = (Pi 1 : ℂ) * Complex.exp (arctan (3 / 4) * I) := by
  apply lockConst_eq'

/-- **The pinning constant.** `(4/5) ∏_{q odd} (1 + q⁻²)⁻¹ = π²/15`, where `4/5` is the factor
`(1 + 2⁻²)⁻¹ = cos²(arctan(1/2))` at `2`. -/
theorem pinConst_eq :
    Real.cos (arctan (1 / 2)) ^ 2 * Pi 1 = π ^ 2 / 15 ∧ Real.cos (arctan (1 / 2)) ^ 2 = 4 / 5 := by
  apply pinConst_eq'

/-- **Twelve steps are not enough.** If at most `12` odd primes move the phase, then
`-arctan(1/2) - ∑_{q ∈ S} arctan(1/q) > -π/2`. -/
theorem twelve_steps_short (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) (hc : S.card ≤ 12) :
    -(π / 2) < -arctan (1 / 2) - ∑ q ∈ S, arctan (1 / (q : ℝ)) := by
  apply twelve_steps_short' <;> assumption

/-- **Thirteen steps cross.** The thirteen smallest odd primes, all moving the phase down, give
`-arctan(1/2) - ∑_{q ≤ 43} arctan(1/q) < -π/2`. -/
theorem thirteen_steps_cross :
    (firstThirteen.card = 13 ∧ ∀ q ∈ firstThirteen, q.Prime ∧ q ≠ 2) ∧
      -arctan (1 / 2) - ∑ q ∈ firstThirteen, arctan (1 / (q : ℝ)) < -(π / 2) := by
  apply thirteen_steps_cross'

/-- `1 + ix = √(1 + x²) e^{i arctan x}` (Lemma 3.1, first identity). -/
theorem one_add_I_mul_eq (x : ℝ) :
    (1 + I * x : ℂ) = (√(1 + x ^ 2) : ℝ) * Complex.exp (arctan x * I) := by
  apply one_add_I_mul_eq'

/-- **The factor at `2`** as a squared phase: `R_2(-i) = (3 - 4i)/5`, the value at `z = conj(χ(2)) = -i`. -/
theorem R_two_neg_I : R 2 (-I) = (3 - 4 * I) / 5 := by
  apply R_two_neg_I'

/-- `Π_m` is the value of a convergent product, for every `m`. -/
theorem hasProd_Pi (m : ℕ) :
    HasProd (fun q : OddPrime => Real.cos (m * ang q) ^ 2) (Pi m) := by
  apply hasProd_Pi'

/-- `∏_{q odd} (1 + q⁻²)⁻¹ = π²/12`. -/
theorem hasProd_one_add_inv_sq :
    HasProd (fun q : OddPrime => (1 + (1 / ((q.1 : ℕ) : ℝ)) ^ 2)⁻¹) (π ^ 2 / 12) := by
  apply hasProd_one_add_inv_sq'

/-- `∏_{q odd} ((1 - q⁻²)/(1 + q⁻²))² = 4/9`. -/
theorem hasProd_ratio_sq :
    HasProd (fun q : OddPrime => ((1 - (1 / ((q.1 : ℕ) : ℝ)) ^ 2) / (1 + (1 / ((q.1 : ℕ) : ℝ)) ^ 2)) ^ 2)
      (4 / 9) := by
  apply hasProd_ratio_sq'

/-- The series `Λ₂(t) = ∑_{q odd} log cosh(t/q)` converges, for every `t`. -/
theorem summable_Lambda2 (t : ℝ) :
    Summable (fun q : OddPrime => Real.log (Real.cosh (t / ((q.1 : ℕ) : ℝ)))) := by
  apply summable_Lambda2'

/-- The series `Λ₄(t) = ∑_{q odd} log cosh²(t/(2q))` converges, for every `t`. -/
theorem summable_Lambda4 (t : ℝ) :
    Summable (fun q : OddPrime => Real.log (Real.cosh (t / (2 * ((q.1 : ℕ) : ℝ))) ^ 2)) := by
  apply summable_Lambda4'


/-! ## The model as a probability space (version 1.1) -/

section Model

open MeasureTheory ProbabilityTheory

/-- The model series for the argument and for `log |L|²` converge almost surely. -/
theorem model_converges :
    (∀ᵐ ω ∂P, ∃ c, Tendsto (fun N => S fArg N ω) atTop (𝓝 c)) ∧
      (∀ᵐ ω ∂P, ∃ c, Tendsto (fun N => S fM N ω) atTop (𝓝 c)) := by
  exact ⟨ae_tendsto_S fArg growth_fArg.hyp.mean growth_fArg.hyp.summable_sq,
    ae_tendsto_S fM fM_mean summable_fM_sq⟩

/-- Every lower tail of the unwrapped model phase has positive probability: `P(Θ ≤ c - V) > 0` for every
real `V`, `c = -arctan(1/2)`, since `{V ≤ Y fArg} = {Θ ≤ c - V}`. -/
theorem arg_tail_pos (V : ℝ) : 0 < (P {ω | V ≤ Y fArg ω}).toReal := by
  exact growth_fArg.measure_pos V

/-- **Theorem B(2), Theorem 7.4.** For the unwrapped model phase `Θ = c - Y fArg`,
`P(Θ ≤ c - V - δ) / P(Θ ≤ c - V) → 0` as `V → ∞`. -/
theorem arg_tail_ratio_tendsto {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun V => (P {ω | V + δ ≤ Y fArg ω}).toReal / (P {ω | V ≤ Y fArg ω}).toReal) atTop
      (𝓝 0) := by
  exact arg_tail_ratio hδ

/-- **Proposition 8.1.** Given `Θ ≤ c - V` (unwrapped model phase), `z_q = i` at the odd prime `q = oddP n₀` with conditional
probability tending to `1`. -/
theorem arg_pin_tendsto (n₀ : ℕ) :
    Tendsto (fun V => (P {ω | V ≤ Y fArg ω ∧ ω n₀ ≠ 1}).toReal / (P {ω | V ≤ Y fArg ω}).toReal)
      atTop (𝓝 0) := by
  exact arg_pin n₀

/-- The pinned value: `log(4/5) + ∑_q ℓ_q(i) = log(π²/15)`. -/
theorem pinned_value : logL2i = log (π ^ 2 / 15) := by
  exact logL2i_eq

/-- **Theorem B(4).** On the product probability space, given `Θ ≤ -arctan(1/2) - V` for the unwrapped model
phase `Θ`, the model log modulus `logL2` converges in conditional probability to `log(π²/15)` as `V → ∞`.
Under the class-number normalization `h⁻/p = |L(1, χ)|²/(2π²)`, this value corresponds to the model
prediction `h⁻/p = 1/30`. The class-number formula and the passage from the model to the primes `p` are not
formalized and not claimed. -/
theorem deep_crossing_class_number {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun V =>
      (P {ω | thetaM ω ≤ -arctan (1 / 2) - V ∧ ε < |logL2 ω - log (π ^ 2 / 15)|}).toReal /
      (P {ω | thetaM ω ≤ -arctan (1 / 2) - V}).toReal) atTop (𝓝 0) := by
  exact deep_crossing_pins_class_number' hε

/-- **Theorem B(5), large values.** Given `logL2 ≥ T`, the unwrapped model phase `Θ` converges in
probability to `-arctan(1/2)` as `T → ∞`. -/
theorem large_L_phase {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (P {ω | T ≤ logL2 ω ∧ ε ≤ |thetaM ω + arctan (1 / 2)|}).toReal /
      (P {ω | T ≤ logL2 ω}).toReal) atTop (𝓝 0) := by
  exact large_L_pins_phase hε

/-- **Theorem B(5), small values.** Given `logL2 ≤ -T`, the unwrapped model phase `Θ` converges in
probability to `-arctan(1/2)` as `T → ∞`. -/
theorem small_L_phase {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (P {ω | logL2 ω ≤ -T ∧ ε ≤ |thetaM ω + arctan (1 / 2)|}).toReal /
      (P {ω | logL2 ω ≤ -T}).toReal) atTop (𝓝 0) := by
  exact small_L_pins_phase hε

/-- The lower tail of the unwrapped model phase is faster than any power:
`P(Θ ≤ c - V - δ) / P(Θ ≤ c - V)^k → 0`. -/
theorem arg_tail_ratio_pow_tendsto {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Tendsto (fun V => (P {ω | V + δ ≤ Y fArg ω}).toReal / (P {ω | V ≤ Y fArg ω}).toReal ^ k)
      atTop (𝓝 0) := by
  exact growth_fArg.tendsto_ratio_pow hδ k

/-- **Theorem B(6).** For the unwrapped model phase `Θ` and every `k`, `P(Θ ≥ L) / P(Θ ≤ -L)^k → 0` as
`L → ∞`: an upper crossing
is rarer than any power of a lower one. -/
theorem one_sided_crossing (k : ℕ) :
    Tendsto (fun L => (P {ω | L ≤ thetaM ω}).toReal / (P {ω | thetaM ω ≤ -L}).toReal ^ k)
      atTop (𝓝 0) := by
  exact crossing_one_sided k

/-- The means of the model `log |L|²` coordinates are summable, so `logL2` is the model value. -/
theorem means_summable : Summable mM := by
  exact summable_mM

/-- The large tail of the model `log |L(1, χ̄)|²` has positive probability. -/
theorem large_L_tail_pos (T : ℝ) : 0 < (P {ω | T ≤ logL2 ω}).toReal := by
  exact large_L_tail_pos' T

/-- The small tail of the model `log |L(1, χ̄)|²` has positive probability. -/
theorem small_L_tail_pos (T : ℝ) : 0 < (P {ω | logL2 ω ≤ -T}).toReal := by
  exact small_L_tail_pos' T

end Model

end LockedPhase
