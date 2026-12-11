module

public import Mathlib

@[expose] public section

/-!
# The constants of the argument law of a pinned quartic L-value (statements)

This file is the statement surface for Lean's comparator. It imports only Mathlib. It restates the
definitions of `LockedPhase/Defs.lean` verbatim and states each result with `sorry`;
`LockedPhase/Solution.lean` proves every statement with the same name and type, using the
development in `LockedPhase/`. Comparator checks the theorems listed in `comparator.json`, together
with the definitions their statements use, against the development.
-/

open Real Filter Topology
open Complex (I)

noncomputable section

namespace LockedPhase

/-- The fourth roots of unity, indexed by `Fin 4`: `k ↦ i^k`. -/
def mu4 (k : Fin 4) : ℂ := I ^ (k : ℕ)

/-- `R q z = (1 - z̄/q)/(1 - z/q)`. For `q ≠ 0` and `z ≠ q` it is the squared phase `w / conj w` of the
Euler factor `w = (1 - z/q)⁻¹`; elsewhere it is only the value of this expression under Lean's totalized
division. -/
def R (q : ℝ) (z : ℂ) : ℂ := (1 - (starRingEnd ℂ) z / q) / (1 - z / q)

/-- The mean over `μ₄` of a function of `z`. -/
def avg4 (F : ℂ → ℂ) : ℂ := (1 / 4) * ∑ k : Fin 4, F (mu4 k)

/-- The model sum `∑_q z_q w_q` at the choice `x : T → Fin 4` of fourth roots of unity. -/
def modelSum {T : Type*} [Fintype T] (w : T → ℝ) (x : T → Fin 4) : ℂ :=
  ∑ q, mu4 (x q) * w q

/-- The model mean of `∏_{q ∈ T} R_q(z_q)^m` over independent uniform `z_q ∈ μ₄`, where
`R_q = R (r q)`. -/
def phaseMean {T : Type*} [Fintype T] [DecidableEq T] (r : T → ℝ) (m : ℕ) : ℂ :=
  (1 / 4 : ℂ) ^ Fintype.card T * ∑ x : T → Fin 4, ∏ q, R (r q) (mu4 (x q)) ^ m

/-- The prime `2`. -/
def two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The odd primes. -/
abbrev OddPrime := {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)}

/-- The angle `a_q = arctan(1/q)` at an odd prime. -/
def ang (q : OddPrime) : ℝ := arctan (1 / ((q.1 : ℕ) : ℝ))

/-- `Π_m = ∏_{q odd} cos²(m arctan(1/q))`. -/
def Pi (m : ℕ) : ℝ := ∏' q : OddPrime, Real.cos (m * ang q) ^ 2

/-- The model mean of `∏_{q ∈ S} R_q(z_q)^m` over a finite set `S` of odd primes. -/
def phaseMeanS (S : Finset OddPrime) (m : ℕ) : ℂ :=
  phaseMean (fun q : S => ((q.1.1 : ℕ) : ℝ)) m

/-- The locking constant `Π₁ · i e^{-2i arctan(1/2)}`. -/
def lockConst : ℂ := (Pi 1 : ℂ) * (I * ((3 - 4 * I) / 5))

/-- The log moment generating function of either coordinate of `∑_q z_q/q`, `z_q ∈ μ₄`. -/
def Lambda4 (t : ℝ) : ℝ := ∑' q : OddPrime, Real.log (Real.cosh (t / (2 * ((q.1 : ℕ) : ℝ))) ^ 2)

/-- The log moment generating function of the real model `∑_q ε_q/q`, `ε_q = ±1`. -/
def Lambda2 (t : ℝ) : ℝ := ∑' q : OddPrime, Real.log (Real.cosh (t / ((q.1 : ℕ) : ℝ)))


/-- The twelve smallest odd primes. -/
def firstTwelve : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}

/-- The thirteen smallest odd primes. -/
def firstThirteen : Finset ℕ := insert 43 firstTwelve

/-- An algebraic identity under Lean's totalized inverse and division, for all `q` and `z`. For `q ≠ 0` and
`z ≠ q` it says that `R q z` is the squared phase `w / conj w` of `w = (1 - z/q)⁻¹`; at the pole `z = q`
both sides are `0` and there is no phase. -/
theorem R_eq_div_conj (q : ℝ) (z : ℂ) :
    R q z = (1 - z / q)⁻¹ / (starRingEnd ℂ) ((1 - z / q)⁻¹) := by
  sorry

/-- `(1 + i x)/(1 - i x) = e^{2 i arctan x}`. -/
theorem phase_eq_exp (x : ℝ) :
    (1 + I * x) / (1 - I * x) = Complex.exp (2 * arctan x * I) := by
  sorry

/-- The factor at `2`: `(3 - 4i)/5 = e^{-2i arctan(1/2)}`. -/
theorem factor_at_two : ((3 - 4 * I) / 5 : ℂ) = Complex.exp (-(2 * arctan (1 / 2)) * I) := by
  sorry

/-- The centre of the locked phase: `arctan(3/4) = π/2 - 2 arctan(1/2)`. -/
theorem centre_eq : arctan (3 / 4) = π / 2 - 2 * arctan (1 / 2) := by
  sorry

/-- `e^{i arctan(3/4)} = (4 + 3i)/5 = i (3 - 4i)/5`. -/
theorem exp_centre :
    Complex.exp (arctan (3 / 4) * I) = (4 + 3 * I) / 5 ∧ ((4 + 3 * I) / 5 : ℂ) = I * ((3 - 4 * I) / 5) := by
  sorry

/-- **Per-prime means.** For `q > 1` and every `m`, the mean of `R_q^m` over `μ₄` is
`cos²(m arctan(1/q))`. -/
theorem R_mean_pow {q : ℝ} (hq : 1 < q) (m : ℕ) :
    avg4 (fun z => R q z ^ m) = ((Real.cos (m * arctan (1 / q))) ^ 2 : ℝ) := by
  sorry

/-- The mean of `R_q` over `μ₄` is `q²/(q² + 1)`. -/
theorem R_mean {q : ℝ} (hq : 1 < q) : avg4 (fun z => R q z) = ((q ^ 2 / (q ^ 2 + 1) : ℝ) : ℂ) := by
  sorry

/-- At `z = 1` the Euler factor is the real number `(1 - 1/q)⁻¹`. Stated for every real `q` as an identity
of casts; it is an Euler factor for `q > 1`. -/
theorem axis_real_one (q : ℝ) : (1 - 1 / (q : ℂ))⁻¹ = (((1 - 1 / q)⁻¹ : ℝ) : ℂ) := by
  sorry

/-- At `z = -1` the Euler factor is the real number `(1 + 1/q)⁻¹`. Stated for every real `q`; it is an
Euler factor for `q > 1`. -/
theorem axis_real_neg_one (q : ℝ) : (1 - (-1) / (q : ℂ))⁻¹ = (((1 + 1 / q)⁻¹ : ℝ) : ℂ) := by
  sorry

/-- At `z = εi` (`ε = ±1`) the Euler factor is `(1 + q⁻²)^{-1/2} e^{iε arctan(1/q)}`. Stated for every
real `q` (at `q = 0` both sides are `1`, since `1/0 = 0` in Lean); it is an Euler factor for `q > 1`. -/
theorem axis_imag (q : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (1 - ε * I / (q : ℂ))⁻¹ =
      (((√(1 + (1 / q) ^ 2))⁻¹ : ℝ) : ℂ) * Complex.exp ((ε * arctan (1 / q) : ℝ) * I) := by
  sorry

/-- **The rotation' principle.** Over independent uniform `z_q ∈ μ₄`, the law of `∑_q z_q w_q` is
invariant under multiplication by `i`: for every test function `F`, the sums of `F(i S)` and of
`F(S)` over all choices agree. -/
theorem rotation {T : Type*} [Fintype T] [DecidableEq T] {β : Type*} [AddCommMonoid β]
    (w : T → ℝ) (F : ℂ → β) :
    ∑ x : T → Fin 4, F (I * modelSum w x) = ∑ x : T → Fin 4, F (modelSum w x) := by
  sorry

/-- The real and imaginary parts of the model sum have the same law. -/
theorem rotation_re_im {T : Type*} [Fintype T] [DecidableEq T] {β : Type*} [AddCommMonoid β]
    (w : T → ℝ) (G : ℝ → β) :
    ∑ x : T → Fin 4, G (modelSum w x).re = ∑ x : T → Fin 4, G (modelSum w x).im := by
  sorry

/-- The law of the real part of the model sum is symmetric. -/
theorem rotation_symm {T : Type*} [Fintype T] [DecidableEq T] {β : Type*} [AddCommMonoid β]
    (w : T → ℝ) (G : ℝ → β) :
    ∑ x : T → Fin 4, G (-(modelSum w x).re) = ∑ x : T → Fin 4, G (modelSum w x).re := by
  sorry

/-- **Independence.** The model mean factors: it is `∏_q cos²(m arctan(1/r_q))`. -/
theorem phaseMean_eq {T : Type*} [Fintype T] [DecidableEq T] (r : T → ℝ) (hr : ∀ q, 1 < r q)
    (m : ℕ) :
    phaseMean r m = ((∏ q, Real.cos (m * arctan (1 / r q)) ^ 2 : ℝ) : ℂ) := by
  sorry

/-- **The local moment generating function.** `E_{z ∈ μ₄} e^{t Re z / q} = cosh²(t/(2q))`. Stated for
every real `q`; at `q = 0` both sides are `1`, since `x/0 = 0` in Lean. -/
theorem mgf_local (t q : ℝ) :
    (1 / 4 : ℝ) * ∑ k : Fin 4, Real.exp (t * (mu4 k).re / q) = Real.cosh (t / (2 * q)) ^ 2 := by
  sorry

/-- **The squared real rate.** `Λ₄(t) = 2 Λ₂(t/2)`. -/
theorem Lambda4_eq (t : ℝ) : Lambda4 t = 2 * Lambda2 (t / 2) := by
  sorry

/-- `∏_{q odd} (1 + q⁻²)⁻¹ = π²/12`, in the form `∏_{q odd} cos²(arctan(1/q))`. -/
theorem hasProd_Pi_one : HasProd (fun q : OddPrime => Real.cos (ang q) ^ 2) (π ^ 2 / 12) := by
  sorry

/-- `∏_{q odd} ((1 - q⁻²)/(1 + q⁻²))² = 4/9`, in the form `∏_{q odd} cos²(2 arctan(1/q))`. -/
theorem hasProd_Pi_two :
    HasProd (fun q : OddPrime => Real.cos (2 * ang q) ^ 2) (4 / 9) := by
  sorry

theorem Pi_one : Pi 1 = π ^ 2 / 12 := by
  sorry

theorem Pi_two : Pi 2 = 4 / 9 := by
  sorry

/-- **`(q + i)/(q - i)` is not a root of unity** for an integer `q ≥ 2`. Its trace
`z + z⁻¹ = 2(q² - 1)/(q² + 1)` lies strictly between `1` and `2`, so it is not an integer, while
the trace of a root of unity is an algebraic integer. -/
theorem not_rootOfUnity (q : ℤ) (hq : 2 ≤ q) {n : ℕ} (hn : 0 < n) :
    (((q : ℂ) + I) / ((q : ℂ) - I)) ^ n ≠ 1 := by
  sorry

/-- `cos(m arctan(1/q)) ≠ 0` for every integer `q ≥ 2` and every `m`. -/
theorem cos_ne_zero (q : ℤ) (hq : 2 ≤ q) (m : ℕ) : Real.cos (m * arctan (1 / (q : ℝ))) ≠ 0 := by
  sorry

/-- **`Π_m > 0` for every `m`.** -/
theorem Pi_pos (m : ℕ) : 0 < Pi m := by
  sorry

/-- **The model mean of `e^{2imΘ}` (without the factor at `2`) tends to `Π_m`.** -/
theorem tendsto_phaseMean (m : ℕ) :
    Tendsto (fun S : Finset OddPrime => phaseMeanS S m) atTop (𝓝 (Pi m : ℂ)) := by
  sorry

/-- **The locking constant** is `(π²/12)(4 + 3i)/5 = Π₁ e^{i arctan(3/4)}`. -/
theorem lockConst_eq :
    lockConst = ((π ^ 2 / 12 : ℝ) : ℂ) * ((4 + 3 * I) / 5) ∧
      lockConst = (Pi 1 : ℂ) * Complex.exp (arctan (3 / 4) * I) := by
  sorry

/-- **The pinning constant.** `(4/5) ∏_{q odd} (1 + q⁻²)⁻¹ = π²/15`, where `4/5` is the factor
`(1 + 2⁻²)⁻¹ = cos²(arctan(1/2))` at `2`. -/
theorem pinConst_eq :
    Real.cos (arctan (1 / 2)) ^ 2 * Pi 1 = π ^ 2 / 15 ∧ Real.cos (arctan (1 / 2)) ^ 2 = 4 / 5 := by
  sorry

/-- **Twelve steps are not enough.** If at most `12` odd primes move the phase, then
`-arctan(1/2) - ∑_{q ∈ S} arctan(1/q) > -π/2`. -/
theorem twelve_steps_short (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) (hc : S.card ≤ 12) :
    -(π / 2) < -arctan (1 / 2) - ∑ q ∈ S, arctan (1 / (q : ℝ)) := by
  sorry

/-- **Thirteen steps cross.** The thirteen smallest odd primes, all moving the phase down, give
`-arctan(1/2) - ∑_{q ≤ 43} arctan(1/q) < -π/2`. -/
theorem thirteen_steps_cross :
    (firstThirteen.card = 13 ∧ ∀ q ∈ firstThirteen, q.Prime ∧ q ≠ 2) ∧
      -arctan (1 / 2) - ∑ q ∈ firstThirteen, arctan (1 / (q : ℝ)) < -(π / 2) := by
  sorry

/-- `1 + ix = √(1 + x²) e^{i arctan x}` (Lemma 3.1, first identity). -/
theorem one_add_I_mul_eq (x : ℝ) :
    (1 + I * x : ℂ) = (√(1 + x ^ 2) : ℝ) * Complex.exp (arctan x * I) := by
  sorry

/-- **The factor at `2`** as a squared phase: `R_2(-i) = (3 - 4i)/5`, the value at `z = conj(χ(2)) = -i`. -/
theorem R_two_neg_I : R 2 (-I) = (3 - 4 * I) / 5 := by
  sorry

/-- `Π_m` is the value of a convergent product, for every `m`. -/
theorem hasProd_Pi (m : ℕ) :
    HasProd (fun q : OddPrime => Real.cos (m * ang q) ^ 2) (Pi m) := by
  sorry

/-- `∏_{q odd} (1 + q⁻²)⁻¹ = π²/12`. -/
theorem hasProd_one_add_inv_sq :
    HasProd (fun q : OddPrime => (1 + (1 / ((q.1 : ℕ) : ℝ)) ^ 2)⁻¹) (π ^ 2 / 12) := by
  sorry

/-- `∏_{q odd} ((1 - q⁻²)/(1 + q⁻²))² = 4/9`. -/
theorem hasProd_ratio_sq :
    HasProd (fun q : OddPrime => ((1 - (1 / ((q.1 : ℕ) : ℝ)) ^ 2) / (1 + (1 / ((q.1 : ℕ) : ℝ)) ^ 2)) ^ 2)
      (4 / 9) := by
  sorry

/-- The series `Λ₂(t) = ∑_{q odd} log cosh(t/q)` converges, for every `t`. -/
theorem summable_Lambda2 (t : ℝ) :
    Summable (fun q : OddPrime => Real.log (Real.cosh (t / ((q.1 : ℕ) : ℝ)))) := by
  sorry

/-- The series `Λ₄(t) = ∑_{q odd} log cosh²(t/(2q))` converges, for every `t`. -/
theorem summable_Lambda4 (t : ℝ) :
    Summable (fun q : OddPrime => Real.log (Real.cosh (t / (2 * ((q.1 : ℕ) : ℝ))) ^ 2)) := by
  sorry


/-! ## The model as a probability space (version 1.1)

The definitions of `LockedPhase/Prob/` used by the statements below, restated verbatim. -/

section Model

open MeasureTheory ProbabilityTheory

/-- The uniform probability measure on `Fin 4`. -/
def unif4 : Measure (Fin 4) := ((4 : ℕ) : ENNReal)⁻¹ • Measure.count

instance instProbUnif4 : IsProbabilityMeasure unif4 := by
  constructor
  simp [unif4, Measure.count_univ]
  rw [ENNReal.inv_mul_cancel] <;> norm_num

/-- The model probability measure on `ℕ → Fin 4`. -/
def P : Measure (ℕ → Fin 4) := Measure.infinitePi (fun _ => unif4)

/-- The coordinate variable `f n (ω n)`. -/
def X (f : ℕ → Fin 4 → ℝ) (n : ℕ) (ω : ℕ → Fin 4) : ℝ := f n (ω n)

/-- The partial sum `∑_{n ≤ N} f n (ω n)`. -/
def S (f : ℕ → Fin 4 → ℝ) (N : ℕ) (ω : ℕ → Fin 4) : ℝ := ∑ n ∈ Finset.range (N + 1), X f n ω

/-- The limit of the model series (`0` where the partial sums diverge). -/
def Y (f : ℕ → Fin 4 → ℝ) (ω : ℕ → Fin 4) : ℝ := limUnder atTop (fun N => S f N ω)

/-- The `n`-th odd prime: `oddP 0 = 3`, `oddP 1 = 5`, ... -/
def oddP (n : ℕ) : ℕ := Nat.nth Nat.Prime (n + 1)

/-- The scale `r n = oddP n` as a real number. -/
def rP (n : ℕ) : ℝ := oddP n

/-- `-s_q` at `z = i^k`: `0, a_q, 0, -a_q`. -/
def fArg (n : ℕ) (k : Fin 4) : ℝ := (![0, 1, 0, -1] k : ℝ) * arctan (1 / rP n)

/-- `x = 1 / q`. -/
def xP (n : ℕ) : ℝ := 1 / rP n

/-- The contribution of the odd prime `oddP n` to `log |L|²`, at `z = i^k`. -/
def ell (n : ℕ) (k : Fin 4) : ℝ :=
  ![-((2 : ℕ) : ℝ) * log (1 - xP n), -log (1 + xP n ^ 2), -((2 : ℕ) : ℝ) * log (1 + xP n),
    -log (1 + xP n ^ 2)] k

/-- The mean of `ell n`. -/
def mM (n : ℕ) : ℝ := (1 / ((4 : ℕ) : ℝ)) * ∑ k, ell n k

/-- The centred coordinate. -/
def fM (n : ℕ) (k : Fin 4) : ℝ := ell n k - mM n

/-- The model value of `log |L(1, χ̄)|²`. -/
def logL2 (ω : ℕ → Fin 4) : ℝ := log (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) + ∑' n, mM n + Y fM ω

/-- Its value when every `z_q = i`. -/
def logL2i : ℝ := log (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) + ∑' n, -log (1 + xP n ^ 2)

/-- The unwrapped model phase `Θ = -arctan(1/2) + Σ_q s_q`: the real sum of the angles of the local Euler
factors of the model `L(1, χ̄)`, not reduced modulo `2π` (it is not a principal argument, and its tails are
unbounded in both directions). Here `Y fArg = -Σ_q s_q`. -/
def thetaM (ω : ℕ → Fin 4) : ℝ := -arctan (1 / ((2 : ℕ) : ℝ)) - Y fArg ω

/-- The model series for the argument and for `log |L|²` converge almost surely. -/
theorem model_converges :
    (∀ᵐ ω ∂P, ∃ c, Tendsto (fun N => S fArg N ω) atTop (𝓝 c)) ∧
      (∀ᵐ ω ∂P, ∃ c, Tendsto (fun N => S fM N ω) atTop (𝓝 c)) := by
  sorry

/-- Every lower tail of the unwrapped model phase has positive probability: `P(Θ ≤ c - V) > 0` for every
real `V`, `c = -arctan(1/2)`, since `{V ≤ Y fArg} = {Θ ≤ c - V}`. -/
theorem arg_tail_pos (V : ℝ) : 0 < (P {ω | V ≤ Y fArg ω}).toReal := by
  sorry

/-- **Theorem B(2), Theorem 7.4.** For the unwrapped model phase `Θ = c - Y fArg`,
`P(Θ ≤ c - V - δ) / P(Θ ≤ c - V) → 0` as `V → ∞`. -/
theorem arg_tail_ratio_tendsto {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun V => (P {ω | V + δ ≤ Y fArg ω}).toReal / (P {ω | V ≤ Y fArg ω}).toReal) atTop
      (𝓝 0) := by
  sorry

/-- **Proposition 8.1.** Given `Θ ≤ c - V` (unwrapped model phase), `z_q = i` at the odd prime `q = oddP n₀` with conditional
probability tending to `1`. -/
theorem arg_pin_tendsto (n₀ : ℕ) :
    Tendsto (fun V => (P {ω | V ≤ Y fArg ω ∧ ω n₀ ≠ 1}).toReal / (P {ω | V ≤ Y fArg ω}).toReal)
      atTop (𝓝 0) := by
  sorry

/-- The pinned value: `log(4/5) + ∑_q ℓ_q(i) = log(π²/15)`. -/
theorem pinned_value : logL2i = log (π ^ 2 / 15) := by
  sorry

/-- **Theorem B(4).** On the product probability space, given `Θ ≤ -arctan(1/2) - V` for the unwrapped model
phase `Θ`, the model log modulus `logL2` converges in conditional probability to `log(π²/15)` as `V → ∞`.
Under the class-number normalization `h⁻/p = |L(1, χ)|²/(2π²)`, this value corresponds to the model
prediction `h⁻/p = 1/30`. The class-number formula and the passage from the model to the primes `p` are not
formalized and not claimed. -/
theorem deep_crossing_class_number {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun V =>
      (P {ω | thetaM ω ≤ -arctan (1 / 2) - V ∧ ε < |logL2 ω - log (π ^ 2 / 15)|}).toReal /
      (P {ω | thetaM ω ≤ -arctan (1 / 2) - V}).toReal) atTop (𝓝 0) := by
  sorry

/-- **Theorem B(5), large values.** Given `logL2 ≥ T`, the unwrapped model phase `Θ` converges in
probability to `-arctan(1/2)` as `T → ∞`. -/
theorem large_L_phase {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (P {ω | T ≤ logL2 ω ∧ ε ≤ |thetaM ω + arctan (1 / 2)|}).toReal /
      (P {ω | T ≤ logL2 ω}).toReal) atTop (𝓝 0) := by
  sorry

/-- **Theorem B(5), small values.** Given `logL2 ≤ -T`, the unwrapped model phase `Θ` converges in
probability to `-arctan(1/2)` as `T → ∞`. -/
theorem small_L_phase {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (P {ω | logL2 ω ≤ -T ∧ ε ≤ |thetaM ω + arctan (1 / 2)|}).toReal /
      (P {ω | logL2 ω ≤ -T}).toReal) atTop (𝓝 0) := by
  sorry

/-- The lower tail of the unwrapped model phase is faster than any power:
`P(Θ ≤ c - V - δ) / P(Θ ≤ c - V)^k → 0`. -/
theorem arg_tail_ratio_pow_tendsto {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Tendsto (fun V => (P {ω | V + δ ≤ Y fArg ω}).toReal / (P {ω | V ≤ Y fArg ω}).toReal ^ k)
      atTop (𝓝 0) := by
  sorry

/-- **Theorem B(6).** For the unwrapped model phase `Θ` and every `k`, `P(Θ ≥ L) / P(Θ ≤ -L)^k → 0` as
`L → ∞`: an upper crossing
is rarer than any power of a lower one. -/
theorem one_sided_crossing (k : ℕ) :
    Tendsto (fun L => (P {ω | L ≤ thetaM ω}).toReal / (P {ω | thetaM ω ≤ -L}).toReal ^ k)
      atTop (𝓝 0) := by
  sorry

/-- The means of the model `log |L|²` coordinates are summable, so `logL2` is the model value. -/
theorem means_summable : Summable mM := by
  sorry

/-- The large tail of the model `log |L(1, χ̄)|²` has positive probability. -/
theorem large_L_tail_pos (T : ℝ) : 0 < (P {ω | T ≤ logL2 ω}).toReal := by
  sorry

/-- The small tail of the model `log |L(1, χ̄)|²` has positive probability. -/
theorem small_L_tail_pos (T : ℝ) : 0 < (P {ω | logL2 ω ≤ -T}).toReal := by
  sorry

end Model

end LockedPhase
