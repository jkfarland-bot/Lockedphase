module

public import LockedPhase.Euler

@[expose] public section

/-!
# The random model: the axis lemma, the rotation' principle and the rate function

* `axis_real`, `axis_imag'`: at `z = ±1` the Euler factor `(1 - z/q)⁻¹` is real; at `z = ±i` it is
  `(1 + q⁻²)^{-1/2} e^{±i arctan(1/q)}`. So each prime moves either the modulus or the phase.
* `rotation'`: for weights `w_q`, the law of `∑_q z_q w_q` over independent uniform `z_q ∈ μ₄` is
  invariant under multiplication by `i`.
* `rotation_re_im'`, `rotation_symm'`: its real and imaginary parts have the same law, and that law is
  symmetric.
* `phaseMean_eq'`: the model mean of `∏_{q ∈ S} R_q(z_q)^m` is `∏_{q ∈ S} cos²(m arctan(1/q))`.
* `mgf_local'`: `E_{z ∈ μ₄} e^{t Re z / q} = cosh²(t/(2q))`.
* `Lambda4_eq'`: `Λ₄(t) = 2 Λ₂(t/2)`.
-/

open Real
open Complex (I conj_I ofReal_ne_zero ofReal_cos ofReal_sin exp_mul_I I_sq)

noncomputable section

namespace LockedPhase

/-! ## The axis lemma -/

/-- At `z = 1` the Euler factor is the real number `(1 - 1/q)⁻¹`. Stated for every real `q` as an identity
of casts; it is an Euler factor for `q > 1`. -/
theorem axis_real_one' (q : ℝ) : (1 - 1 / (q : ℂ))⁻¹ = (((1 - 1 / q)⁻¹ : ℝ) : ℂ) := by
  push_cast; rfl

/-- At `z = -1` the Euler factor is the real number `(1 + 1/q)⁻¹`. Stated for every real `q`; it is an
Euler factor for `q > 1`. -/
theorem axis_real_neg_one' (q : ℝ) : (1 - (-1) / (q : ℂ))⁻¹ = (((1 + 1 / q)⁻¹ : ℝ) : ℂ) := by
  push_cast; ring

/-- At `z = εi` (`ε = ±1`) the Euler factor is `(1 + q⁻²)^{-1/2} e^{iε arctan(1/q)}`. Stated for every
real `q` (at `q = 0` both sides are `1`, since `1/0 = 0` in Lean); it is an Euler factor for `q > 1`. -/
theorem axis_imag' (q : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (1 - ε * I / (q : ℂ))⁻¹ =
      (((√(1 + (1 / q) ^ 2))⁻¹ : ℝ) : ℂ) * Complex.exp ((ε * arctan (1 / q) : ℝ) * I) := by
  have hs : ((√(1 + (1 / q) ^ 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rcases hε with rfl | rfl
  · have h := one_sub_I_mul_eq (1 / q)
    rw [show (1 - ((1 : ℝ) : ℂ) * I / (q : ℂ)) = 1 - I * ((1 / q : ℝ) : ℂ) by push_cast; ring, h,
      mul_inv, ← Complex.exp_neg, neg_neg]
    push_cast; ring_nf
  · have h := one_add_I_mul_eq' (1 / q)
    rw [show (1 - ((-1 : ℝ) : ℂ) * I / (q : ℂ)) = 1 + I * ((1 / q : ℝ) : ℂ) by push_cast; ring, h,
      mul_inv, ← Complex.exp_neg]
    push_cast; ring_nf

/-! ## The rotation' principle -/

lemma mu4_succ (k : Fin 4) : mu4 (k + 1) = I * mu4 k := by
  fin_cases k
  · simp [mu4]
  · simp [mu4, pow_two]
  · simp [mu4, pow_succ]
  · show I ^ 0 = I * I ^ 3
    rw [← pow_succ', Complex.I_pow_four, pow_zero]

lemma modelSum_shift {T : Type*} [Fintype T] (w : T → ℝ) (x : T → Fin 4) :
    modelSum w (x + 1) = I * modelSum w x := by
  simp only [modelSum, Pi.add_apply, Pi.one_apply, mu4_succ, Finset.mul_sum, mul_assoc]

/-- **The rotation' principle.** Over independent uniform `z_q ∈ μ₄`, the law of `∑_q z_q w_q` is
invariant under multiplication by `i`: for every test function `F`, the sums of `F(i S)` and of
`F(S)` over all choices agree. -/
theorem rotation' {T : Type*} [Fintype T] [DecidableEq T] {β : Type*} [AddCommMonoid β]
    (w : T → ℝ) (F : ℂ → β) :
    ∑ x : T → Fin 4, F (I * modelSum w x) = ∑ x : T → Fin 4, F (modelSum w x) := by
  exact Fintype.sum_equiv (Equiv.addRight (1 : T → Fin 4)) _ _
    (fun x => by simp [modelSum_shift])

/-- The real and imaginary parts of the model sum have the same law. -/
theorem rotation_re_im' {T : Type*} [Fintype T] [DecidableEq T] {β : Type*} [AddCommMonoid β]
    (w : T → ℝ) (G : ℝ → β) :
    ∑ x : T → Fin 4, G (modelSum w x).re = ∑ x : T → Fin 4, G (modelSum w x).im := by
  have h := fun F : ℂ → β => rotation' w F
  rw [← h (fun u => G u.re), ← h (fun u => G (I * u).re), ← h (fun u => G (I * (I * u)).re)]
  congr 1; funext x
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- The law of the real part of the model sum is symmetric. -/
theorem rotation_symm' {T : Type*} [Fintype T] [DecidableEq T] {β : Type*} [AddCommMonoid β]
    (w : T → ℝ) (G : ℝ → β) :
    ∑ x : T → Fin 4, G (-(modelSum w x).re) = ∑ x : T → Fin 4, G (modelSum w x).re := by
  have h := fun F : ℂ → β => rotation' w F
  rw [← h (fun u => G u.re), ← h (fun u => G (I * u).re)]
  congr 1; funext x
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-! ## The joint phase mean -/

/-- **Independence.** The model mean factors: it is `∏_q cos²(m arctan(1/r_q))`. -/
theorem phaseMean_eq' {T : Type*} [Fintype T] [DecidableEq T] (r : T → ℝ) (hr : ∀ q, 1 < r q)
    (m : ℕ) :
    phaseMean r m = ((∏ q, Real.cos (m * arctan (1 / r q)) ^ 2 : ℝ) : ℂ) := by
  unfold phaseMean
  rw [← Fintype.prod_sum (fun q (k : Fin 4) => R (r q) (mu4 k) ^ m)]
  push_cast
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun q _ => ?_)
  have := R_mean_pow' (hr q) m
  unfold avg4 at this
  rw [this]; push_cast; rfl

/-! ## The rate function -/

lemma cosh_half_sq (s : ℝ) : Real.cosh (s / 2) ^ 2 = (Real.exp s + Real.exp (-s) + 2) / 4 := by
  rw [Real.cosh_eq]
  have h1 : Real.exp s = Real.exp (s / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp (-s) = Real.exp (-(s / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h3 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by rw [← Real.exp_add]; simp
  rw [h1, h2]; linear_combination (1 / 2 : ℝ) * h3

/-- **The local moment generating function.** `E_{z ∈ μ₄} e^{t Re z / q} = cosh²(t/(2q))`. Stated for
every real `q`; at `q = 0` both sides are `1`, since `x/0 = 0` in Lean. -/
theorem mgf_local' (t q : ℝ) :
    (1 / 4 : ℝ) * ∑ k : Fin 4, Real.exp (t * (mu4 k).re / q) = Real.cosh (t / (2 * q)) ^ 2 := by
  rw [show t / (2 * q) = (t / q) / 2 by ring, cosh_half_sq]
  simp [Fin.sum_univ_four, mu4, pow_three, neg_div]
  ring

/-- **The squared real rate.** `Λ₄(t) = 2 Λ₂(t/2)`. -/
theorem Lambda4_eq' (t : ℝ) : Lambda4 t = 2 * Lambda2 (t / 2) := by
  unfold Lambda4 Lambda2
  rw [← tsum_mul_left]
  congr 1; funext q
  rw [Real.log_pow, show t / (2 * ((q.1 : ℕ) : ℝ)) = t / 2 / ((q.1 : ℕ) : ℝ) by ring]
  push_cast; ring

end LockedPhase
