module

public import LockedPhase.Defs

@[expose] public section

/-!
# The local phase factor at one prime

For a real `q` and `z ∈ μ₄`, the Euler factor `w = (1 - z/q)⁻¹` has squared phase
`w / conj w = R q z = (1 - conj z / q) / (1 - z / q)`.

* `one_add_I_mul_eq`: `1 + i x = √(1 + x²) e^{i arctan x}`.
* `phase_eq_exp'`: `(1 + i x)/(1 - i x) = e^{2i arctan x}`.
* `factor_at_two'`: `(3 - 4i)/5 = e^{-2i arctan(1/2)}`.
* `centre_eq'`: `arctan(3/4) = π/2 - 2 arctan(1/2)`, and `i (3 - 4i)/5 = e^{i arctan(3/4)}`.
* `R_mean_pow'`: the mean of `R_q^m` over `μ₄` is `cos²(m arctan(1/q))`.
* `R_mean'`: the mean of `R_q` over `μ₄` is `q²/(q² + 1)`.
* `axis_real`, `axis_imag'`: the axis lemma.
-/

open Real
open Complex (I conj_I ofReal_ne_zero ofReal_cos ofReal_sin exp_mul_I I_sq)

noncomputable section

namespace LockedPhase

lemma sum_fin4 (F : ℂ → ℂ) : ∑ k : Fin 4, F (mu4 k) = F 1 + F I + F (-1) + F (-I) := by
  simp [Fin.sum_univ_four, mu4, pow_three]

theorem R_eq_div_conj' (q : ℝ) (z : ℂ) :
    R q z = (1 - z / q)⁻¹ / (starRingEnd ℂ) ((1 - z / q)⁻¹) := by
  unfold R
  rw [map_inv₀, map_sub, map_one, map_div₀, Complex.conj_ofReal, div_inv_eq_mul, div_eq_mul_inv, mul_comm]

/-- `1 + ix = √(1 + x²) e^{i arctan x}` (Lemma 3.1, first identity). -/
theorem one_add_I_mul_eq' (x : ℝ) :
    (1 + I * x : ℂ) = (√(1 + x ^ 2) : ℝ) * Complex.exp (arctan x * I) := by
  have hs : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
  apply Complex.ext <;> simp <;> field_simp

lemma one_sub_I_mul_eq (x : ℝ) :
    (1 - I * x : ℂ) = (√(1 + x ^ 2) : ℝ) * Complex.exp (-(arctan x * I)) := by
  have h := one_add_I_mul_eq' (-x)
  rw [Real.arctan_neg, neg_sq, Complex.ofReal_neg, Complex.ofReal_neg, neg_mul] at h
  rw [← h]; ring

/-- `(1 + i x)/(1 - i x) = e^{2 i arctan x}`. -/
theorem phase_eq_exp' (x : ℝ) :
    (1 + I * x) / (1 - I * x) = Complex.exp (2 * arctan x * I) := by
  have hs : ((√(1 + x ^ 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [one_add_I_mul_eq', one_sub_I_mul_eq, mul_div_mul_left _ _ hs, ← Complex.exp_sub]
  congr 1; ring

/-- The factor at `2`: `(3 - 4i)/5 = e^{-2i arctan(1/2)}`. -/
theorem factor_at_two' : ((3 - 4 * I) / 5 : ℂ) = Complex.exp (-(2 * arctan (1 / 2)) * I) := by
  have h := phase_eq_exp' (-(1 / 2))
  simp only [Real.arctan_neg, Complex.ofReal_neg] at h
  rw [show -(2 * ((arctan (1 / 2) : ℝ) : ℂ)) * I = 2 * -((arctan (1 / 2) : ℝ) : ℂ) * I by ring,
    ← h]
  have : (1 - I * -(((1 / 2) : ℝ) : ℂ) : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  rw [eq_div_iff this]
  push_cast
  ring_nf
  rw [I_sq]; ring

/-- The centre of the locked phase: `arctan(3/4) = π/2 - 2 arctan(1/2)`. -/
theorem centre_eq' : arctan (3 / 4) = π / 2 - 2 * arctan (1 / 2) := by
  have h2 : 2 * arctan (1 / 2) = arctan (4 / 3) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]; norm_num
  rw [h2, show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.arctan_inv_of_pos (by norm_num)]

/-- `e^{i arctan(3/4)} = (4 + 3i)/5 = i (3 - 4i)/5`. -/
theorem exp_centre' :
    Complex.exp (arctan (3 / 4) * I) = (4 + 3 * I) / 5 ∧ ((4 + 3 * I) / 5 : ℂ) = I * ((3 - 4 * I) / 5) := by
  constructor
  · have h := one_add_I_mul_eq' (3 / 4)
    have hs : √(1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
      rw [show (1 + (3 / 4 : ℝ) ^ 2) = (5 / 4) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hs] at h
    have h' : Complex.exp (arctan (3 / 4) * I) = (1 + I * ((3 / 4 : ℝ) : ℂ)) / ((5 / 4 : ℝ) : ℂ) := by
      rw [h]; field_simp
    rw [h']; push_cast; field_simp
  · ring_nf; rw [I_sq]; ring

lemma R_one {q : ℝ} (hq : 1 < q) : R q 1 = 1 := by
  have : (1 - 1 / (q : ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp at this
    have hq' : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    linarith
  simp only [R, map_one]
  exact div_self this

lemma R_neg_one (q : ℝ) (hq : 1 < q) : R q (-1) = 1 := by
  have : (1 - (-1) / (q : ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp at this
    have hq0 : 0 < q := by linarith
    have : (1 : ℝ) + q⁻¹ = 0 := by
      rw [← this]; ring
    have : 0 < (1 : ℝ) + q⁻¹ := by positivity
    linarith
  simp only [R, map_neg, map_one]
  exact div_self this

lemma R_I (q : ℝ) : R q I = Complex.exp (2 * arctan (1 / q) * I) := by
  rw [← phase_eq_exp']
  simp only [R, conj_I]
  push_cast
  congr 1 <;> ring

lemma R_neg_I (q : ℝ) : R q (-I) = Complex.exp (-(2 * arctan (1 / q) * I)) := by
  have h := phase_eq_exp' (-(1 / q))
  simp only [Real.arctan_neg, Complex.ofReal_neg] at h
  simp only [R, map_neg, conj_I, neg_neg]
  rw [show -(2 * ((arctan (1 / q) : ℝ) : ℂ) * I) = 2 * -((arctan (1 / q) : ℝ) : ℂ) * I by ring,
    ← h]
  push_cast
  congr 1 <;> ring

/-- **Per-prime means.** For `q > 1` and every `m`, the mean of `R_q^m` over `μ₄` is
`cos²(m arctan(1/q))`. -/
theorem R_mean_pow' {q : ℝ} (hq : 1 < q) (m : ℕ) :
    avg4 (fun z => R q z ^ m) = ((Real.cos (m * arctan (1 / q))) ^ 2 : ℝ) := by
  unfold avg4
  rw [sum_fin4 (fun z => R q z ^ m)]
  simp only [R_one hq, R_neg_one q hq, R_I, R_neg_I, one_pow, ← Complex.exp_nat_mul]
  set a := arctan (1 / q)
  rw [show (m : ℂ) * -(2 * (a : ℂ) * I) = -(((2 * (m * a) : ℝ) : ℂ) * I) by push_cast; ring,
    show (m : ℂ) * (2 * (a : ℂ) * I) = ((2 * (m * a) : ℝ) : ℂ) * I by push_cast; ring]
  have hc : Complex.exp (((2 * (m * a) : ℝ) : ℂ) * I) + Complex.exp (-(((2 * (m * a) : ℝ) : ℂ) * I))
      = 2 * ((Real.cos (2 * (m * a)) : ℝ) : ℂ) := by
    rw [ofReal_cos, Complex.cos, ← neg_mul]; ring
  have hc2 : ((Real.cos (m * a) ^ 2 : ℝ) : ℂ) = 1 / 2 + ((Real.cos (2 * (m * a)) : ℝ) : ℂ) / 2 := by
    rw [Real.cos_sq]; push_cast; ring
  rw [hc2]
  linear_combination (1 / 4 : ℂ) * hc

lemma cos_sq_arctan (x : ℝ) : Real.cos (arctan x) ^ 2 = 1 / (1 + x ^ 2) := by
  rw [Real.cos_arctan, div_pow, Real.sq_sqrt (by positivity), one_pow]

/-- The mean of `R_q` over `μ₄` is `q²/(q² + 1)`. -/
theorem R_mean' {q : ℝ} (hq : 1 < q) : avg4 (fun z => R q z) = ((q ^ 2 / (q ^ 2 + 1) : ℝ) : ℂ) := by
  have h := R_mean_pow' hq 1
  simp only [pow_one, Nat.cast_one, one_mul] at h
  rw [h, cos_sq_arctan]
  have : q ≠ 0 := by linarith
  congr 1; field_simp

/-- **The factor at `2`** as a squared phase: `R_2(-i) = (3 - 4i)/5`, the value at `z = conj(χ(2)) = -i`. -/
theorem R_two_neg_I' : R 2 (-I) = (3 - 4 * I) / 5 := by
  rw [R_neg_I, factor_at_two']
  congr 1
  ring

end LockedPhase
