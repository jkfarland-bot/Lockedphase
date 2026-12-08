module

public import LockedPhase.Model

@[expose] public section

/-!
# The constants of the locked phase

* `Pi m = ∏_{q odd} cos²(m arctan(1/q))`, the limit of the model mean of `e^{2imΘ}` without the
  factor at `2` (`tendsto_phaseMean'`).
* `hasProd_Pi_one'`, `Pi_one'`: `Π₁ = π²/12`.
* `hasProd_Pi_two'`, `Pi_two'`: `Π₂ = 4/9`.
* `not_rootOfUnity'`: for an integer `q ≥ 2`, `(q + i)/(q - i)` is not a root of unity.
* `cos_ne_zero'`, `Pi_pos'`: `Π_m > 0` for every `m`.
* `lockConst_eq'`: the locking constant `Π₁ · i (3 - 4i)/5 = (π²/12)(4 + 3i)/5 = Π₁ e^{i arctan(3/4)}`.
* `pinConst_eq'`: the pinning constant `(4/5) Π₁ = π²/15`.
-/

open Real Filter Topology
open Complex (I conj_I ofReal_ne_zero ofReal_cos ofReal_sin exp_mul_I I_sq)

noncomputable section

namespace LockedPhase

lemma one_lt_q (q : OddPrime) : (1 : ℝ) < ((q.1 : ℕ) : ℝ) := by
  exact_mod_cast q.1.prop.one_lt

lemma inv_sq_lt_one (q : OddPrime) : (1 / ((q.1 : ℕ) : ℝ)) ^ 2 < 1 :=
  pow_inv_q_lt_one q.1 (by norm_num)

/-! ## `Π₁` and `Π₂` -/

/-- `∏_{q odd} (1 + q⁻²)⁻¹ = π²/12`, in the form `∏_{q odd} cos²(arctan(1/q))`. -/
theorem hasProd_Pi_one' : HasProd (fun q : OddPrime => Real.cos (ang q) ^ 2) (π ^ 2 / 12) := by
  have h4 := hasProd_zetaN {two} (by norm_num : 2 ≤ 4)
  have h2 := (hasProd_zetaN {two} (le_refl 2)).inv₀ (zetaN_pos _ (le_refl 2)).ne'
  have h := h4.mul h2
  rw [zetaN_two_four, zetaN_two_two] at h
  convert h using 1
  · funext q
    rw [ang, cos_sq_arctan, inv_inv]
    have h1 : 1 - (1 / ((q.1 : ℕ) : ℝ)) ^ 2 ≠ 0 := (sub_pos.mpr (inv_sq_lt_one q)).ne'
    have h3 : 1 + (1 / ((q.1 : ℕ) : ℝ)) ^ 2 ≠ 0 := by positivity
    rw [show (1 - (1 / ((q.1 : ℕ) : ℝ)) ^ 4) = (1 - (1 / ((q.1 : ℕ) : ℝ)) ^ 2) *
      (1 + (1 / ((q.1 : ℕ) : ℝ)) ^ 2) by ring, mul_inv, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ h1, one_mul, one_div]
  · have : π ≠ 0 := pi_ne_zero
    field_simp; ring

lemma cos_two_arctan (x : ℝ) : Real.cos (2 * arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
  rw [Real.cos_two_mul, cos_sq_arctan]
  have : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- `∏_{q odd} ((1 - q⁻²)/(1 + q⁻²))² = 4/9`, in the form `∏_{q odd} cos²(2 arctan(1/q))`. -/
theorem hasProd_Pi_two' :
    HasProd (fun q : OddPrime => Real.cos (2 * ang q) ^ 2) (4 / 9) := by
  have h4 := hasProd_zetaN {two} (by norm_num : 2 ≤ 4)
  have h2 := (hasProd_zetaN {two} (le_refl 2)).inv₀ (zetaN_pos _ (le_refl 2)).ne'
  have h := (h4.mul (h2.mul h2))
  rw [zetaN_two_four, zetaN_two_two] at h
  have h' := h.mul h
  convert h' using 1
  · funext q
    rw [ang, cos_two_arctan, inv_inv]
    have h1 : 1 - (1 / ((q.1 : ℕ) : ℝ)) ^ 2 ≠ 0 := (sub_pos.mpr (inv_sq_lt_one q)).ne'
    have h3 : 1 + (1 / ((q.1 : ℕ) : ℝ)) ^ 2 ≠ 0 := by positivity
    rw [show (1 - (1 / ((q.1 : ℕ) : ℝ)) ^ 4) = (1 - (1 / ((q.1 : ℕ) : ℝ)) ^ 2) *
      (1 + (1 / ((q.1 : ℕ) : ℝ)) ^ 2) by ring]
    field_simp
  · have : π ≠ 0 := pi_ne_zero
    field_simp; ring

theorem Pi_one' : Pi 1 = π ^ 2 / 12 := by
  unfold Pi; simp only [Nat.cast_one, one_mul]; exact hasProd_Pi_one'.tprod_eq

theorem Pi_two' : Pi 2 = 4 / 9 := by
  unfold Pi; exact_mod_cast hasProd_Pi_two'.tprod_eq

/-! ## `(q + i)/(q - i)` is not a root of unity -/

lemma rat_isIntegral_int {r : ℚ} (h : IsIntegral ℤ ((r : ℂ))) : ∃ k : ℤ, (k : ℚ) = r := by
  have hinj : Function.Injective ((Algebra.ofId ℚ ℂ).restrictScalars ℤ) :=
    (algebraMap ℚ ℂ).injective
  have h' : IsIntegral ℤ r := by
    rw [← isIntegral_algHom_iff _ hinj]
    simpa using h
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp h'
  exact ⟨k, by simpa using hk⟩

/-- **`(q + i)/(q - i)` is not a root of unity** for an integer `q ≥ 2`. Its trace
`z + z⁻¹ = 2(q² - 1)/(q² + 1)` lies strictly between `1` and `2`, so it is not an integer, while
the trace of a root of unity is an algebraic integer. -/
theorem not_rootOfUnity' (q : ℤ) (hq : 2 ≤ q) {n : ℕ} (hn : 0 < n) :
    (((q : ℂ) + I) / ((q : ℂ) - I)) ^ n ≠ 1 := by
  intro hz
  set z : ℂ := ((q : ℂ) + I) / ((q : ℂ) - I) with hzdef
  have hden : ((q : ℂ) - I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hnum : ((q : ℂ) + I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hz0 : z ≠ 0 := div_ne_zero hnum hden
  have hint : IsIntegral ℤ z := IsIntegral.of_pow hn (by rw [hz]; exact isIntegral_one)
  have hinv : z⁻¹ = z ^ (n - 1) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hz0, ← pow_succ, Nat.sub_add_cancel hn, hz]
  have hsum : IsIntegral ℤ (z + z⁻¹) := hint.add (by rw [hinv]; exact hint.pow _)
  have hq2 : ((q : ℚ) ^ 2 + 1) ≠ 0 := by positivity
  have htr : z + z⁻¹ = (((2 * ((q : ℚ) ^ 2 - 1) / ((q : ℚ) ^ 2 + 1)) : ℚ) : ℂ) := by
    rw [hzdef, inv_div]
    have hq2' : ((q : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast hq2
    push_cast
    rw [div_add_div _ _ hden hnum, div_eq_div_iff (mul_ne_zero hden hnum) hq2']
    ring_nf; rw [I_sq]; ring
  rw [htr] at hsum
  obtain ⟨k, hk⟩ := rat_isIntegral_int hsum
  have hq' : (4 : ℚ) ≤ (q : ℚ) ^ 2 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hlo : (1 : ℚ) < k := by
    rw [hk, lt_div_iff₀ (by positivity)]; nlinarith
  have hhi : (k : ℚ) < 2 := by
    rw [hk, div_lt_iff₀ (by positivity)]; nlinarith
  have h1 : (1 : ℤ) < k := by exact_mod_cast hlo
  have h2 : k < 2 := by exact_mod_cast hhi
  omega

lemma qI_ratio (q : ℝ) (hq : q ≠ 0) :
    ((q : ℂ) + I) / ((q : ℂ) - I) = Complex.exp (2 * arctan (1 / q) * I) := by
  rw [← phase_eq_exp']
  have hq' : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq
  have hden : ((q : ℂ) - I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hden' : (1 - I * ((1 / q : ℝ) : ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [div_eq_div_iff hden hden']
  push_cast; field_simp

/-- `cos(m arctan(1/q)) ≠ 0` for every integer `q ≥ 2` and every `m`. -/
theorem cos_ne_zero' (q : ℤ) (hq : 2 ≤ q) (m : ℕ) : Real.cos (m * arctan (1 / (q : ℝ))) ≠ 0 := by
  intro h0
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at h0
  set a := arctan (1 / (q : ℝ))
  have hqr : (q : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hc : Real.cos (2 * (m * a)) = -1 := by rw [Real.cos_two_mul, h0]; ring
  have hs : Real.sin (2 * (m * a)) = 0 := by rw [Real.sin_two_mul, h0]; ring
  have hexp : Complex.exp (((2 * (m * a)) : ℝ) * I) = -1 := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, hc, hs]; simp
  apply not_rootOfUnity' q hq (n := 2 * m) (by omega)
  have hz := qI_ratio (q : ℝ) hqr
  rw [Complex.ofReal_intCast] at hz
  rw [hz, ← Complex.exp_nat_mul,
    show ((2 * m : ℕ) : ℂ) * (2 * (a : ℂ) * I) =
      (((2 * (m * a)) : ℝ) : ℂ) * I + (((2 * (m * a)) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_add, hexp]
  norm_num

/-! ## `Π_m > 0` -/

lemma summable_inv_sq : Summable (fun q : OddPrime => (1 / ((q.1 : ℕ) : ℝ)) ^ 2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  have hinj : Function.Injective (fun q : OddPrime => ((q.1 : ℕ))) := by
    intro a b hab
    exact Subtype.ext (Nat.Primes.coe_nat_injective hab)
  have := h.comp_injective hinj
  simpa [Function.comp_def, div_pow] using this

lemma summable_sin_sq (m : ℕ) :
    Summable (fun q : OddPrime => ‖-(Real.sin (m * ang q) ^ 2)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
    (summable_inv_sq.mul_left ((m : ℝ) ^ 2))
  rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine Real.sin_sq_le_sq.trans ?_
  have h0 : 0 ≤ ang q := Real.arctan_nonneg.mpr (by positivity)
  have h1 : ang q ≤ 1 / ((q.1 : ℕ) : ℝ) := Real.arctan_le_self (by positivity)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (by positivity)

lemma cos_ang_ne_zero (m : ℕ) (q : OddPrime) : Real.cos (m * ang q) ≠ 0 := by
  have h := cos_ne_zero' ((q.1 : ℕ) : ℤ) (by exact_mod_cast q.1.prop.two_le) m
  simpa [ang] using h

theorem multipliable_Pi (m : ℕ) :
    Multipliable (fun q : OddPrime => Real.cos (m * ang q) ^ 2) := by
  have := multipliable_one_add_of_summable (summable_sin_sq m)
  convert this using 2 with q
  rw [Real.cos_sq']; ring

/-- **`Π_m > 0` for every `m`.** -/
theorem Pi_pos' (m : ℕ) : 0 < Pi m := by
  have hne : Pi m ≠ 0 := by
    have := tprod_one_add_ne_zero_of_summable (f := fun q : OddPrime => -(Real.sin (m * ang q) ^ 2))
      (fun q => by
        rw [← sub_eq_add_neg, ← Real.cos_sq']
        exact pow_ne_zero 2 (cos_ang_ne_zero m q)) (summable_sin_sq m)
    unfold Pi
    convert this using 1
    congr 1; funext q
    rw [Real.cos_sq']; ring
  exact lt_of_le_of_ne (tprod_nonneg (fun q => sq_nonneg _)) hne.symm

/-- `Π_m` is the value of a convergent product, for every `m`. -/
theorem hasProd_Pi' (m : ℕ) :
    HasProd (fun q : OddPrime => Real.cos (m * ang q) ^ 2) (Pi m) :=
  (multipliable_Pi m).hasProd

/-- `∏_{q odd} (1 + q⁻²)⁻¹ = π²/12`. -/
theorem hasProd_one_add_inv_sq' :
    HasProd (fun q : OddPrime => (1 + (1 / ((q.1 : ℕ) : ℝ)) ^ 2)⁻¹) (π ^ 2 / 12) := by
  convert hasProd_Pi_one' using 1
  funext q
  rw [ang, cos_sq_arctan, one_div, one_div]

/-- `∏_{q odd} ((1 - q⁻²)/(1 + q⁻²))² = 4/9`. -/
theorem hasProd_ratio_sq' :
    HasProd (fun q : OddPrime => ((1 - (1 / ((q.1 : ℕ) : ℝ)) ^ 2) / (1 + (1 / ((q.1 : ℕ) : ℝ)) ^ 2)) ^ 2)
      (4 / 9) := by
  convert hasProd_Pi_two' using 1
  funext q
  rw [ang, cos_two_arctan]

lemma log_cosh_nonneg (x : ℝ) : 0 ≤ Real.log (Real.cosh x) :=
  Real.log_nonneg (Real.one_le_cosh x)

lemma log_cosh_le (x : ℝ) : Real.log (Real.cosh x) ≤ x ^ 2 / 2 := by
  have h := Real.cosh_le_exp_half_sq x
  have h0 : 0 < Real.cosh x := Real.cosh_pos x
  calc Real.log (Real.cosh x) ≤ Real.log (Real.exp (x ^ 2 / 2)) := Real.log_le_log h0 h
    _ = x ^ 2 / 2 := Real.log_exp _

/-- The series `Λ₂(t) = ∑_{q odd} log cosh(t/q)` converges, for every `t`. -/
theorem summable_Lambda2' (t : ℝ) :
    Summable (fun q : OddPrime => Real.log (Real.cosh (t / ((q.1 : ℕ) : ℝ)))) := by
  refine Summable.of_nonneg_of_le (fun q => log_cosh_nonneg _) (fun q => ?_)
    (summable_inv_sq.mul_left (t ^ 2 / 2))
  refine (log_cosh_le _).trans (le_of_eq ?_)
  rw [div_pow, div_pow]; ring

/-- The series `Λ₄(t) = ∑_{q odd} log cosh²(t/(2q))` converges, for every `t`. -/
theorem summable_Lambda4' (t : ℝ) :
    Summable (fun q : OddPrime => Real.log (Real.cosh (t / (2 * ((q.1 : ℕ) : ℝ))) ^ 2)) := by
  have h := (summable_Lambda2' (t / 2)).mul_left 2
  convert h using 2 with q
  rw [Real.log_pow, show t / (2 * ((q.1 : ℕ) : ℝ)) = t / 2 / ((q.1 : ℕ) : ℝ) by ring]
  push_cast; ring

/-! ## The model mean converges to `Π_m` -/

theorem phaseMeanS_eq (S : Finset OddPrime) (m : ℕ) :
    phaseMeanS S m = ((∏ q ∈ S, Real.cos (m * ang q) ^ 2 : ℝ) : ℂ) := by
  unfold phaseMeanS
  rw [phaseMean_eq' (fun q : S => ((q.1.1 : ℕ) : ℝ)) (fun q => one_lt_q q.1)]
  congr 1
  exact Finset.prod_coe_sort S (fun q => Real.cos (m * ang q) ^ 2)

/-- **The model mean of `e^{2imΘ}` (without the factor at `2`) tends to `Π_m`.** -/
theorem tendsto_phaseMean' (m : ℕ) :
    Tendsto (fun S : Finset OddPrime => phaseMeanS S m) atTop (𝓝 (Pi m : ℂ)) := by
  simp only [phaseMeanS_eq]
  exact (Complex.continuous_ofReal.tendsto _).comp (multipliable_Pi m).hasProd

/-! ## The locking and pinning constants -/

/-- **The locking constant** is `(π²/12)(4 + 3i)/5 = Π₁ e^{i arctan(3/4)}`. -/
theorem lockConst_eq' :
    lockConst = ((π ^ 2 / 12 : ℝ) : ℂ) * ((4 + 3 * I) / 5) ∧
      lockConst = (Pi 1 : ℂ) * Complex.exp (arctan (3 / 4) * I) := by
  have h := exp_centre'
  constructor
  · rw [lockConst, Pi_one', ← h.2]
  · rw [lockConst, h.1, h.2]

/-- **The pinning constant.** `(4/5) ∏_{q odd} (1 + q⁻²)⁻¹ = π²/15`, where `4/5` is the factor
`(1 + 2⁻²)⁻¹ = cos²(arctan(1/2))` at `2`. -/
theorem pinConst_eq' :
    Real.cos (arctan (1 / 2)) ^ 2 * Pi 1 = π ^ 2 / 15 ∧ Real.cos (arctan (1 / 2)) ^ 2 = 4 / 5 := by
  have h : Real.cos (arctan (1 / 2)) ^ 2 = 4 / 5 := by rw [cos_sq_arctan]; norm_num
  refine ⟨?_, h⟩
  rw [h, Pi_one']; ring

end LockedPhase
