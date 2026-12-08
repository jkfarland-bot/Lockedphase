module

public import LockedPhase.Constants

@[expose] public section

/-!
# The thirteen-step count

In the model `Θ = -arctan(1/2) + ∑_q s_q`, `s_q ∈ {0, ±arctan(1/q)}`, a prime moves the phase only
when `z_q = ±i`, and then by `arctan(1/q)`. Since `π/2 - arctan(1/2) = arctan 2`:

* `twelve_steps_short`: if at most `12` odd primes move the phase, `Θ > -π/2`;
* `thirteen_steps_cross`: with the `13` smallest odd primes moving it down, `Θ < -π/2`.

So the lower crossing needs at least `13` nonzero steps, and `13` suffice. The partial sums are
computed exactly with `arctan x + arctan y = arctan((x + y)/(1 - xy))`.
-/

open Real

noncomputable section

namespace LockedPhase

lemma arctan_two_eq : arctan 2 = π / 2 - arctan (1 / 2) := by
  have h := Real.arctan_inv_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h
  exact h

lemma partial_sums :
    arctan (1 / 3) + arctan (1 / 5) + arctan (1 / 7) + arctan (1 / 11) + arctan (1 / 13) +
      arctan (1 / 17) + arctan (1 / 19) + arctan (1 / 23) + arctan (1 / 29) + arctan (1 / 31) +
      arctan (1 / 37) + arctan (1 / 41) = arctan (643251602 / 326272379 : ℝ) ∧
    arctan (1 / 3) + arctan (1 / 5) + arctan (1 / 7) + arctan (1 / 11) + arctan (1 / 13) +
      arctan (1 / 17) + arctan (1 / 19) + arctan (1 / 23) + arctan (1 / 29) + arctan (1 / 31) +
      arctan (1 / 37) + arctan (1 / 41) + arctan (1 / 43) = arctan (151276169 / 72359247 : ℝ) := by
  have h1 : arctan (1 / 3 : ℝ) + arctan (1 / 5) = arctan (4 / 7 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h2 : arctan (4 / 7 : ℝ) + arctan (1 / 7) = arctan (7 / 9 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h3 : arctan (7 / 9 : ℝ) + arctan (1 / 11) = arctan (43 / 46 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h4 : arctan (43 / 46 : ℝ) + arctan (1 / 13) = arctan (121 / 111 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h5 : arctan (121 / 111 : ℝ) + arctan (1 / 17) = arctan (1084 / 883 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h6 : arctan (1084 / 883 : ℝ) + arctan (1 / 19) = arctan (21479 / 15693 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h7 : arctan (21479 / 15693 : ℝ) + arctan (1 / 23) = arctan (50971 / 33946 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h8 : arctan (50971 / 33946 : ℝ) + arctan (1 / 29) = arctan (1512105 / 933463 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h9 : arctan (1512105 / 933463 : ℝ) + arctan (1 / 31) = arctan (23904359 / 13712624 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h10 : arctan (23904359 / 13712624 : ℝ) + arctan (1 / 37) = arctan (898173907 / 483462729 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h11 : arctan (898173907 / 483462729 : ℝ) + arctan (1 / 41) = arctan (643251602 / 326272379 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h12 : arctan (643251602 / 326272379 : ℝ) + arctan (1 / 43) = arctan (151276169 / 72359247 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h0 : arctan (1 / 3 : ℝ) = arctan (1 / 3 : ℝ) := by norm_num
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  exact ⟨rfl, rfl⟩

lemma sum_firstTwelve :
    ∑ q ∈ firstTwelve, arctan (1 / (q : ℝ)) = arctan (643251602 / 326272379 : ℝ) := by
  rw [← partial_sums.1]
  simp [firstTwelve, Finset.sum_insert]
  ring

lemma sum_firstThirteen :
    ∑ q ∈ firstThirteen, arctan (1 / (q : ℝ)) = arctan (151276169 / 72359247 : ℝ) := by
  rw [← partial_sums.2]
  simp [firstThirteen, firstTwelve, Finset.sum_insert]
  ring

lemma ge_43 {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hT : q ∉ firstTwelve) : 43 ≤ q := by
  by_contra h
  have h : q < 43 := not_le.mp h
  interval_cases q <;> simp_all [firstTwelve] <;> norm_num at hq

lemma le_41 {t : ℕ} (ht : t ∈ firstTwelve) : 0 < t ∧ t ≤ 41 := by
  simp [firstTwelve] at ht; omega

/-- At most twelve odd primes give at most the sum over the twelve smallest odd primes. -/
lemma sum_le_firstTwelve (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) (hc : S.card ≤ 12) :
    ∑ q ∈ S, arctan (1 / (q : ℝ)) ≤ ∑ q ∈ firstTwelve, arctan (1 / (q : ℝ)) := by
  set f : ℕ → ℝ := fun q => arctan (1 / (q : ℝ))
  have hT : firstTwelve.card = 12 := by decide
  have hcard : (S \ firstTwelve).card ≤ (firstTwelve \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S firstTwelve
    have h2 := Finset.card_sdiff_add_card_inter firstTwelve S
    rw [Finset.inter_comm] at h2
    omega
  have hA : ∑ q ∈ S \ firstTwelve, f q ≤ (S \ firstTwelve).card * f 43 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun q hq => ?_)
    rw [Finset.mem_sdiff] at hq
    have h43 := ge_43 (hS q hq.1).1 (hS q hq.1).2 hq.2
    apply Real.arctan_le_arctan_iff.mpr
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast h43
  have hB : ((firstTwelve \ S).card : ℝ) * f 43 ≤ ∑ q ∈ firstTwelve \ S, f q := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun q hq => ?_)
    rw [Finset.mem_sdiff] at hq
    obtain ⟨h0, h41⟩ := le_41 hq.1
    apply Real.arctan_le_arctan_iff.mpr
    apply one_div_le_one_div_of_le (by exact_mod_cast h0)
    have : (q : ℝ) ≤ 41 := by exact_mod_cast h41
    push_cast; linarith
  have hf43 : 0 ≤ f 43 := Real.arctan_nonneg.mpr (by norm_num)
  have hmid : ((S \ firstTwelve).card : ℝ) * f 43 ≤ ((firstTwelve \ S).card : ℝ) * f 43 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hf43
  rw [← Finset.sum_inter_add_sum_sdiff S firstTwelve f,
    ← Finset.sum_inter_add_sum_sdiff firstTwelve S f, Finset.inter_comm]
  linarith

/-- **Twelve steps are not enough.** If at most `12` odd primes move the phase, then
`-arctan(1/2) - ∑_{q ∈ S} arctan(1/q) > -π/2`. -/
theorem twelve_steps_short' (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) (hc : S.card ≤ 12) :
    -(π / 2) < -arctan (1 / 2) - ∑ q ∈ S, arctan (1 / (q : ℝ)) := by
  have h := sum_le_firstTwelve S hS hc
  rw [sum_firstTwelve] at h
  have h2 : arctan (643251602 / 326272379 : ℝ) < arctan 2 := Real.arctan_lt_arctan_iff.mpr (by norm_num)
  have h3 := arctan_two_eq
  linarith

/-- **Thirteen steps cross.** The thirteen smallest odd primes, all moving the phase down, give
`-arctan(1/2) - ∑_{q ≤ 43} arctan(1/q) < -π/2`. -/
theorem thirteen_steps_cross' :
    (firstThirteen.card = 13 ∧ ∀ q ∈ firstThirteen, q.Prime ∧ q ≠ 2) ∧
      -arctan (1 / 2) - ∑ q ∈ firstThirteen, arctan (1 / (q : ℝ)) < -(π / 2) := by
  refine ⟨⟨by decide, fun q hq => ?_⟩, ?_⟩
  · simp only [firstThirteen, firstTwelve, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> norm_num
  · rw [sum_firstThirteen]
    have h2 : arctan 2 < arctan (151276169 / 72359247 : ℝ) := Real.arctan_lt_arctan_iff.mpr (by norm_num)
    have h3 := arctan_two_eq
    linarith

end LockedPhase
