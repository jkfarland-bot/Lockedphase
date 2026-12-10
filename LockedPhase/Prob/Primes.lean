module

public import LockedPhase.Prob.Ratio

@[expose] public section

/-!
# The odd primes as the scale of the model

`oddP n` is the `n`-th odd prime (`oddP 0 = 3`). It is strictly increasing, the number of odd primes up
to `oddP N` is `N + 1 ≤ C oddP N / log (oddP N)` (Chebyshev), and `∑_{n > N} 1 / oddP n ^ 2 ≤ 2 / oddP N`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

noncomputable section

namespace LockedPhase

/-- The `n`-th odd prime: `oddP 0 = 3`, `oddP 1 = 5`, ... -/
def oddP (n : ℕ) : ℕ := Nat.nth Nat.Prime (n + 1)

lemma oddP_prime (n : ℕ) : (oddP n).Prime := Nat.prime_nth_prime _

lemma three_le_oddP (n : ℕ) : n + 3 ≤ oddP n := Nat.add_two_le_nth_prime (n + 1)

lemma oddP_strictMono : StrictMono oddP :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp (fun _ _ h => by omega)

lemma oddP_ne_two (n : ℕ) : oddP n ≠ 2 := by have := three_le_oddP n; omega

/-- The scale `r n = oddP n` as a real number. -/
def rP (n : ℕ) : ℝ := oddP n

lemma rP_ge (n : ℕ) : (n : ℝ) + 3 ≤ rP n := by
  unfold rP; exact_mod_cast three_le_oddP n

lemma one_lt_rP (n : ℕ) : 1 < rP n := by
  have := rP_ge n; have : (0 : ℝ) ≤ n := by positivity
  linarith

lemma rP_pos (n : ℕ) : 0 < rP n := by linarith [one_lt_rP n]

lemma rP_strictMono : StrictMono rP := fun _ _ h => by
  unfold rP; exact_mod_cast oddP_strictMono h

lemma rP_tendsto : Tendsto rP atTop atTop :=
  tendsto_atTop_mono (fun n => rP_ge n)
    (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)

lemma summable_rP : Summable (fun n => 1 / rP n ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective (add_left_injective 1))
  simp only [Function.comp]
  apply one_div_le_one_div_of_le (by positivity)
  have := rP_ge n
  push_cast
  nlinarith

/-- `∑_{n > N} 1 / oddP n ^ 2 ≤ 2 / oddP N`. -/
lemma Tl_rP_le (N : ℕ) : Tl rP N ≤ 2 / rP N := by
  have hs : Summable (fun n => if N < n then 1 / rP n ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> simp [sq_nonneg]) summable_rP
  refine hs.tsum_le_of_sum_le (fun s => ?_)
  classical
  set s' := s.filter (fun n => N < n)
  have h1 : ∑ n ∈ s, (if N < n then 1 / rP n ^ 2 else 0) = ∑ n ∈ s', 1 / rP n ^ 2 := by
    rw [Finset.sum_filter]
  rw [h1]
  set B := (s'.image oddP).sup id + 1
  have hsub : s'.image oddP ⊆ Finset.Ioo (oddP N) B := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hNn : N < n := (Finset.mem_filter.mp hn).2
    simp only [Finset.mem_Ioo]
    refine ⟨oddP_strictMono hNn, ?_⟩
    have := Finset.le_sup (f := id) (Finset.mem_image_of_mem oddP hn)
    simp only [id] at this
    omega
  calc ∑ n ∈ s', 1 / rP n ^ 2 = ∑ m ∈ s'.image oddP, ((m : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_image (fun a _ b _ h => oddP_strictMono.injective h)]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        simp [rP]
    _ ≤ ∑ m ∈ Finset.Ioo (oddP N) B, ((m : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 / ((oddP N : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
    _ ≤ 2 / rP N := by
        apply div_le_div_of_nonneg_left (by norm_num) (rP_pos N)
        unfold rP; linarith

/-- The Chebyshev count: `N + 1 ≤ (2 log 4 + 2) oddP N / log (oddP N)`. -/
lemma count_rP (N : ℕ) :
    ((N : ℝ) + 1) ≤ (2 * Real.log 4 + 2) * rP N / Real.log (rP N) := by
  have hx : 1 < rP N := one_lt_rP N
  have hlog : 0 < Real.log (rP N) := Real.log_pos hx
  -- `N + 1 = π' (oddP N) ≤ π (oddP N)`
  have hpi : ((N : ℝ) + 1) ≤ (Nat.primeCounting (oddP N) : ℝ) := by
    have h1 : Nat.primeCounting' (oddP N) = N + 1 := Nat.primeCounting'_nth_eq _
    have h2 : Nat.primeCounting' (oddP N) ≤ Nat.primeCounting (oddP N) :=
      Nat.monotone_primeCounting' (Nat.le_succ _)
    exact_mod_cast h1 ▸ h2
  have hcheb := Chebyshev.pi_le_log4_mul_div hx
  have hfl : ⌊rP N⌋₊ = oddP N := by unfold rP; exact Nat.floor_natCast _
  rw [hfl] at hcheb
  have hsq : Real.log (√(rP N)) = Real.log (rP N) / 2 := by
    rw [Real.log_sqrt (rP_pos N).le]
  have hsqrt : √(rP N) ≤ 2 * rP N / Real.log (rP N) := by
    rw [le_div_iff₀ hlog]
    have hs0 : 0 < √(rP N) := Real.sqrt_pos.mpr (rP_pos N)
    have hl : Real.log (rP N) ≤ 2 * √(rP N) := by
      have := Real.log_le_sub_one_of_pos hs0
      rw [Real.log_sqrt (rP_pos N).le] at this
      linarith
    have := mul_le_mul_of_nonneg_left hl hs0.le
    calc √(rP N) * Real.log (rP N) ≤ √(rP N) * (2 * √(rP N)) := this
      _ = 2 * rP N := by
            rw [← mul_assoc, mul_comm (√(rP N)) 2, mul_assoc, Real.mul_self_sqrt (rP_pos N).le]
  rw [hsq] at hcheb
  calc ((N : ℝ) + 1) ≤ Nat.primeCounting (oddP N) := hpi
    _ ≤ Real.log 4 * rP N / (Real.log (rP N) / 2) + √(rP N) := by unfold rP at *; exact hcheb
    _ ≤ Real.log 4 * rP N / (Real.log (rP N) / 2) + 2 * rP N / Real.log (rP N) := by linarith
    _ = (2 * Real.log 4 + 2) * rP N / Real.log (rP N) := by field_simp

end LockedPhase
