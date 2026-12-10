module

public import LockedPhase.Prob.DPin
public import LockedPhase.Constants

@[expose] public section

/-!
# The pinned value is `π² / 15`

`log(4/5) + ∑_q ℓ_q(i) = log(4/5) + log ∏_q (1 + q⁻²)⁻¹ = log(4/5 · π²/12) = log(π²/15)`.
So given a deep lower crossing the model value of `|L(1, χ̄)|²` tends to `π²/15`, which is
`h⁻/p = 1/30` by `h⁻/p = |L|²/(2π²)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

noncomputable section

namespace LockedPhase

/-- The `n`-th odd prime as an element of `OddPrime`. -/
def toOdd (n : ℕ) : OddPrime :=
  ⟨(⟨oddP n, oddP_prime n⟩ : Nat.Primes), Finset.notMem_singleton.mpr (fun h => by
    have : oddP n = 2 := congrArg Subtype.val h
    exact oddP_ne_two n this)⟩

lemma toOdd_bijective : Function.Bijective toOdd := by
  refine ⟨fun a b h => oddP_strictMono.injective (by
    have := congrArg (fun q : OddPrime => (q.1 : ℕ)) h; simpa [toOdd] using this), ?_⟩
  rintro ⟨⟨p, hp⟩, h2⟩
  have hp2 : p ≠ 2 := by
    intro h; exact h2 (Finset.mem_singleton.mpr (Subtype.ext h))
  have hc := Nat.nth_count hp
  by_cases h0 : Nat.count Nat.Prime p = 0
  · rw [h0, Nat.nth_prime_zero_eq_two] at hc; exact absurd hc.symm hp2
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    refine ⟨k, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    show Nat.nth Nat.Prime (k + 1) = p
    rw [← Nat.succ_eq_add_one, ← hk]; exact hc

lemma hasProd_inv_one_add_xP_sq :
    HasProd (fun n => (1 + xP n ^ 2)⁻¹) (π ^ 2 / 12) := by
  have h := (Equiv.ofBijective toOdd toOdd_bijective).hasProd_iff.mpr hasProd_one_add_inv_sq'
  convert h using 1
  funext n
  simp [xP, rP, toOdd]

lemma tsum_ell_one : ∑' n, ell n 1 = log (π ^ 2 / 12) := by
  have hpos : ∀ n, 0 < (1 + xP n ^ 2)⁻¹ := fun n => by positivity
  have hlog : (fun n => log ((1 + xP n ^ 2)⁻¹)) = fun n => ell n 1 := by
    funext n; simp [ell, log_inv]
  have hs : Summable (fun n => log ((1 + xP n ^ 2)⁻¹)) := by rw [hlog]; exact summable_ell_one
  have := Real.rexp_tsum_eq_tprod hpos hs
  rw [hasProd_inv_one_add_xP_sq.tprod_eq, hlog] at this
  rw [← this, Real.log_exp]

/-- The pinned value of `log |L|²` is `log(π²/15)`. -/
theorem logL2i_eq : logL2i = log (π ^ 2 / 15) := by
  rw [logL2i_eq_ell, tsum_ell_one, ← Real.log_mul (by norm_num) (by positivity)]
  congr 1; ring

/-- **Theorem B(4), in the model.** Given a deep lower crossing `S ≤ -V`, the model value of
`log |L(1, χ̄)|²` converges in probability to `log(π²/15)` as `V → ∞`; that is `h⁻/p → 1/30`. -/
theorem deep_crossing_pins_class_number {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun V => (P {ω | V ≤ Y fArg ω ∧ ε < |logL2 ω - log (π ^ 2 / 15)|}).toReal /
      (P {ω | V ≤ Y fArg ω}).toReal) atTop (𝓝 0) := by
  have := deep_pin_logL2 hε
  rwa [logL2i_eq] at this

end LockedPhase
