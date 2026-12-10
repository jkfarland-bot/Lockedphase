module

public import LockedPhase.Prob.Pin

@[expose] public section

/-!
# The argument model: deep crossings and pinning

In the model the odd prime `q = oddP n` turns the argument of `L(1, χ̄)` by `s_q = 0, -a_q, 0, a_q`
at `z_q = i^k`, `k = 0, 1, 2, 3`, with `a_q = arctan(1/q)`. We work with `-s_q`, the coordinate
`fArg n k`, so that the lower tail of `Θ = -arctan(1/2) + ∑ s_q` is the upper tail of `Y fArg`.

* `arg_tail_ratio`: `P(S ≤ -V - δ) / P(S ≤ -V) → 0` for every `δ > 0`.
* `arg_pin`: given `S ≤ -V`, `z_q = i` at any fixed odd prime `q` with conditional probability
  tending to `1`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

noncomputable section

namespace LockedPhase

/-- `-s_q` at `z = i^k`: `0, a_q, 0, -a_q`. -/
def fArg (n : ℕ) (k : Fin 4) : ℝ := (![0, 1, 0, -1] k : ℝ) * arctan (1 / rP n)

lemma arctan_rP_pos (n : ℕ) : 0 < arctan (1 / rP n) := arctan_pos.mpr (by have := rP_pos n; positivity)

lemma arctan_rP_le (n : ℕ) : arctan (1 / rP n) ≤ 1 / rP n :=
  arctan_le_self (by have := rP_pos n; positivity)

lemma half_le_arctan {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ arctan x := by
  have hs := sin_le (arctan_nonneg.mpr h0)
  rw [sin_arctan] at hs
  have hsq : √(1 + x ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hpos : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  calc x / 2 ≤ x / √(1 + x ^ 2) := div_le_div_of_nonneg_left h0 hpos hsq
    _ ≤ arctan x := hs

lemma top_fArg (n : ℕ) : top fArg n = arctan (1 / rP n) := by
  have ha := (arctan_rP_pos n).le
  have hr := rP_pos n
  apply le_antisymm
  · apply Finset.sup'_le
    intro k _
    fin_cases k <;> simp [fArg] <;> linarith
  · exact le_trans (by simp [fArg]) (le_top fArg n 1)

lemma kTop_fArg (n : ℕ) : kTop fArg n = 1 := by
  have h := f_kTop fArg n
  rw [top_fArg] at h
  have ha : 0 < arctan (rP n)⁻¹ := by simpa using arctan_rP_pos n
  generalize kTop fArg n = k at h
  fin_cases k <;> simp [fArg] at h ⊢ <;> linarith

/-- The odd primes have divergent reciprocal sum. -/
lemma not_summable_inv_rP : ¬ Summable (fun n => 1 / rP n) := by
  intro hs
  apply not_summable_one_div_on_primes
  set h : ℕ → ℝ := Set.indicator {p | p.Prime ∧ p ≠ 2} (fun n => 1 / (n : ℝ))
  have hvan : ∀ x ∉ Set.range oddP, h x = 0 := by
    intro x hx
    simp only [h, Set.indicator_apply_eq_zero, Set.mem_ofPred_eq]
    rintro ⟨hp, h2⟩
    exfalso; apply hx
    have hc := Nat.nth_count hp
    by_cases h0 : Nat.count Nat.Prime x = 0
    · rw [h0, Nat.nth_prime_zero_eq_two] at hc; exact absurd hc.symm h2
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      refine ⟨k, ?_⟩
      show Nat.nth Nat.Prime (k + 1) = x
      rw [← Nat.succ_eq_add_one, ← hk]; exact hc
  have hcomp : h ∘ oddP = fun n => 1 / rP n := by
    funext n
    simp only [Function.comp, h, rP]
    rw [Set.indicator_of_mem (show oddP n ∈ {p | p.Prime ∧ p ≠ 2} from
      ⟨oddP_prime n, oddP_ne_two n⟩)]
  have hh : Summable h := (Function.Injective.summable_iff oddP_strictMono.injective hvan).mp
    (hcomp ▸ hs)
  have : Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) =
      h + Set.indicator {2} (fun n : ℕ => (1 : ℝ) / n) := by
    funext n
    simp only [Pi.add_apply, h, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    by_cases hn : n = 2
    · subst hn; simp [Nat.prime_two]
    · simp [hn]
  rw [this]
  exact hh.add (summable_of_ne_finset_zero (s := {2}) (fun b hb => by
    simp only [Finset.mem_singleton] at hb
    simp [Set.indicator_apply, hb]))

lemma tendsto_Acc_fArg : Tendsto (Acc fArg) atTop atTop := by
  have hdiv : Tendsto (fun N => ∑ n ∈ Finset.range N, 1 / rP n) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by have := rP_pos n; positivity)).mp
      not_summable_inv_rP
  have h2 : Tendsto (fun N => (1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1), 1 / rP n) atTop atTop :=
    (hdiv.comp (tendsto_add_atTop_nat 1)).const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono (fun N => ?_) h2
  simp only [Acc, top_fArg, Finset.mul_sum]
  refine Finset.sum_le_sum (fun n _ => ?_)
  have h0 : 0 ≤ 1 / rP n := by have := rP_pos n; positivity
  have h1 : 1 / rP n ≤ 1 := by rw [div_le_one (rP_pos n)]; exact (one_lt_rP n).le
  have := half_le_arctan h0 h1
  linarith

lemma growth_fArg : Growth fArg rP where
  hyp :=
    { mean := fun n => by simp [fArg, Fin.sum_univ_four]
      pos := rP_pos
      mono := rP_strictMono
      bound := fun n k => by
        have ha := (arctan_rP_pos n).le
        have := arctan_rP_le n
        have hc : |(![0, 1, 0, -1] k : ℝ)| ≤ 1 := by fin_cases k <;> simp
        calc |fArg n k| = |(![0, 1, 0, -1] k : ℝ)| * arctan (1 / rP n) := by
              rw [fArg, abs_mul, abs_of_nonneg ha]
          _ ≤ 1 * arctan (1 / rP n) := mul_le_mul_of_nonneg_right hc ha
          _ ≤ 1 / rP n := by linarith
      summ := summable_rP }
  one_lt := one_lt_rP
  tendsto := rP_tendsto
  count := ⟨_, count_rP⟩
  tail := ⟨2, by norm_num, Tl_rP_le⟩
  acc := tendsto_Acc_fArg

/-- **Deep crossings, ratio form.** -/
theorem arg_tail_ratio {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun V => (P {ω | V + δ ≤ Y fArg ω}).toReal / (P {ω | V ≤ Y fArg ω}).toReal) atTop
      (𝓝 0) :=
  growth_fArg.tendsto_ratio hδ

/-- **Pinning of the argument.** At every odd prime `q = oddP n₀`, given `S ≤ -V`, the value
`z_q = i` (`ω n₀ = 1`) has conditional probability tending to `1`. -/
theorem arg_pin (n₀ : ℕ) :
    Tendsto (fun V => (P {ω | V ≤ Y fArg ω ∧ ω n₀ ≠ 1}).toReal / (P {ω | V ≤ Y fArg ω}).toReal)
      atTop (𝓝 0) := by
  have := growth_fArg.pin n₀ (arctan_rP_pos n₀) (fun k hk => by
    rw [kTop_fArg] at hk
    rw [top_fArg, sub_self]
    fin_cases k <;> simp [fArg] at hk ⊢
    all_goals first | exact (rP_pos n₀).le | exact (arctan_rP_pos n₀).le | positivity)
  simpa [kTop_fArg] using this

end LockedPhase
