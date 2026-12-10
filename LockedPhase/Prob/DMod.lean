module

public import LockedPhase.Prob.Const

@[expose] public section

/-!
# Theorem D(ii): extreme moduli pin the argument

Given `log |L|² ≥ T` with `T → ∞`, the model value `z_q = 1` at every fixed odd prime has conditional
probability tending to `1`, and the argument `Θ = -arctan(1/2) - Y fArg` tends to `-arctan(1/2)` in
probability. The second step uses complex conjugation `z = i ↔ z = -i`, which leaves the modulus
unchanged and reverses the sign of each argument step.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

noncomputable section

namespace LockedPhase

lemma abs_fM_le (n : ℕ) (k : Fin 4) : |fM n k| ≤ 7 * xP n := by
  have h1 := abs_ell_le n k
  have h2 := abs_mM_le n
  have h3 : xP n ^ 2 ≤ xP n := by nlinarith [xP_pos n, xP_le n]
  unfold fM; have := abs_sub (ell n k) (mM n); linarith

/-- The modulus coordinate, scaled by `1/7` so that `|fMs n k| ≤ 1 / q`. -/
def fMs (n : ℕ) (k : Fin 4) : ℝ := fM n k / 7

lemma ell_zero_ge (n : ℕ) : 2 * xP n ≤ ell n 0 := by
  have h0 := xP_pos n; have h1 := xP_le n
  have : ell n 0 = -2 * log (1 - xP n) := by simp [ell]
  rw [this]
  have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - xP n)
  linarith

lemma ell_le_zero (n : ℕ) (k : Fin 4) (hk : k ≠ 0) : ell n k ≤ 0 := by
  have h0 := xP_pos n
  have a : 0 ≤ log (1 + xP n ^ 2) := log_nonneg (by nlinarith)
  have b : 0 ≤ log (1 + xP n) := log_nonneg (by linarith)
  fin_cases k
  · exact absurd rfl hk
  all_goals simp [ell]; linarith

lemma top_fMs (n : ℕ) : top fMs n = fMs n 0 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro k _
    by_cases hk : k = 0
    · rw [hk]
    · simp only [fMs, fM]
      have := ell_le_zero n k hk; have := ell_zero_ge n; have := xP_pos n
      apply div_le_div_of_nonneg_right _ (by norm_num); linarith
  · exact le_top fMs n 0

lemma kTop_fMs (n : ℕ) : kTop fMs n = 0 := by
  by_contra hk
  have h := f_kTop fMs n
  rw [top_fMs] at h
  simp only [fMs, fM] at h
  have := ell_le_zero n _ hk; have := ell_zero_ge n; have := xP_pos n
  have : ell n (kTop fMs n) = ell n 0 := by linarith
  linarith

lemma growth_fMs : Growth fMs rP where
  hyp :=
    { mean := fun n => by simp [fMs, ← Finset.sum_div, fM_mean]
      pos := rP_pos
      mono := rP_strictMono
      bound := fun n k => by
        rw [fMs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 7), div_le_iff₀ (by norm_num)]
        have := abs_fM_le n k; simp only [xP] at this; linarith
      summ := summable_rP }
  one_lt := one_lt_rP
  tendsto := rP_tendsto
  count := ⟨_, count_rP⟩
  tail := ⟨2, by norm_num, Tl_rP_le⟩
  acc := by
    have hdiv : Tendsto (fun N => ∑ n ∈ Finset.range N, 1 / rP n) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by have := rP_pos n; positivity)).mp
        not_summable_inv_rP
    have h2 : Tendsto (fun N => (1 / 7 : ℝ) * ∑ n ∈ Finset.range (N + 1), 1 / rP n) atTop atTop :=
      (hdiv.comp (tendsto_add_atTop_nat 1)).const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono (fun N => ?_) h2
    simp only [Acc, top_fMs, Finset.mul_sum]
    refine Finset.sum_le_sum (fun n _ => ?_)
    have := ell_zero_ge n; have := abs_mM_le n
    have h3 : xP n ^ 2 ≤ xP n / 3 := by nlinarith [xP_pos n, xP_le n]
    have hm : mM n ≤ xP n := by have := le_abs_self (mM n); linarith
    simp only [fMs, fM, xP] at *
    linarith

/-- The modulus series does not see complex conjugation. -/
lemma Y_fMs_flipC (n : ℕ) (ω : ℕ → Fin 4) : Y fMs (flipAt flipC n ω) = Y fMs ω := by
  have : ∀ M, S fMs M (flipAt flipC n ω) = S fMs M ω := by
    intro M
    simp only [S, X]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : i = n
    · subst h; simp only [flipAt, ↓reduceIte]
      generalize ω i = k; fin_cases k <;> simp [fMs, fM, ell, flipC, swapC]
    · simp [flipAt, h]
  simp only [Y, this]

lemma fArg_eq_sign (n : ℕ) (k : Fin 4) : fArg n k = fSign flipC (fun n => arctan (1 / rP n)) n k := by
  fin_cases k <;> simp [fArg, fSign, flipC, epsC]

/-- **Theorem D(ii), in the model.** Given `Y fMs ≥ W` (an extreme modulus), the argument step sum
`Y fArg = -(Θ + arctan(1/2))` tends to `0` in probability as `W → ∞`. -/
theorem extreme_modulus_pins_argument {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun W => (P {ω | W ≤ Y fMs ω ∧ ε ≤ |Y fArg ω|}).toReal /
      (P {ω | W ≤ Y fMs ω}).toReal) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall (fun W =>
    lt_of_lt_of_le ha (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)), fun a ha => ?_⟩
  have hT := growth_fArg.tendsto_Tl
  obtain ⟨N₀, hN⟩ : ∃ N₀, Tl rP N₀ / ε ^ 2 < a / 2 :=
    ((hT.div_const (ε ^ 2)).eventually (gt_mem_nhds (by simp; positivity))).exists
  set c : ℕ → ℝ := fun n => if N₀ < n then arctan (1 / rP n) else 0
  have hc : Summable (fun n => c n ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) summable_rP
    simp only [c]; split_ifs
    · have h1 := arctan_rP_le n; have h0 := (arctan_rP_pos n).le
      calc arctan (1 / rP n) ^ 2 ≤ (1 / rP n) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = 1 / rP n ^ 2 := by rw [div_pow, one_pow]
    · simp; have := rP_pos n; positivity
  have hsumc : ∑' n, c n ^ 2 ≤ Tl rP N₀ := by
    refine hc.tsum_le_tsum (fun n => ?_) (growth_fArg.hyp.summable_Tl N₀)
    simp only [c]; split_ifs
    · have h1 := arctan_rP_le n; have h0 := (arctan_rP_pos n).le
      calc arctan (1 / rP n) ^ 2 ≤ (1 / rP n) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = 1 / rP n ^ 2 := by rw [div_pow, one_pow]
    · simp
  have hpins : Tendsto (fun W => ∑ n ∈ Finset.range (N₀ + 1),
      (P {ω | W ≤ Y fMs ω ∧ ω n ≠ kTop fMs n}).toReal / (P {ω | W ≤ Y fMs ω}).toReal) atTop
      (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range (N₀ + 1)) (fun n _ => growth_fMs.pin n
      (d := ell n 0 / 7) (by have := ell_zero_ge n; have := xP_pos n
                             apply div_pos _ (by norm_num); linarith) (fun k hk => by
        rw [kTop_fMs] at hk
        rw [top_fMs]; simp only [fMs, fM]
        have := ell_le_zero n k hk
        rw [div_sub_div_same, div_le_div_iff_of_pos_right (by norm_num)]; linarith))
    simpa using this
  filter_upwards [hpins.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < a / 2))] with W hW
  set B := {ω | W ≤ Y fMs ω}
  have hB : MeasurableSet B := measurable_Y fMs measurableSet_Ici
  have hinv : ∀ n ω, flipAt flipC n ω ∈ B ↔ ω ∈ B := fun n ω => by
    simp only [B, Set.mem_ofPred_eq, Y_fMs_flipC]
  have hPB : 0 < (P B).toReal := growth_fMs.measure_pos W
  have hsub : {ω | W ≤ Y fMs ω ∧ ε ≤ |Y fArg ω|} ⊆
      ((⋃ n ∈ Finset.range (N₀ + 1), {ω | W ≤ Y fMs ω ∧ ω n ≠ kTop fMs n}) ∪
        (B ∩ {ω | ε ≤ |Y (fSign flipC c) ω|}) : Set (ℕ → Fin 4)) := by
    rintro ω ⟨h1, h2⟩
    by_cases hpin : ∀ n ≤ N₀, ω n = kTop fMs n
    · right
      refine ⟨h1, ?_⟩
      have : Y fArg ω = Y (fSign flipC c) ω := by
        have hS : ∀ M, S fArg M ω = S (fSign flipC c) M ω := by
          intro M; simp only [S, X]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [fArg_eq_sign]
          by_cases hn : N₀ < n
          · simp [fSign, c, hn]
          · have : ω n = 0 := by rw [hpin n (by omega), kTop_fMs]
            simp [fSign, c, hn, this, flipC, epsC]
        simp only [Y, hS]
      simp only [Set.mem_ofPred_eq]; rw [← this]; exact h2
    · left
      push Not at hpin
      obtain ⟨n, hn, hne⟩ := hpin
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨n, by omega, h1, hne⟩
  have hU := (measure_mono (μ := P) hsub).trans (measure_union_le _ _)
  have hbi : P (⋃ n ∈ Finset.range (N₀ + 1), {ω | W ≤ Y fMs ω ∧ ω n ≠ kTop fMs n}) ≤
      ∑ n ∈ Finset.range (N₀ + 1), P {ω | W ≤ Y fMs ω ∧ ω n ≠ kTop fMs n} :=
    measure_biUnion_finset_le _ _
  have hreal : (P {ω | W ≤ Y fMs ω ∧ ε ≤ |Y fArg ω|}).toReal ≤
      ∑ n ∈ Finset.range (N₀ + 1), (P {ω | W ≤ Y fMs ω ∧ ω n ≠ kTop fMs n}).toReal +
        (P (B ∩ {ω | ε ≤ |Y (fSign flipC c) ω|})).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.sum_ne_top.mpr (fun n _ => measure_ne_top _ _), measure_ne_top _ _⟩)
      (hU.trans (add_le_add_left hbi _))
    rw [ENNReal.toReal_add (ENNReal.sum_ne_top.mpr (fun n _ => measure_ne_top _ _))
      (measure_ne_top _ _), ENNReal.toReal_sum (fun n _ => measure_ne_top _ _)] at this
    exact this
  have hcheb := measure_inter_abs_Y_sign_ge flipC c hc hB hinv hε
  have hcheb' : (P (B ∩ {ω | ε ≤ |Y (fSign flipC c) ω|})).toReal / (P B).toReal ≤
      Tl rP N₀ / ε ^ 2 := by
    rw [div_le_div_iff₀ hPB (by positivity)]
    calc (P (B ∩ {ω | ε ≤ |Y (fSign flipC c) ω|})).toReal * ε ^ 2
        ≤ (P B).toReal * ∑' n, c n ^ 2 := by linarith
      _ ≤ (P B).toReal * Tl rP N₀ := mul_le_mul_of_nonneg_left hsumc hPB.le
      _ = Tl rP N₀ * (P B).toReal := by ring
  calc (P {ω | W ≤ Y fMs ω ∧ ε ≤ |Y fArg ω|}).toReal / (P B).toReal
      ≤ (∑ n ∈ Finset.range (N₀ + 1), (P {ω | W ≤ Y fMs ω ∧ ω n ≠ kTop fMs n}).toReal +
          (P (B ∩ {ω | ε ≤ |Y (fSign flipC c) ω|})).toReal) / (P B).toReal :=
        div_le_div_of_nonneg_right hreal hPB.le
    _ = ∑ n ∈ Finset.range (N₀ + 1),
          (P {ω | W ≤ Y fMs ω ∧ ω n ≠ kTop fMs n}).toReal / (P B).toReal +
          (P (B ∩ {ω | ε ≤ |Y (fSign flipC c) ω|})).toReal / (P B).toReal := by
        rw [add_div, Finset.sum_div]
    _ < a / 2 + a / 2 := add_lt_add_of_lt_of_le hW (hcheb'.trans hN.le)
    _ = a := by ring

end LockedPhase
