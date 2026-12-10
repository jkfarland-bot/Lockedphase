module

public import LockedPhase.Prob.SignSum

@[expose] public section

/-!
# Theorem B(4): deep argument crossings pin the class number

In the model, `log |L|² = log(4/5) + ∑_n mM n + Y fM` (the factor at `2` is `|1 + i/2|^{-2} = 4/5`).
Given `S ≤ -V` (that is `V ≤ Y fArg`), `log |L|²` tends in probability to its value when every
`z_q = i`, namely `log(4/5) + ∑_n ℓ n 1`. That value is `log(π²/15)`, so `h⁻/p → 1/30`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

noncomputable section

namespace LockedPhase

/-- The centred value at `z = i`. -/
def lamS (n : ℕ) : ℝ := fM n 1

lemma abs_ell_one_le (n : ℕ) : |ell n 1| ≤ xP n ^ 2 := by
  have : ell n 1 = -log (1 + xP n ^ 2) := by simp [ell]
  rw [this, abs_neg]; exact abs_log_one_add_le (sq_nonneg _)

lemma summable_mM : Summable mM :=
  Summable.of_norm_bounded (summable_xP_sq.mul_left 3) (fun n => abs_mM_le n)

lemma summable_ell_one : Summable (fun n => ell n 1) :=
  Summable.of_norm_bounded summable_xP_sq (fun n => abs_ell_one_le n)

lemma summable_lamS : Summable lamS := by
  have : lamS = fun n => ell n 1 - mM n := rfl
  rw [this]; exact summable_ell_one.sub summable_mM

lemma summable_fM_sq : Summable (fun n => ∑ k, fM n k ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg (fun k _ => sq_nonneg _))
    (fun n => ?_) (summable_xP_sq.mul_left (4 * 49))
  have : ∀ k, fM n k ^ 2 ≤ 49 * xP n ^ 2 := fun k => by
    have h1 := abs_ell_le n k
    have h2 := abs_mM_le n
    have h3 : xP n ^ 2 ≤ xP n := by nlinarith [xP_pos n, xP_le n]
    have : |fM n k| ≤ 7 * xP n := by
      unfold fM; have := abs_sub (ell n k) (mM n); linarith
    rw [← sq_abs]
    calc |fM n k| ^ 2 ≤ (7 * xP n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = 49 * xP n ^ 2 := by ring
  calc ∑ k, fM n k ^ 2 ≤ ∑ _k : Fin 4, 49 * xP n ^ 2 := Finset.sum_le_sum (fun k _ => this k)
    _ = 4 * 49 * xP n ^ 2 := by simp; ring

/-- The model value of `log |L(1, χ̄)|²`. -/
def logL2 (ω : ℕ → Fin 4) : ℝ := log (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) + ∑' n, mM n + Y fM ω

/-- Its value when every `z_q = i`. -/
def logL2i : ℝ := log (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) + ∑' n, -log (1 + xP n ^ 2)

lemma logL2i_eq_ell : logL2i = log (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) + ∑' n, ell n 1 := by
  unfold logL2i; congr 2

lemma logL2_sub (ω : ℕ → Fin 4) : logL2 ω - logL2i = Y fM ω - ∑' n, lamS n := by
  have : ∑' n, ell n 1 = ∑' n, mM n + ∑' n, lamS n := by
    rw [← summable_mM.tsum_add summable_lamS]
    congr 1; funext n; simp [lamS, fM]
  rw [logL2i_eq_ell]; simp only [logL2, this]; ring

lemma xP_sq_eq (n : ℕ) : xP n ^ 2 = 1 / rP n ^ 2 := by simp [xP]

/-- On the event that `z = i` at the first `N₀ + 1` odd primes, `log |L|² - log |L_i|²` is the
signed series `∑_{n > N₀} wM n ε(ω n)` up to `3 T N₀`. -/
lemma ae_pin_bound (N₀ : ℕ) :
    ∀ᵐ ω ∂P, (∀ n ≤ N₀, ω n = 1) →
      |Y fM ω - ∑' n, lamS n - Y (fSign flipR (fun n => if N₀ < n then wM n else 0)) ω| ≤
        3 * Tl rP N₀ := by
  set c : ℕ → ℝ := fun n => if N₀ < n then wM n else 0
  have hc : Summable (fun n => c n ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
      (summable_xP_sq.mul_left 16)
    simp only [c]; split_ifs
    · rw [← sq_abs]
      calc |wM n| ^ 2 ≤ (4 * xP n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_wM_le n) 2
        _ = 16 * xP n ^ 2 := by ring
    · simp; positivity
  filter_upwards [tendsto_Y fM fM_mean summable_fM_sq,
    tendsto_Y (fSign flipR c) (fSign_mean flipR c) (summable_fSign_sq flipR hc)] with ω h1 h2 hpin
  have hlam : Tendsto (fun M => ∑ n ∈ Finset.range (M + 1), lamS n) atTop (𝓝 (∑' n, lamS n)) :=
    summable_lamS.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim := (h1.sub hlam).sub h2
  have hU : ∀ M, |S fM M ω - ∑ n ∈ Finset.range (M + 1), lamS n - S (fSign flipR c) M ω| ≤
      3 * Tl rP N₀ := by
    intro M
    have hterm : ∀ n, fM n (ω n) - lamS n - fSign flipR c n (ω n) =
        if N₀ < n then uM n * rho (ω n) else 0 := by
      intro n
      by_cases hn : N₀ < n
      · simp only [c, fSign, flipR, hn, ↓reduceIte, lamS, fM]
        have := ell_sub n (ω n); linarith
      · have : ω n = 1 := hpin n (by omega)
        simp [c, fSign, hn, lamS, this]
    have e : S fM M ω - ∑ n ∈ Finset.range (M + 1), lamS n - S (fSign flipR c) M ω =
        ∑ n ∈ Finset.range (M + 1), (if N₀ < n then uM n * rho (ω n) else 0) := by
      simp only [S, X]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun n _ => hterm n)
    rw [e]
    have hs := growth_fArg.hyp.summable_Tl N₀
    calc |∑ n ∈ Finset.range (M + 1), (if N₀ < n then uM n * rho (ω n) else 0)|
        ≤ ∑ n ∈ Finset.range (M + 1), |if N₀ < n then uM n * rho (ω n) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range (M + 1), 3 * (if N₀ < n then 1 / rP n ^ 2 else 0) := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          split_ifs
          · have hr : |rho (ω n)| ≤ 1 := by generalize ω n = k; fin_cases k <;> simp [rho]
            rw [abs_mul, ← xP_sq_eq]
            have := abs_uM_le n
            have : |uM n| * |rho (ω n)| ≤ |uM n| * 1 :=
              mul_le_mul_of_nonneg_left hr (abs_nonneg _)
            linarith
          · simp
      _ = 3 * ∑ n ∈ Finset.range (M + 1), (if N₀ < n then 1 / rP n ^ 2 else 0) := by
          rw [Finset.mul_sum]
      _ ≤ 3 * Tl rP N₀ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact hs.sum_le_tsum _ (fun n _ => by split_ifs <;> positivity)
  exact le_of_tendsto (continuous_abs.tendsto _ |>.comp hlim) (Eventually.of_forall hU)


lemma summable_wcut (N₀ : ℕ) :
    Summable (fun n => (if N₀ < n then wM n else 0) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    (summable_xP_sq.mul_left 16)
  split_ifs
  · rw [← sq_abs]
    calc |wM n| ^ 2 ≤ (4 * xP n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_wM_le n) 2
      _ = 16 * xP n ^ 2 := by ring
  · simp; positivity

lemma tsum_wcut_le (N₀ : ℕ) :
    ∑' n, (if N₀ < n then wM n else 0) ^ 2 ≤ 16 * Tl rP N₀ := by
  rw [Tl, ← tsum_mul_left]
  refine (summable_wcut N₀).tsum_le_tsum (fun n => ?_)
    ((growth_fArg.hyp.summable_Tl N₀).mul_left 16)
  split_ifs
  · rw [← sq_abs, ← xP_sq_eq]
    calc |wM n| ^ 2 ≤ (4 * xP n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_wM_le n) 2
      _ = 16 * xP n ^ 2 := by ring
  · simp

/-- **Theorem B(4), modulus part, in the model.** Given `S ≤ -V`, `log |L|²` converges in
probability to `log(4/5) + ∑_q ℓ_q(i)` as `V → ∞`. -/
theorem deep_pin_logL2 {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun V => (P {ω | V ≤ Y fArg ω ∧ ε < |logL2 ω - logL2i|}).toReal /
      (P {ω | V ≤ Y fArg ω}).toReal) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall (fun V =>
    lt_of_lt_of_le ha (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)), fun a ha => ?_⟩
  -- choose `N₀`
  have hT := growth_fArg.tendsto_Tl
  have hε3 : (0 : ℝ) < 2 * ε / 3 := by positivity
  obtain ⟨N₀, hN1, hN2⟩ : ∃ N₀, 3 * Tl rP N₀ ≤ ε / 3 ∧
      16 * Tl rP N₀ / (2 * ε / 3) ^ 2 < a / 2 := by
    have e1 : ∀ᶠ N in atTop, 3 * Tl rP N ≤ ε / 3 := by
      have := (hT.const_mul 3).eventually (ge_mem_nhds (by simp; positivity : (3 : ℝ) * 0 < ε / 3))
      exact this
    have e2 : ∀ᶠ N in atTop, 16 * Tl rP N / (2 * ε / 3) ^ 2 < a / 2 := by
      have h := (hT.const_mul 16).div_const ((2 * ε / 3) ^ 2)
      exact h.eventually (gt_mem_nhds (by simp; positivity))
    exact (e1.and e2).exists
  set c : ℕ → ℝ := fun n => if N₀ < n then wM n else 0
  have hc := summable_wcut N₀
  have hsumc := tsum_wcut_le N₀
  -- the pinning ratios
  have hpins : Tendsto (fun V => ∑ n ∈ Finset.range (N₀ + 1),
      (P {ω | V ≤ Y fArg ω ∧ ω n ≠ 1}).toReal / (P {ω | V ≤ Y fArg ω}).toReal) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range (N₀ + 1)) (fun n _ => arg_pin n)
    simpa using this
  filter_upwards [hpins.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < a / 2))] with V hV
  set B := {ω | V ≤ Y fArg ω}
  have hB : MeasurableSet B := measurable_Y fArg measurableSet_Ici
  have hinv : ∀ n ω, flipAt flipR n ω ∈ B ↔ ω ∈ B := fun n ω => by
    simp only [B, Set.mem_ofPred_eq, Y_fArg_flipAt]
  have hPB : 0 < (P B).toReal := growth_fArg.measure_pos V
  -- the inclusion
  have hsub : {ω | V ≤ Y fArg ω ∧ ε < |logL2 ω - logL2i|} ≤ᵐ[P]
      ((⋃ n ∈ Finset.range (N₀ + 1), {ω | V ≤ Y fArg ω ∧ ω n ≠ 1}) ∪
        (B ∩ {ω | 2 * ε / 3 ≤ |Y (fSign flipR c) ω|}) : Set (ℕ → Fin 4)) := by
    filter_upwards [ae_pin_bound N₀] with ω hω hmem
    obtain ⟨h1, h2⟩ := hmem
    by_cases hpin : ∀ n ≤ N₀, ω n = 1
    · right
      refine ⟨h1, ?_⟩
      have h3 := hω hpin
      rw [logL2_sub] at h2
      simp only [Set.mem_ofPred_eq]
      have := abs_sub_abs_le_abs_sub (Y fM ω - ∑' n, lamS n) (Y (fSign flipR c) ω)
      have h4 : |Y fM ω - ∑' n, lamS n - Y (fSign flipR c) ω| ≤ ε / 3 := h3.trans hN1
      have := abs_sub_abs_le_abs_sub (Y fM ω - ∑' n, lamS n)
        (Y fM ω - ∑' n, lamS n - Y (fSign flipR c) ω)
      simp only [sub_sub_cancel] at this
      linarith
    · left
      push Not at hpin
      obtain ⟨n, hn, hne⟩ := hpin
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨n, by omega, h1, hne⟩
  have hmeas := measure_mono_ae (μ := P) hsub
  have hU := (measure_union_le (μ := P) _ _).trans' hmeas
  have hbi : P (⋃ n ∈ Finset.range (N₀ + 1), {ω | V ≤ Y fArg ω ∧ ω n ≠ 1}) ≤
      ∑ n ∈ Finset.range (N₀ + 1), P {ω | V ≤ Y fArg ω ∧ ω n ≠ 1} :=
    measure_biUnion_finset_le _ _
  have hreal : (P {ω | V ≤ Y fArg ω ∧ ε < |logL2 ω - logL2i|}).toReal ≤
      ∑ n ∈ Finset.range (N₀ + 1), (P {ω | V ≤ Y fArg ω ∧ ω n ≠ 1}).toReal +
        (P (B ∩ {ω | 2 * ε / 3 ≤ |Y (fSign flipR c) ω|})).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.sum_ne_top.mpr (fun n _ => measure_ne_top _ _), measure_ne_top _ _⟩)
      (hU.trans (add_le_add_left hbi _))
    rw [ENNReal.toReal_add (ENNReal.sum_ne_top.mpr (fun n _ => measure_ne_top _ _))
      (measure_ne_top _ _), ENNReal.toReal_sum (fun n _ => measure_ne_top _ _)] at this
    exact this
  have hcheb := measure_inter_abs_Y_sign_ge flipR c hc hB hinv hε3
  have hcheb' : (P (B ∩ {ω | 2 * ε / 3 ≤ |Y (fSign flipR c) ω|})).toReal / (P B).toReal ≤
      16 * Tl rP N₀ / (2 * ε / 3) ^ 2 := by
    rw [div_le_div_iff₀ hPB (by positivity)]
    calc (P (B ∩ {ω | 2 * ε / 3 ≤ |Y (fSign flipR c) ω|})).toReal * (2 * ε / 3) ^ 2
        ≤ (P B).toReal * ∑' n, c n ^ 2 := by linarith
      _ ≤ (P B).toReal * (16 * Tl rP N₀) := mul_le_mul_of_nonneg_left hsumc hPB.le
      _ = 16 * Tl rP N₀ * (P B).toReal := by ring
  calc (P {ω | V ≤ Y fArg ω ∧ ε < |logL2 ω - logL2i|}).toReal / (P B).toReal
      ≤ (∑ n ∈ Finset.range (N₀ + 1), (P {ω | V ≤ Y fArg ω ∧ ω n ≠ 1}).toReal +
          (P (B ∩ {ω | 2 * ε / 3 ≤ |Y (fSign flipR c) ω|})).toReal) / (P B).toReal :=
        div_le_div_of_nonneg_right hreal hPB.le
    _ = ∑ n ∈ Finset.range (N₀ + 1), (P {ω | V ≤ Y fArg ω ∧ ω n ≠ 1}).toReal / (P B).toReal +
          (P (B ∩ {ω | 2 * ε / 3 ≤ |Y (fSign flipR c) ω|})).toReal / (P B).toReal := by
        rw [add_div, Finset.sum_div]
    _ < a / 2 + a / 2 := add_lt_add_of_lt_of_le hV (hcheb'.trans hN2.le)
    _ = a := by ring

end LockedPhase
