module

public import LockedPhase.Prob.Force

@[expose] public section

/-!
# Corollary T′: the tail ratio tends to zero

Under `Hyp f r`, if moreover `N + 1 ≤ C r N / log (r N)` (a Chebyshev-type count),
`T N ≤ D / r N` and `A N → ∞`, then for every `δ > 0`,
`P(Y ≥ V + δ) / P(Y ≥ V) → 0` as `V → ∞`, and `P(Y ≥ V) > 0` for every `V`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace LockedPhase

/-- The growth hypotheses for the tail ratio. -/
structure Growth (f : ℕ → Fin 4 → ℝ) (r : ℕ → ℝ) : Prop where
  hyp : Hyp f r
  one_lt : ∀ n, 1 < r n
  tendsto : Tendsto r atTop atTop
  count : ∃ C, ∀ N : ℕ, ((N : ℝ) + 1) ≤ C * r N / Real.log (r N)
  tail : ∃ D, 0 < D ∧ ∀ N, Tl r N ≤ D / r N
  acc : Tendsto (Acc f) atTop atTop

lemma exponent_tendsto {C c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => t * (C / Real.log t - c) + 2) atTop atBot := by
  have h1 : Tendsto (fun t => C / Real.log t - c) atTop (𝓝 (0 - c)) := by
    have : Tendsto (fun t => C / Real.log t) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C
      simpa [div_eq_mul_inv] using this
    exact this.sub_const _
  have h2 := Filter.Tendsto.atTop_mul_neg (by linarith : (0 : ℝ) - c < 0) tendsto_id h1
  exact tendsto_atBot_add_const_right _ 2 h2

lemma exponent_tendsto' {C c : ℝ} (K : ℝ) (hc : 0 < c) :
    Tendsto (fun t => t * (C / Real.log t - c) + K) atTop atBot := by
  have h := exponent_tendsto (C := C) hc
  have : (fun t => t * (C / Real.log t - c) + K) = fun t => (t * (C / Real.log t - c) + 2) + (K - 2) := by
    funext t; ring
  rw [this]; exact tendsto_atBot_add_const_right _ _ h

lemma Tl_nonneg (r : ℕ → ℝ) (N : ℕ) : 0 ≤ Tl r N :=
  tsum_nonneg (fun n => by split_ifs <;> positivity)

lemma Growth.tendsto_Tl {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (g : Growth f r) :
    Tendsto (fun N => Tl r N) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := g.tail
  have h0 : Tendsto (fun t : ℝ => C / t) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.const_mul C
    simpa [div_eq_mul_inv] using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h0.comp g.tendsto)
    (fun N => Tl_nonneg r N) (fun N => hC N)

/-- Positivity of the tail. -/
theorem Growth.measure_pos {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (g : Growth f r) (V : ℝ) :
    0 < (P {ω | V ≤ Y f ω}).toReal := by
  have hT := g.tendsto_Tl
  obtain ⟨N, hN1, hN2⟩ : ∃ N, V + 1 ≤ Acc f N ∧ Tl r N ≤ 1 / 2 :=
    ((g.acc.eventually_ge_atTop (V + 1)).and (hT.eventually (ge_mem_nhds (by norm_num)))).exists
  have hlow := g.hyp.lower N (η := 1) (V := V) one_pos (by linarith)
  have hE : 0 < (P (Ev f N)).toReal := by
    rw [measure_Ev]; simp
  have : 0 < (P (Ev f N)).toReal * (1 - Tl r N / 1 ^ 2) := by
    apply mul_pos hE; simp; linarith
  linarith


lemma Hyp.top_le {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (h : Hyp f r) (n : ℕ) : top f n ≤ 1 / r n := by
  obtain ⟨k, hk⟩ := exists_top f n
  rw [← hk]; exact (le_abs_self _).trans (h.bound n k)

lemma Acc_succ (f : ℕ → Fin 4 → ℝ) (N : ℕ) : Acc f (N + 1) = Acc f N + top f (N + 1) := by
  simp [Acc, Finset.sum_range_succ]

/-- The pointwise bound on the ratio, at an index `N + 1` that is least with
`V + δ / 2 ≤ A (N + 1)` and with `T (N + 1)` small; `θ = min 1 (δ / (4 D))`. -/
lemma Growth.ratio_le {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (g : Growth f r) {δ V : ℝ} (hδ : 0 < δ)
    {D C' : ℝ} (hD : 0 < D) (hC : ∀ N, Tl r N ≤ D / r N)
    (hC' : ∀ N : ℕ, ((N : ℝ) + 1) ≤ C' * r N / Real.log (r N)) (N : ℕ)
    (hN : V + δ / 2 ≤ Acc f (N + 1)) (hmin : Acc f N < V + δ / 2)
    (hT : Tl r (N + 1) ≤ δ ^ 2 / 8) :
    (P {ω | V + δ ≤ Y f ω}).toReal / (P {ω | V ≤ Y f ω}).toReal ≤
      Real.exp (r (N + 1) * (C' * Real.log 4 / Real.log (r (N + 1)) -
        min 1 (δ / (4 * D)) * δ / 4) + 2) := by
  set R := r (N + 1)
  set θ := min 1 (δ / (4 * D))
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθD : θ * D ≤ δ / 4 := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (δ / (4 * D))) hD.le
    have e : δ / (4 * D) * D = δ / 4 := by field_simp
    rw [e] at this; exact this
  have hR : 1 < R := g.one_lt _
  have hRpos : 0 < R := by linarith
  set t := θ * R
  have ht0 : 0 ≤ t := by positivity
  have htR : t ≤ R := by
    calc t = θ * R := rfl
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right hθ1 hRpos.le
      _ = R := one_mul R
  -- the upper bound
  have hup : (P {ω | V + δ ≤ Y f ω}).toReal ≤
      Real.exp (-(t * (V + δ)) + t * Acc f (N + 1) + t ^ 2 * Tl r (N + 1)) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (g.hyp.measure_ge_le (N + 1) ht0 htR (V + δ))
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have hA : Acc f (N + 1) ≤ V + δ / 2 + 1 / R := by
    rw [Acc_succ]; linarith [g.hyp.top_le (N + 1)]
  have hTt : t ^ 2 * Tl r (N + 1) ≤ θ * R * (θ * D) := by
    have := mul_le_mul_of_nonneg_left (hC (N + 1)) (sq_nonneg t)
    calc t ^ 2 * Tl r (N + 1) ≤ t ^ 2 * (D / R) := this
      _ = θ * R * (θ * D) := by simp only [t]; field_simp
  have hup' : (P {ω | V + δ ≤ Y f ω}).toReal ≤ Real.exp (-(θ * R * δ / 4) + 1) := by
    refine hup.trans (Real.exp_le_exp.mpr ?_)
    have h1 : t * Acc f (N + 1) ≤ t * (V + δ / 2) + θ := by
      have := mul_le_mul_of_nonneg_left hA ht0
      have e : t * (1 / R) = θ := by simp only [t]; field_simp
      rw [mul_add, e] at this; linarith
    have h2 : θ * R * (θ * D) ≤ θ * R * (δ / 4) :=
      mul_le_mul_of_nonneg_left hθD (by positivity)
    simp only [t] at h1 ⊢
    nlinarith
  -- the lower bound
  have hη : (0 : ℝ) < δ / 2 := by linarith
  have hlow := g.hyp.lower (N + 1) (η := δ / 2) (V := V) hη (by linarith)
  have hE : (P (Ev f (N + 1))).toReal = (1 / 4) ^ (N + 2) := by
    rw [measure_Ev]; simp
  have hfac : (1 : ℝ) / 2 ≤ 1 - Tl r (N + 1) / (δ / 2) ^ 2 := by
    have : Tl r (N + 1) / (δ / 2) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hlow' : (1 / 4 : ℝ) ^ (N + 2) / 2 ≤ (P {ω | V ≤ Y f ω}).toReal := by
    rw [hE] at hlow
    calc (1 / 4 : ℝ) ^ (N + 2) / 2 = (1 / 4) ^ (N + 2) * (1 / 2) := by ring
      _ ≤ (1 / 4) ^ (N + 2) * (1 - Tl r (N + 1) / (δ / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ ≤ _ := hlow
  have hpos : 0 < (1 / 4 : ℝ) ^ (N + 2) / 2 := by positivity
  -- combine
  have hcount : ((N + 1 : ℕ) : ℝ) + 1 ≤ C' * R / Real.log R := hC' (N + 1)
  have h4 : (4 : ℝ) ^ (N + 2) ≤ Real.exp (Real.log 4 * (C' * R / Real.log R)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 ^ (N + 2)), Real.log_pow]
    apply Real.exp_le_exp.mpr
    rw [mul_comm]
    have h4pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have : ((N + 2 : ℕ) : ℝ) ≤ C' * R / Real.log R := by push_cast at hcount ⊢; linarith
    exact mul_le_mul_of_nonneg_left this h4pos
  calc (P {ω | V + δ ≤ Y f ω}).toReal / (P {ω | V ≤ Y f ω}).toReal
      ≤ Real.exp (-(θ * R * δ / 4) + 1) / ((1 / 4 : ℝ) ^ (N + 2) / 2) :=
        div_le_div₀ (Real.exp_pos _).le hup' hpos hlow'
    _ = 2 * 4 ^ (N + 2) * Real.exp (-(θ * R * δ / 4) + 1) := by
        field_simp
        rw [← mul_pow]; norm_num
    _ ≤ Real.exp 1 * Real.exp (Real.log 4 * (C' * R / Real.log R)) *
          Real.exp (-(θ * R * δ / 4) + 1) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul _ h4 (by positivity) (Real.exp_pos _).le
        have := Real.add_one_le_exp 1; linarith
    _ = Real.exp (R * (C' * Real.log 4 / Real.log R - θ * δ / 4) + 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp
        ring

lemma Growth.ratio_pow_le {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (g : Growth f r) {δ V : ℝ} (hδ : 0 < δ)
    {D C' : ℝ} (hD : 0 < D) (hC : ∀ N, Tl r N ≤ D / r N)
    (hC' : ∀ N : ℕ, ((N : ℝ) + 1) ≤ C' * r N / Real.log (r N)) (N : ℕ)
    (hN : V + δ / 2 ≤ Acc f (N + 1)) (hmin : Acc f N < V + δ / 2)
    (hT : Tl r (N + 1) ≤ δ ^ 2 / 8) (k : ℕ) :
    (P {ω | V + δ ≤ Y f ω}).toReal / (P {ω | V ≤ Y f ω}).toReal ^ k ≤
      Real.exp (r (N + 1) * (k * C' * Real.log 4 / Real.log (r (N + 1)) -
        min 1 (δ / (4 * D)) * δ / 4) + (1 + k)) := by
  set R := r (N + 1)
  set θ := min 1 (δ / (4 * D))
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθD : θ * D ≤ δ / 4 := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (δ / (4 * D))) hD.le
    have e : δ / (4 * D) * D = δ / 4 := by field_simp
    rw [e] at this; exact this
  have hR : 1 < R := g.one_lt _
  have hRpos : 0 < R := by linarith
  set t := θ * R
  have ht0 : 0 ≤ t := by positivity
  have htR : t ≤ R := by
    calc t = θ * R := rfl
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right hθ1 hRpos.le
      _ = R := one_mul R
  -- the upper bound
  have hup : (P {ω | V + δ ≤ Y f ω}).toReal ≤
      Real.exp (-(t * (V + δ)) + t * Acc f (N + 1) + t ^ 2 * Tl r (N + 1)) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (g.hyp.measure_ge_le (N + 1) ht0 htR (V + δ))
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have hA : Acc f (N + 1) ≤ V + δ / 2 + 1 / R := by
    rw [Acc_succ]; linarith [g.hyp.top_le (N + 1)]
  have hTt : t ^ 2 * Tl r (N + 1) ≤ θ * R * (θ * D) := by
    have := mul_le_mul_of_nonneg_left (hC (N + 1)) (sq_nonneg t)
    calc t ^ 2 * Tl r (N + 1) ≤ t ^ 2 * (D / R) := this
      _ = θ * R * (θ * D) := by simp only [t]; field_simp
  have hup' : (P {ω | V + δ ≤ Y f ω}).toReal ≤ Real.exp (-(θ * R * δ / 4) + 1) := by
    refine hup.trans (Real.exp_le_exp.mpr ?_)
    have h1 : t * Acc f (N + 1) ≤ t * (V + δ / 2) + θ := by
      have := mul_le_mul_of_nonneg_left hA ht0
      have e : t * (1 / R) = θ := by simp only [t]; field_simp
      rw [mul_add, e] at this; linarith
    have h2 : θ * R * (θ * D) ≤ θ * R * (δ / 4) :=
      mul_le_mul_of_nonneg_left hθD (by positivity)
    simp only [t] at h1 ⊢
    nlinarith
  -- the lower bound
  have hη : (0 : ℝ) < δ / 2 := by linarith
  have hlow := g.hyp.lower (N + 1) (η := δ / 2) (V := V) hη (by linarith)
  have hE : (P (Ev f (N + 1))).toReal = (1 / 4) ^ (N + 2) := by
    rw [measure_Ev]; simp
  have hfac : (1 : ℝ) / 2 ≤ 1 - Tl r (N + 1) / (δ / 2) ^ 2 := by
    have : Tl r (N + 1) / (δ / 2) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hlow' : (1 / 4 : ℝ) ^ (N + 2) / 2 ≤ (P {ω | V ≤ Y f ω}).toReal := by
    rw [hE] at hlow
    calc (1 / 4 : ℝ) ^ (N + 2) / 2 = (1 / 4) ^ (N + 2) * (1 / 2) := by ring
      _ ≤ (1 / 4) ^ (N + 2) * (1 - Tl r (N + 1) / (δ / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ ≤ _ := hlow
  have hpos : 0 < (1 / 4 : ℝ) ^ (N + 2) / 2 := by positivity
  -- combine
  have hcount : ((N + 1 : ℕ) : ℝ) + 1 ≤ C' * R / Real.log R := hC' (N + 1)
  have h4 : (4 : ℝ) ^ (N + 2) ≤ Real.exp (Real.log 4 * (C' * R / Real.log R)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 ^ (N + 2)), Real.log_pow]
    apply Real.exp_le_exp.mpr
    rw [mul_comm]
    have h4pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have : ((N + 2 : ℕ) : ℝ) ≤ C' * R / Real.log R := by push_cast at hcount ⊢; linarith
    exact mul_le_mul_of_nonneg_left this h4pos
  have hlowk : ((1 / 4 : ℝ) ^ (N + 2) / 2) ^ k ≤ (P {ω | V ≤ Y f ω}).toReal ^ k :=
    pow_le_pow_left₀ hpos.le hlow' k
  have hb : 2 * (4 : ℝ) ^ (N + 2) ≤ Real.exp 1 * Real.exp (Real.log 4 * (C' * R / Real.log R)) := by
    apply mul_le_mul _ h4 (by positivity) (Real.exp_pos _).le
    have := Real.add_one_le_exp 1; linarith
  calc (P {ω | V + δ ≤ Y f ω}).toReal / (P {ω | V ≤ Y f ω}).toReal ^ k
      ≤ Real.exp (-(θ * R * δ / 4) + 1) / (((1 / 4 : ℝ) ^ (N + 2) / 2) ^ k) :=
        div_le_div₀ (Real.exp_pos _).le hup' (pow_pos hpos k) hlowk
    _ = Real.exp (-(θ * R * δ / 4) + 1) * (2 * 4 ^ (N + 2)) ^ k := by
        rw [div_eq_mul_inv, ← inv_pow]
        congr 2
        field_simp
        rw [← mul_pow]; norm_num
    _ ≤ Real.exp (-(θ * R * δ / 4) + 1) *
          (Real.exp 1 * Real.exp (Real.log 4 * (C' * R / Real.log R))) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb k) (Real.exp_pos _).le
    _ = Real.exp (R * (k * C' * Real.log 4 / Real.log R - θ * δ / 4) + (1 + k)) := by
        rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        field_simp
        ring

/-- **Corollary T′.** For every `δ > 0`, `P(Y ≥ V + δ) / P(Y ≥ V) → 0` as `V → ∞`. -/
theorem Growth.tendsto_ratio {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (g : Growth f r) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun V => (P {ω | V + δ ≤ Y f ω}).toReal / (P {ω | V ≤ Y f ω}).toReal) atTop
      (𝓝 0) := by
  classical
  obtain ⟨D, hD, hC⟩ := g.tail
  obtain ⟨C', hC'⟩ := g.count
  have hθ : 0 < min 1 (δ / (4 * D)) * δ / 4 := by
    have : 0 < min 1 (δ / (4 * D)) := lt_min one_pos (by positivity)
    positivity
  have hex : ∀ V : ℝ, ∃ N, V + δ / 2 ≤ Acc f N :=
    fun V => (g.acc.eventually_ge_atTop _).exists
  set Nf : ℝ → ℕ := fun V => Nat.find (hex V)
  have hNf : Tendsto Nf atTop atTop := by
    rw [tendsto_atTop]
    intro N0
    set B := (Finset.range (N0 + 1)).sup' Finset.nonempty_range_add_one (Acc f)
    filter_upwards [eventually_ge_atTop B] with V hV
    by_contra hlt
    push Not at hlt
    have h1 := Nat.find_spec (hex V)
    have h2 : Acc f (Nf V) ≤ B := Finset.le_sup' _ (Finset.mem_range.mpr (by omega))
    have : V + δ / 2 ≤ B := h1.trans h2
    linarith
  have hlim : Tendsto (fun V => Real.exp (r (Nf V) *
      (C' * Real.log 4 / Real.log (r (Nf V)) - min 1 (δ / (4 * D)) * δ / 4) + 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((exponent_tendsto hθ).comp (g.tendsto.comp hNf))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun V => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ?_
  have hT := (g.tendsto_Tl.comp hNf).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < δ ^ 2 / 8))
  filter_upwards [hNf.eventually_ge_atTop 1, hT] with V h1 hTV
  obtain ⟨N, hN⟩ : ∃ N, Nf V = N + 1 := ⟨Nf V - 1, by omega⟩
  have hspec : V + δ / 2 ≤ Acc f (N + 1) := hN ▸ Nat.find_spec (hex V)
  have hmin : Acc f N < V + δ / 2 := by
    have := Nat.find_min (hex V) (show N < Nf V by omega)
    push Not at this; exact this
  simp only [Function.comp] at hTV
  rw [hN] at hTV ⊢
  exact g.ratio_le hδ hD hC hC' N hspec hmin hTV

/-- **The tail is faster than any power.** For every `δ > 0` and `k`,
`P(Y ≥ V + δ) / P(Y ≥ V)^k → 0` as `V → ∞`. -/
theorem Growth.tendsto_ratio_pow {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (g : Growth f r) {δ : ℝ}
    (hδ : 0 < δ) (k : ℕ) :
    Tendsto (fun V => (P {ω | V + δ ≤ Y f ω}).toReal / (P {ω | V ≤ Y f ω}).toReal ^ k) atTop
      (𝓝 0) := by
  classical
  obtain ⟨D, hD, hC⟩ := g.tail
  obtain ⟨C', hC'⟩ := g.count
  have hθ : 0 < min 1 (δ / (4 * D)) * δ / 4 := by
    have : 0 < min 1 (δ / (4 * D)) := lt_min one_pos (by positivity)
    positivity
  have hex : ∀ V : ℝ, ∃ N, V + δ / 2 ≤ Acc f N :=
    fun V => (g.acc.eventually_ge_atTop _).exists
  set Nf : ℝ → ℕ := fun V => Nat.find (hex V)
  have hNf : Tendsto Nf atTop atTop := by
    rw [tendsto_atTop]
    intro N0
    set B := (Finset.range (N0 + 1)).sup' Finset.nonempty_range_add_one (Acc f)
    filter_upwards [eventually_ge_atTop B] with V hV
    by_contra hlt
    push Not at hlt
    have h1 := Nat.find_spec (hex V)
    have h2 : Acc f (Nf V) ≤ B := Finset.le_sup' _ (Finset.mem_range.mpr (by omega))
    have : V + δ / 2 ≤ B := h1.trans h2
    linarith
  have hlim : Tendsto (fun V => Real.exp (r (Nf V) *
      (k * C' * Real.log 4 / Real.log (r (Nf V)) - min 1 (δ / (4 * D)) * δ / 4) + (1 + k))) atTop
      (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((exponent_tendsto' (C := k * C' * Real.log 4) (1 + k) hθ).comp
      (g.tendsto.comp hNf))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun V => div_nonneg ENNReal.toReal_nonneg
      (pow_nonneg ENNReal.toReal_nonneg k))) ?_
  have hT := (g.tendsto_Tl.comp hNf).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < δ ^ 2 / 8))
  filter_upwards [hNf.eventually_ge_atTop 1, hT] with V h1 hTV
  obtain ⟨N, hN⟩ : ∃ N, Nf V = N + 1 := ⟨Nf V - 1, by omega⟩
  have hspec : V + δ / 2 ≤ Acc f (N + 1) := hN ▸ Nat.find_spec (hex V)
  have hmin : Acc f N < V + δ / 2 := by
    have := Nat.find_min (hex V) (show N < Nf V by omega)
    push Not at this; exact this
  simp only [Function.comp] at hTV
  rw [hN] at hTV ⊢
  exact g.ratio_pow_le hδ hD hC hC' N hspec hmin hTV k

end LockedPhase
