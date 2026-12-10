module

public import LockedPhase.Prob.Primes

@[expose] public section

/-!
# Pinning: a deep tail forces a coordinate to its largest value

Remove the coordinate `n₀` (`erase f n₀`). The rest `Y'` of the series does not depend on `ω n₀`, so it
is independent of it, and `Y = Y' + f n₀ (ω n₀)` almost surely. If every other value of `f n₀` is
at least `d > 0` below the largest one, then
`P(Y ≥ V, ω n₀ ≠ k₀) / P(Y ≥ V) ≤ 4 P(Y' ≥ W + d) / P(Y' ≥ W) → 0` (Corollary T′ for `Y'`).
-/

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace LockedPhase

/-- The coordinates with the `n₀`-th removed. -/
def erase (f : ℕ → Fin 4 → ℝ) (n₀ : ℕ) : ℕ → Fin 4 → ℝ := fun n => if n = n₀ then 0 else f n

lemma S_erase (f : ℕ → Fin 4 → ℝ) (n₀ : ℕ) {M : ℕ} (hM : n₀ ≤ M) (ω : ℕ → Fin 4) :
    S f M ω = S (erase f n₀) M ω + f n₀ (ω n₀) := by
  have h : ∀ n, X f n ω = X (erase f n₀) n ω + (if n = n₀ then f n₀ (ω n₀) else 0) := by
    intro n; unfold X LockedPhase.erase
    by_cases hn : n = n₀
    · subst hn; simp
    · simp [hn]
  simp only [S]
  rw [Finset.sum_congr rfl (fun n _ => h n), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [Finset.mem_range]; omega

lemma top_erase (f : ℕ → Fin 4 → ℝ) (n₀ n : ℕ) :
    top (erase f n₀) n = if n = n₀ then 0 else top f n := by
  unfold top erase
  split_ifs
  · simp
  · rfl

lemma Acc_erase (f : ℕ → Fin 4 → ℝ) (n₀ : ℕ) {N : ℕ} (hN : n₀ ≤ N) :
    Acc (erase f n₀) N = Acc f N - top f n₀ := by
  have h : ∀ n, top f n = top (erase f n₀) n + (if n = n₀ then top f n₀ else 0) := by
    intro n; rw [top_erase]
    by_cases hn : n = n₀
    · subst hn; simp
    · simp [hn]
  simp only [Acc]
  rw [Finset.sum_congr rfl (fun n _ => h n), Finset.sum_add_distrib, Finset.sum_ite_eq']
  have : n₀ ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  simp [this]

lemma Growth.erase {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (g : Growth f r) (n₀ : ℕ) :
    Growth (erase f n₀) r where
  hyp :=
    { mean := fun n => by unfold LockedPhase.erase; split_ifs
                          · simp
                          · exact g.hyp.mean n
      pos := g.hyp.pos
      mono := g.hyp.mono
      bound := fun n k => by
        unfold LockedPhase.erase; split_ifs
        · simp only [Pi.zero_apply, abs_zero]; exact (one_div_pos.mpr (g.hyp.pos n)).le
        · exact g.hyp.bound n k
      summ := g.hyp.summ }
  one_lt := g.one_lt
  tendsto := g.tendsto
  count := g.count
  tail := g.tail
  acc := by
    refine (tendsto_atTop_add_const_right _ (-top f n₀) g.acc).congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with N hN
    rw [Acc_erase f n₀ hN]; ring

lemma Growth.Y_erase {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (g : Growth f r) (n₀ : ℕ) :
    ∀ᵐ ω ∂P, Y f ω = Y (LockedPhase.erase f n₀) ω + f n₀ (ω n₀) := by
  filter_upwards [tendsto_Y f g.hyp.mean g.hyp.summable_sq,
    tendsto_Y _ (g.erase n₀).hyp.mean (g.erase n₀).hyp.summable_sq] with ω h1 h2
  refine tendsto_nhds_unique h1 ((h2.add_const (f n₀ (ω n₀))).congr' ?_)
  filter_upwards [eventually_ge_atTop n₀] with M hM
  rw [S_erase f n₀ hM]

/-- The σ-algebra of the coordinates other than `n₀`. -/
def mOther (n₀ : ℕ) : MeasurableSpace (ℕ → Fin 4) :=
  ⨆ i ∈ {n | n ≠ n₀}, MeasurableSpace.comap (fun ω : ℕ → Fin 4 => ω i) inferInstance

lemma measurable_Y_erase (f : ℕ → Fin 4 → ℝ) (n₀ : ℕ) :
    Measurable[mOther n₀] (Y (erase f n₀)) := by
  have hS : ∀ M, StronglyMeasurable[mOther n₀] (S (erase f n₀) M) := by
    intro M
    apply Measurable.stronglyMeasurable
    unfold S
    refine Finset.measurable_sum _ (fun n _ => ?_)
    by_cases hn : n = n₀
    · have : X (erase f n₀) n = fun _ => 0 := by funext ω; simp [X, LockedPhase.erase, hn]
      rw [this]; exact measurable_const
    · have hle : MeasurableSpace.comap (fun ω : ℕ → Fin 4 => ω n) inferInstance ≤ mOther n₀ :=
        le_iSup₂ (f := fun i (_ : i ∈ {n | n ≠ n₀}) =>
          MeasurableSpace.comap (fun ω : ℕ → Fin 4 => ω i) inferInstance) n hn
      have : Measurable[MeasurableSpace.comap (fun ω : ℕ → Fin 4 => ω n) inferInstance]
          (X (erase f n₀) n) :=
        (measurable_of_finite (erase f n₀ n)).comp (comap_measurable _)
      exact this.mono hle le_rfl
  have := @StronglyMeasurable.limUnder ℕ _ ℝ (mOther n₀) _ _ atTop _ _ _ _ hS
  exact this.measurable

lemma measure_coord_inter (f : ℕ → Fin 4 → ℝ) (n₀ : ℕ) (k : Fin 4) (W : ℝ) :
    P ({ω | ω n₀ = k} ∩ {ω | W ≤ Y (erase f n₀) ω}) =
      4⁻¹ * P {ω | W ≤ Y (erase f n₀) ω} := by
  have hind : Indep (⨆ i ∈ ({n₀} : Set ℕ),
      MeasurableSpace.comap (fun ω : ℕ → Fin 4 => ω i) inferInstance) (mOther n₀) P :=
    indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le)
      iIndepFun_coord.iIndep (by simp [Set.disjoint_left])
  have h1 : MeasurableSet[⨆ i ∈ ({n₀} : Set ℕ),
      MeasurableSpace.comap (fun ω : ℕ → Fin 4 => ω i) inferInstance] {ω | ω n₀ = k} := by
    have : MeasurableSet[MeasurableSpace.comap (fun ω : ℕ → Fin 4 => ω n₀) inferInstance]
        {ω : ℕ → Fin 4 | ω n₀ = k} := ⟨{k}, MeasurableSet.of_discrete, rfl⟩
    exact (le_iSup₂ (f := fun i (_ : i ∈ ({n₀} : Set ℕ)) =>
      MeasurableSpace.comap (fun ω : ℕ → Fin 4 => ω i) inferInstance) n₀ rfl) _ this
  have h2 : MeasurableSet[mOther n₀] {ω | W ≤ Y (erase f n₀) ω} :=
    measurable_Y_erase f n₀ measurableSet_Ici
  rw [(Indep_iff _ _ _).mp hind _ _ h1 h2]
  congr 1
  have : P {ω | ω n₀ = k} = unif4 {k} := by
    rw [← Measure.infinitePi_map_eval (μ := fun _ : ℕ => unif4) n₀,
      Measure.map_apply (measurable_pi_apply n₀) MeasurableSet.of_discrete]
    rfl
  rw [this, unif4_singleton]


/-- **Pinning.** If every value of `f n₀` other than the largest is at least `d > 0` below it, then
given `Y ≥ V` the coordinate `n₀` takes its largest value with conditional probability tending to
`1` as `V → ∞`. -/
theorem Growth.pin {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (g : Growth f r) (n₀ : ℕ) {d : ℝ}
    (hd : 0 < d) (hgap : ∀ k, k ≠ kTop f n₀ → f n₀ k ≤ top f n₀ - d) :
    Tendsto (fun V => (P {ω | V ≤ Y f ω ∧ ω n₀ ≠ kTop f n₀}).toReal /
      (P {ω | V ≤ Y f ω}).toReal) atTop (𝓝 0) := by
  set f' := LockedPhase.erase f n₀
  have g' : Growth f' r := g.erase n₀
  set c := top f n₀
  have hY := g.Y_erase n₀
  have hlim : Tendsto (fun V => 4 * ((P {ω | (V - c) + d ≤ Y f' ω}).toReal /
      (P {ω | V - c ≤ Y f' ω}).toReal)) atTop (𝓝 (4 * 0)) :=
    ((g'.tendsto_ratio hd).comp (tendsto_atTop_add_const_right _ (-c) tendsto_id)).const_mul 4
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun V => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (fun V => ?_)
  -- the numerator
  have hnum : P {ω | V ≤ Y f ω ∧ ω n₀ ≠ kTop f n₀} ≤ P {ω | (V - c) + d ≤ Y f' ω} := by
    apply measure_mono_ae
    filter_upwards [hY] with ω hω hmem
    obtain ⟨h1, h2⟩ := hmem
    have := hgap (ω n₀) h2
    show (V - c) + d ≤ Y f' ω
    linarith
  -- the denominator
  have hden : 4⁻¹ * P {ω | V - c ≤ Y f' ω} ≤ P {ω | V ≤ Y f ω} := by
    rw [← measure_coord_inter f n₀ (kTop f n₀) (V - c)]
    apply measure_mono_ae
    filter_upwards [hY] with ω hω hmem
    obtain ⟨h1, h2⟩ := hmem
    simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
    rw [hω, h1, f_kTop f n₀]
    linarith
  have hpos' : 0 < (P {ω | V - c ≤ Y f' ω}).toReal := g'.measure_pos _
  have hden' : (P {ω | V - c ≤ Y f' ω}).toReal / 4 ≤ (P {ω | V ≤ Y f ω}).toReal := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) hden
    rw [ENNReal.toReal_mul] at this
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at this
    linarith
  have hnum' := ENNReal.toReal_mono (measure_ne_top _ _) hnum
  calc (P {ω | V ≤ Y f ω ∧ ω n₀ ≠ kTop f n₀}).toReal / (P {ω | V ≤ Y f ω}).toReal
      ≤ (P {ω | (V - c) + d ≤ Y f' ω}).toReal / ((P {ω | V - c ≤ Y f' ω}).toReal / 4) :=
        div_le_div₀ ENNReal.toReal_nonneg hnum' (by positivity) hden'
    _ = 4 * ((P {ω | (V - c) + d ≤ Y f' ω}).toReal / (P {ω | V - c ≤ Y f' ω}).toReal) := by
        field_simp

end LockedPhase
