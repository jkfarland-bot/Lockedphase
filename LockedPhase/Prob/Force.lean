module

public import LockedPhase.Prob.Tail

@[expose] public section

/-!
# The forcing lower bound

Force the first `N + 1` coordinates to their largest values (probability `4^{-(N+1)}`); the rest of
the series is then below `-η` with probability at most `T N / η²`, by Chebyshev's inequality. So
`P(Y ≥ A N - η) ≥ 4^{-(N+1)} (1 - T N / η²)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace LockedPhase

/-- A coordinate value at which `f n` is largest. -/
def kTop (f : ℕ → Fin 4 → ℝ) (n : ℕ) : Fin 4 := Classical.choose (exists_top f n)

lemma f_kTop (f : ℕ → Fin 4 → ℝ) (n : ℕ) : f n (kTop f n) = top f n :=
  Classical.choose_spec (exists_top f n)

/-- The event that the first `N + 1` coordinates take their largest values. -/
def Ev (f : ℕ → Fin 4 → ℝ) (N : ℕ) : Set (ℕ → Fin 4) :=
  Set.pi (Finset.range (N + 1) : Set ℕ) (fun n => {kTop f n})

lemma measurableSet_Ev (f : ℕ → Fin 4 → ℝ) (N : ℕ) : MeasurableSet (Ev f N) :=
  MeasurableSet.pi (Finset.range (N + 1)).countable_toSet (fun _ _ => MeasurableSet.of_discrete)

lemma unif4_singleton (k : Fin 4) : unif4 {k} = 4⁻¹ := by
  simp [unif4]

lemma measure_Ev (f : ℕ → Fin 4 → ℝ) (N : ℕ) : P (Ev f N) = (4⁻¹ : ENNReal) ^ (N + 1) := by
  unfold P Ev
  refine (Measure.infinitePi_pi (μ := fun _ : ℕ => unif4) (s := Finset.range (N + 1))
    (t := fun n => {kTop f n}) (fun _ _ => MeasurableSet.of_discrete)).trans ?_
  simp [unif4_singleton]

lemma S_on_Ev (f : ℕ → Fin 4 → ℝ) (N : ℕ) {ω : ℕ → Fin 4} (hω : ω ∈ Ev f N) :
    S f N ω = Acc f N := by
  simp only [S, X, Acc]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have : ω n = kTop f n := hω n (by simpa using hn)
  rw [this, f_kTop f n]

/-- The coordinates after `N`. -/
def after (f : ℕ → Fin 4 → ℝ) (N : ℕ) : ℕ → Fin 4 → ℝ := fun n => if n ≤ N then 0 else f n

lemma S_after (f : ℕ → Fin 4 → ℝ) {N M : ℕ} (hNM : N ≤ M) (ω : ℕ → Fin 4) :
    S (after f N) M ω = S f M ω - S f N ω := by
  simp only [S, X, after]
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : N + 1 ≤ M + 1),
    ← Finset.sum_range_add_sum_Ico (fun n => f n (ω n)) (by omega : N + 1 ≤ M + 1)]
  have h1 : ∑ n ∈ Finset.range (N + 1), (if n ≤ N then (0 : Fin 4 → ℝ) else f n) (ω n) = 0 :=
    Finset.sum_eq_zero (fun n hn => by
      have : n ≤ N := by simp at hn; omega
      simp [this])
  have h2 : ∑ n ∈ Finset.Ico (N + 1) (M + 1), (if n ≤ N then (0 : Fin 4 → ℝ) else f n) (ω n) =
      ∑ n ∈ Finset.Ico (N + 1) (M + 1), f n (ω n) :=
    Finset.sum_congr rfl (fun n hn => by
      have : ¬ n ≤ N := by simp at hn; omega
      simp [this])
  rw [h1, h2]; ring

lemma S_after_eq (f : ℕ → Fin 4 → ℝ) (N M : ℕ) (ω : ℕ → Fin 4) :
    S (after f N) M ω = (fun x : (Finset.Ioc N M) → Fin 4 => ∑ i : Finset.Ioc N M, f i.1 (x i))
      (fun i : Finset.Ioc N M => ω i) := by
  simp only [S, X, after]
  rw [Finset.sum_coe_sort (Finset.Ioc N M) (fun i => f i (ω i))]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (fun n => n ≤ N)]
  have h1 : ∑ n ∈ (Finset.range (M + 1)).filter (fun n => n ≤ N),
      (if n ≤ N then (0 : Fin 4 → ℝ) else f n) (ω n) = 0 :=
    Finset.sum_eq_zero (fun n hn => by simp at hn; simp [hn.2])
  rw [h1, zero_add]
  have hset : (Finset.range (M + 1)).filter (fun n => ¬ n ≤ N) = Finset.Ioc N M := by
    ext n; simp; omega
  rw [hset]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have : ¬ n ≤ N := by simp at hn; omega
  simp [this]

lemma Ev_indicator_eq (f : ℕ → Fin 4 → ℝ) (N : ℕ) (ω : ℕ → Fin 4) :
    (Ev f N).indicator (fun _ => (1 : ℝ)) ω =
      (fun x : (Finset.range (N + 1)) → Fin 4 =>
        if ∀ i : Finset.range (N + 1), x i = kTop f i then (1 : ℝ) else 0)
        (fun i : Finset.range (N + 1) => ω i) := by
  simp only [Set.indicator, Ev, Set.mem_pi, Finset.coe_range, Set.mem_Iio, Set.mem_singleton_iff]
  congr 1
  apply propext
  constructor
  · intro h i; exact h i (Finset.mem_range.mp i.2)
  · intro h n hn; exact h ⟨n, Finset.mem_range.mpr hn⟩


lemma after_mean {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (h : Hyp f r) (N n : ℕ) :
    ∑ k, after f N n k = 0 := by
  unfold after; split_ifs
  · simp
  · exact h.mean n

lemma Hyp.integral_after_sq_le {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (h : Hyp f r) (N M : ℕ) :
    ∫ ω, S (after f N) M ω ^ 2 ∂P ≤ Tl r N := by
  rw [integral_S_sq _ (after_mean h N) M]
  calc ∑ n ∈ Finset.range (M + 1), (1 / 4) * ∑ k, after f N n k ^ 2
      ≤ ∑ n ∈ Finset.range (M + 1), (if N < n then 1 / r n ^ 2 else 0) := by
        refine Finset.sum_le_sum (fun n _ => ?_)
        unfold after
        split_ifs with h1 h2 h2
        · omega
        · simp
        · have : ∀ k, f n k ^ 2 ≤ 1 / r n ^ 2 := fun k => by
            rw [← sq_abs, one_div, ← inv_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (by rw [← one_div]; exact h.bound n k) 2
          calc (1 / 4) * ∑ k, f n k ^ 2 ≤ (1 / 4) * ∑ _k : Fin 4, 1 / r n ^ 2 :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => this k)) (by norm_num)
            _ = 1 / r n ^ 2 := by simp
        · omega
    _ ≤ Tl r N := (h.summable_Tl N).sum_le_tsum _ (fun n _ => by split_ifs <;> positivity)

lemma Hyp.integral_Ev_after_sq_le {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (h : Hyp f r) (N M : ℕ) :
    ∫ ω, (Ev f N).indicator (fun _ => (1 : ℝ)) ω * S (after f N) M ω ^ 2 ∂P ≤
      (P (Ev f N)).toReal * Tl r N := by
  have hind := indep_of_disjoint (Finset.range (N + 1)) (Finset.Ioc N M)
    (Finset.disjoint_left.mpr (fun a ha hb => by simp at ha hb; omega))
    (fun x : (Finset.range (N + 1)) → Fin 4 =>
        if ∀ i : Finset.range (N + 1), x i = kTop f i then (1 : ℝ) else 0)
    (fun x : (Finset.Ioc N M) → Fin 4 => (∑ i : Finset.Ioc N M, f i.1 (x i)) ^ 2)
  have e1 : (fun ω => (Ev f N).indicator (fun _ => (1 : ℝ)) ω) = _ :=
    funext (Ev_indicator_eq f N)
  have e2 : (fun ω => S (after f N) M ω ^ 2) =
      fun ω => (fun x : (Finset.Ioc N M) → Fin 4 => (∑ i : Finset.Ioc N M, f i.1 (x i)) ^ 2)
        (fun i : Finset.Ioc N M => ω i) := by
    funext ω; rw [S_after_eq]
  rw [← e1, ← e2] at hind
  rw [hind.integral_fun_mul_eq_mul_integral
    ((measurable_const.indicator (measurableSet_Ev f N)).aestronglyMeasurable)
    ((measurable_S _ M).pow_const 2).aestronglyMeasurable]
  have hP : ∫ ω, (Ev f N).indicator (fun _ => (1 : ℝ)) ω ∂P = (P (Ev f N)).toReal := by
    rw [integral_indicator (measurableSet_Ev f N)]
    simp [Measure.real]
  rw [hP]
  exact mul_le_mul_of_nonneg_left (h.integral_after_sq_le N M) ENNReal.toReal_nonneg


/-- Chebyshev's inequality for the rest of the series on the forced event. -/
lemma Hyp.measure_Ev_dev_le {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (h : Hyp f r) (N : ℕ) {η : ℝ}
    (hη : 0 < η) :
    η ^ 2 * (P (Ev f N ∩ {ω | Y f ω - S f N ω ≤ -η})).toReal ≤ (P (Ev f N)).toReal * Tl r N := by
  set E := Ev f N
  have hE := measurableSet_Ev f N
  set F : (ℕ → Fin 4) → ENNReal :=
    E.indicator (fun ω => ENNReal.ofReal ((Y f ω - S f N ω) ^ 2))
  set FM : ℕ → (ℕ → Fin 4) → ENNReal :=
    fun M => E.indicator (fun ω => ENNReal.ofReal (S (after f N) M ω ^ 2))
  have hmF : Measurable F := by
    refine Measurable.indicator ?_ hE
    have := measurable_Y f; have := measurable_S f N; fun_prop
  have hmFM : ∀ M, Measurable (FM M) := by
    intro M; refine Measurable.indicator ?_ hE
    have := measurable_S (after f N) M; fun_prop
  have hsub : E ∩ {ω | Y f ω - S f N ω ≤ -η} ⊆ {ω | ENNReal.ofReal (η ^ 2) ≤ F ω} := by
    rintro ω ⟨hωE, hω⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    simp only [F, Set.indicator_of_mem hωE]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  have hmarkov : ENNReal.ofReal (η ^ 2) * P {ω | ENNReal.ofReal (η ^ 2) ≤ F ω} ≤ ∫⁻ ω, F ω ∂P :=
    mul_meas_ge_le_lintegral₀ (μ := P) hmF.aemeasurable _
  have hlim : ∀ᵐ ω ∂P, liminf (fun M => FM M ω) atTop = F ω := by
    filter_upwards [tendsto_Y f h.mean h.summable_sq] with ω hω
    apply Tendsto.liminf_eq
    by_cases hωE : ω ∈ E
    · simp only [FM, F, Set.indicator_of_mem hωE]
      have hc : Continuous (fun y : ℝ => ENNReal.ofReal ((y - S f N ω) ^ 2)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      refine ((hc.tendsto _).comp hω).congr' ?_
      filter_upwards [eventually_ge_atTop N] with M hM
      simp [S_after f hM]
    · simp [FM, F, Set.indicator_of_notMem hωE]
  have hfatou : ∫⁻ ω, F ω ∂P ≤ liminf (fun M => ∫⁻ ω, FM M ω ∂P) atTop := by
    rw [← lintegral_congr_ae hlim]
    exact lintegral_liminf_le hmFM
  have hbound : ∀ M, ∫⁻ ω, FM M ω ∂P ≤ ENNReal.ofReal ((P E).toReal * Tl r N) := by
    intro M
    have heq : ∀ ω, FM M ω =
        ENNReal.ofReal (E.indicator (fun _ => (1 : ℝ)) ω * S (after f N) M ω ^ 2) := by
      intro ω
      by_cases hωE : ω ∈ E <;> simp [FM, hωE]
    simp_rw [heq]
    have hint : Integrable
        (fun ω => E.indicator (fun _ => (1 : ℝ)) ω * S (after f N) M ω ^ 2) P := by
      refine ((memLp_S (after f N) M 2).integrable_sq).bdd_mul
        ((measurable_const.indicator hE).aestronglyMeasurable) (c := 1) ?_
      exact Eventually.of_forall (fun ω => by
        by_cases hωE : ω ∈ E <;> simp [hωE])
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (fun ω => by
        by_cases hωE : ω ∈ E <;> simp [hωE, sq_nonneg]))]
    exact ENNReal.ofReal_le_ofReal (h.integral_Ev_after_sq_le N M)
  have htot : ENNReal.ofReal (η ^ 2) * P (E ∩ {ω | Y f ω - S f N ω ≤ -η}) ≤
      ENNReal.ofReal ((P E).toReal * Tl r N) := by
    calc ENNReal.ofReal (η ^ 2) * P (E ∩ {ω | Y f ω - S f N ω ≤ -η})
        ≤ ENNReal.ofReal (η ^ 2) * P {ω | ENNReal.ofReal (η ^ 2) ≤ F ω} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ∫⁻ ω, F ω ∂P := hmarkov
      _ ≤ liminf (fun M => ∫⁻ ω, FM M ω ∂P) atTop := hfatou
      _ ≤ ENNReal.ofReal ((P E).toReal * Tl r N) := by
          apply liminf_le_of_frequently_le'
          exact Frequently.of_forall hbound
  have hT : 0 ≤ Tl r N := tsum_nonneg (fun n => by split_ifs <;> positivity)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  rwa [ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg hT)] at this


/-- The forcing lower bound. -/
theorem Hyp.lower {f : ℕ → Fin 4 → ℝ} {r : ℕ → ℝ} (h : Hyp f r) (N : ℕ) {η V : ℝ} (hη : 0 < η)
    (hV : V ≤ Acc f N - η) :
    (P (Ev f N)).toReal * (1 - Tl r N / η ^ 2) ≤ (P {ω | V ≤ Y f ω}).toReal := by
  have hsub : Ev f N ⊆ {ω | V ≤ Y f ω} ∪ (Ev f N ∩ {ω | Y f ω - S f N ω ≤ -η}) := by
    intro ω hω
    by_cases hY : Y f ω - S f N ω ≤ -η
    · exact Or.inr ⟨hω, hY⟩
    · left
      simp only [Set.mem_ofPred_eq]
      rw [S_on_Ev f N hω] at hY
      linarith
  have h1 := (measure_mono (μ := P) hsub).trans (measure_union_le _ _)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  have h3 := h.measure_Ev_dev_le N hη
  have hη2 : 0 < η ^ 2 := by positivity
  have : (P (Ev f N ∩ {ω | Y f ω - S f N ω ≤ -η})).toReal ≤
      (P (Ev f N)).toReal * Tl r N / η ^ 2 := by
    rw [le_div_iff₀ hη2]; linarith
  have e : (P (Ev f N)).toReal * (1 - Tl r N / η ^ 2) =
      (P (Ev f N)).toReal - (P (Ev f N)).toReal * Tl r N / η ^ 2 := by ring
  linarith

end LockedPhase
