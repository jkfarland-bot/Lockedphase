module

public import LockedPhase.Prob.Final

@[expose] public section

/-!
# Proposition B′: the crossings are one-sided

Complex conjugation of every coordinate preserves `P` and reverses the argument series, so the law of
`Y fArg` is symmetric. The centre `-arctan(1/2)` of `Θ` then makes the two crossings of level `L`
the tail events `Y ≥ L - a` (lower) and `Y ≥ L + a` (upper), `a = arctan(1/2)`, and the upper one is
smaller than every power of the lower one as `L → ∞`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

noncomputable section

namespace LockedPhase

/-- Complex conjugation `z = i ↔ z = -i` at every coordinate. -/
def conjAll (ω : ℕ → Fin 4) : ℕ → Fin 4 := fun n => swapC (ω n)

lemma measurable_conjAll : Measurable conjAll :=
  Measurable.of_eval (fun n => (measurable_of_finite swapC).comp (measurable_pi_apply n))

lemma measurePreserving_conjAll : MeasurePreserving conjAll P P := by
  refine ⟨measurable_conjAll, ?_⟩
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => unif4) (f := fun _ => swapC)
    (fun _ => measurable_of_finite swapC)
  unfold P
  have e : (fun (x : ℕ → Fin 4) (i : ℕ) => swapC (x i)) = conjAll := rfl
  rw [e] at h
  rw [h]
  congr 1
  funext i
  exact unif4_map_sw flipC

lemma S_fArg_conjAll (M : ℕ) (ω : ℕ → Fin 4) : S fArg M (conjAll ω) = -S fArg M ω := by
  simp only [S, X, conjAll, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  generalize ω n = k; fin_cases k <;> simp [fArg, swapC]

lemma ae_Y_fArg_conjAll : ∀ᵐ ω ∂P, Y fArg (conjAll ω) = -Y fArg ω := by
  filter_upwards [tendsto_Y fArg growth_fArg.hyp.mean growth_fArg.hyp.summable_sq] with ω hω
  have h : Tendsto (fun N => S fArg N (conjAll ω)) atTop (𝓝 (-Y fArg ω)) := by
    simp_rw [S_fArg_conjAll]; exact hω.neg
  exact h.limUnder_eq

/-- The law of the argument series is symmetric. -/
lemma measure_neg_Y_fArg (W : ℝ) : P {ω | W ≤ -Y fArg ω} = P {ω | W ≤ Y fArg ω} := by
  have hm : MeasurableSet {ω : ℕ → Fin 4 | W ≤ Y fArg ω} := measurable_Y fArg measurableSet_Ici
  rw [← measurePreserving_conjAll.measure_preimage hm.nullMeasurableSet]
  apply measure_congr
  filter_upwards [ae_Y_fArg_conjAll] with ω hω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hω]

/-- **Proposition B′, in the model.** For every `k`,
`P(Θ ≥ L) / P(Θ ≤ -L)^k → 0` as `L → ∞`: an upper crossing is rarer than any power of a lower one. -/
theorem crossing_one_sided (k : ℕ) :
    Tendsto (fun L => (P {ω | L ≤ thetaM ω}).toReal / (P {ω | thetaM ω ≤ -L}).toReal ^ k)
      atTop (𝓝 0) := by
  set a := arctan (1 / 2)
  have ha : 0 < a := arctan_pos.mpr (by norm_num)
  have hlim := (growth_fArg.tendsto_ratio_pow (by linarith : (0 : ℝ) < 2 * a) k).comp
    (tendsto_atTop_add_const_right _ (-a) tendsto_id)
  refine hlim.congr (fun L => ?_)
  simp only [Function.comp, id]
  have hth : ∀ ω, thetaM ω = -a - Y fArg ω := fun ω => by
    simp only [thetaM, a]; push_cast; ring
  have e1 : {ω | L ≤ thetaM ω} = {ω | L + a ≤ -Y fArg ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, hth]; constructor <;> intro h <;> linarith
  have e2 : {ω | thetaM ω ≤ -L} = {ω | L + -a ≤ Y fArg ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, hth]; constructor <;> intro h <;> linarith
  rw [e1, e2, measure_neg_Y_fArg]
  congr 3
  ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith

end LockedPhase
