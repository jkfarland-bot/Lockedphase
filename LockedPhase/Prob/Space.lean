module

public import Mathlib

@[expose] public section

/-!
# The model as a probability space

`Ω = ℕ → Fin 4` with the product of uniform measures. The `n`-th coordinate `ω n` indexes the
value `z = i^{ω n}` at the `n`-th prime of the model. For a family `f n : Fin 4 → ℝ` we write
`X f n ω = f n (ω n)` and `S f N ω = ∑_{n ≤ N} X f n ω`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace LockedPhase

/-- The uniform probability measure on `Fin 4`. -/
def unif4 : Measure (Fin 4) := ((4 : ℕ) : ENNReal)⁻¹ • Measure.count

instance instProbUnif4 : IsProbabilityMeasure unif4 := by
  constructor
  simp [unif4, Measure.count_univ]
  rw [ENNReal.inv_mul_cancel] <;> norm_num

/-- The model probability measure on `ℕ → Fin 4`. -/
def P : Measure (ℕ → Fin 4) := Measure.infinitePi (fun _ => unif4)

instance instProbP : IsProbabilityMeasure P := by unfold P; infer_instance

/-- The coordinate variable `f n (ω n)`. -/
def X (f : ℕ → Fin 4 → ℝ) (n : ℕ) (ω : ℕ → Fin 4) : ℝ := f n (ω n)

/-- The partial sum `∑_{n ≤ N} f n (ω n)`. -/
def S (f : ℕ → Fin 4 → ℝ) (N : ℕ) (ω : ℕ → Fin 4) : ℝ := ∑ n ∈ Finset.range (N + 1), X f n ω

lemma integral_unif4 (g : Fin 4 → ℝ) : ∫ k, g k ∂unif4 = (1 / 4) * ∑ k, g k := by
  unfold unif4
  rw [integral_smul_measure, integral_count]
  simp [smul_eq_mul]

lemma measurable_X (f : ℕ → Fin 4 → ℝ) (n : ℕ) : Measurable (X f n) :=
  (measurable_of_finite (f n)).comp (measurable_pi_apply n)

lemma integral_X (f : ℕ → Fin 4 → ℝ) (n : ℕ) : ∫ ω, X f n ω ∂P = (1 / 4) * ∑ k, f n k := by
  have h : (P.map (fun ω => ω n)) = unif4 := by
    unfold P; exact Measure.infinitePi_map_eval _ n
  unfold X
  rw [← integral_unif4, ← h, integral_map (measurable_pi_apply n).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]

lemma iIndepFun_X (f : ℕ → Fin 4 → ℝ) : iIndepFun (X f) P := by
  have := iIndepFun_infinitePi (P := fun _ : ℕ => unif4) (X := fun n => f n)
    (fun n => measurable_of_finite (f n))
  exact this

end LockedPhase
