module

public import LockedPhase.Prob.Arg

@[expose] public section

/-!
# The sign flip at one coordinate

`flip n` exchanges `z_q = 1` and `z_q = -1` at the coordinate `n` (the values `0` and `2` of `Fin 4`).
It preserves `P`, and the argument series does not see it, since `z = ±1` turns the argument by `0`.
So for every `G` that `flip n` leaves unchanged, `E[G · ε(ω n)] = 0`, where `ε = 1, 0, -1, 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

noncomputable section

namespace LockedPhase

/-- Exchange `0` and `2` in `Fin 4`. -/
def swapK (k : Fin 4) : Fin 4 := ![2, 1, 0, 3] k

lemma swapK_swapK (k : Fin 4) : swapK (swapK k) = k := by fin_cases k <;> rfl

/-- The sign `ε(z)`: `1` at `z = 1`, `-1` at `z = -1`, `0` at `z = ±i`. -/
def eps (k : Fin 4) : ℝ := ![1, 0, -1, 0] k

lemma eps_swapK (k : Fin 4) : eps (swapK k) = -eps k := by
  fin_cases k <;> simp [eps, swapK]

lemma eps_sq_le (k : Fin 4) : eps k ^ 2 ≤ 1 := by fin_cases k <;> simp [eps]

/-- The flip at coordinate `n`. -/
def flipAt (n : ℕ) (ω : ℕ → Fin 4) : ℕ → Fin 4 := fun i => if i = n then swapK (ω i) else ω i

lemma flipAt_flipAt (n : ℕ) (ω : ℕ → Fin 4) : flipAt n (flipAt n ω) = ω := by
  funext i; by_cases h : i = n <;> simp [flipAt, h, swapK_swapK]

lemma measurable_flipAt (n : ℕ) : Measurable (flipAt n) := by
  refine Measurable.of_eval (fun i => ?_)
  by_cases h : i = n
  · have : (fun ω : ℕ → Fin 4 => flipAt n ω i) = fun ω => swapK (ω i) := by
      funext ω; simp [flipAt, h]
    rw [this]; exact (measurable_of_finite swapK).comp (measurable_pi_apply i)
  · have : (fun ω : ℕ → Fin 4 => flipAt n ω i) = fun ω => ω i := by
      funext ω; simp [flipAt, h]
    rw [this]; exact measurable_pi_apply i

/-- The flip as a measurable equivalence. -/
def flipEquiv (n : ℕ) : (ℕ → Fin 4) ≃ᵐ (ℕ → Fin 4) where
  toFun := flipAt n
  invFun := flipAt n
  left_inv := flipAt_flipAt n
  right_inv := flipAt_flipAt n
  measurable_toFun := measurable_flipAt n
  measurable_invFun := measurable_flipAt n

lemma unif4_map_swapK : unif4.map swapK = unif4 := by
  refine Measure.ext_of_singleton (fun a => ?_)
  rw [Measure.map_apply (measurable_of_finite swapK) MeasurableSet.of_discrete]
  have : swapK ⁻¹' {a} = {swapK a} := by
    ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h; rw [← h, swapK_swapK]
    · intro h; rw [h, swapK_swapK]
  rw [this, unif4_singleton, unif4_singleton]

lemma measurePreserving_flipAt (n : ℕ) : MeasurePreserving (flipAt n) P P := by
  refine ⟨measurable_flipAt n, ?_⟩
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => unif4)
    (f := fun i => if i = n then swapK else id) (fun i => by
      by_cases h : i = n
      · simp only [h, ↓reduceIte]; exact measurable_of_finite swapK
      · simp only [h, ↓reduceIte]; exact measurable_id)
  have e : (fun (x : ℕ → Fin 4) (i : ℕ) => (if i = n then swapK else id) (x i)) = flipAt n := by
    funext x i; by_cases h : i = n <;> simp [flipAt, h]
  rw [e] at h
  unfold P
  rw [h]
  congr 1
  funext i
  by_cases h : i = n
  · simp only [h, ↓reduceIte]; exact unif4_map_swapK
  · simp only [h, ↓reduceIte]; exact Measure.map_id

/-- If `G` is unchanged by the flip at `n`, then `E[G · ε(ω n)] = 0`. -/
lemma integral_mul_eps_eq_zero (n : ℕ) (G : (ℕ → Fin 4) → ℝ)
    (hinv : ∀ ω, G (flipAt n ω) = G ω) :
    ∫ ω, G ω * eps (ω n) ∂P = 0 := by
  have h := (measurePreserving_flipAt n).integral_comp' (f := flipEquiv n)
    (fun ω => G ω * eps (ω n))
  have e : ∀ ω, G (flipEquiv n ω) * eps (flipEquiv n ω n) = -(G ω * eps (ω n)) := by
    intro ω
    show G (flipAt n ω) * eps (flipAt n ω n) = _
    rw [hinv]; simp [flipAt, eps_swapK]
  simp_rw [e, integral_neg] at h
  linarith

/-- The argument series does not see the flip. -/
lemma Y_fArg_flipAt (n : ℕ) (ω : ℕ → Fin 4) : Y fArg (flipAt n ω) = Y fArg ω := by
  have : ∀ M, S fArg M (flipAt n ω) = S fArg M ω := by
    intro M
    simp only [S, X]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : i = n
    · subst h; simp only [flipAt, ↓reduceIte]
      generalize ω i = k; fin_cases k <;> simp [fArg, swapK]
    · simp [flipAt, h]
  simp only [Y, this]

end LockedPhase
