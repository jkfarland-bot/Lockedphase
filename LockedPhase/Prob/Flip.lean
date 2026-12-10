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

/-- An involution of `Fin 4` together with a sign that it reverses. -/
structure FlipData where
  sw : Fin 4 → Fin 4
  e : Fin 4 → ℝ
  sw_sw : ∀ k, sw (sw k) = k
  e_sw : ∀ k, e (sw k) = -e k
  e_sq : ∀ k, e k ^ 2 ≤ 1
  e_sum : ∑ k, e k = 0

/-- Exchange `0` and `2` in `Fin 4` (`z = 1 ↔ z = -1`). -/
def swapK (k : Fin 4) : Fin 4 := ![2, 1, 0, 3] k

/-- The sign `ε(z)`: `1` at `z = 1`, `-1` at `z = -1`, `0` at `z = ±i`. -/
def eps (k : Fin 4) : ℝ := ![1, 0, -1, 0] k

/-- The real flip `z = 1 ↔ z = -1`, with the sign `ε`. -/
def flipR : FlipData where
  sw := swapK
  e := eps
  sw_sw := fun k => by fin_cases k <;> rfl
  e_sw := fun k => by fin_cases k <;> simp [eps, swapK]
  e_sq := fun k => by fin_cases k <;> simp [eps]
  e_sum := by simp [eps, Fin.sum_univ_four]

/-- Exchange `1` and `3` in `Fin 4` (`z = i ↔ z = -i`, complex conjugation). -/
def swapC (k : Fin 4) : Fin 4 := ![0, 3, 2, 1] k

/-- The sign `1` at `z = i`, `-1` at `z = -i`, `0` at `z = ±1`. -/
def epsC (k : Fin 4) : ℝ := ![0, 1, 0, -1] k

/-- Complex conjugation `z = i ↔ z = -i`, with its sign. -/
def flipC : FlipData where
  sw := swapC
  e := epsC
  sw_sw := fun k => by fin_cases k <;> rfl
  e_sw := fun k => by fin_cases k <;> simp [epsC, swapC]
  e_sq := fun k => by fin_cases k <;> simp [epsC]
  e_sum := by simp [epsC, Fin.sum_univ_four]

lemma eps_sq_le (k : Fin 4) : eps k ^ 2 ≤ 1 := flipR.e_sq k

/-- The flip at coordinate `n`. -/
def flipAt (F : FlipData) (n : ℕ) (ω : ℕ → Fin 4) : ℕ → Fin 4 :=
  fun i => if i = n then F.sw (ω i) else ω i

lemma flipAt_flipAt (F : FlipData) (n : ℕ) (ω : ℕ → Fin 4) : flipAt F n (flipAt F n ω) = ω := by
  funext i; by_cases h : i = n <;> simp [flipAt, h, F.sw_sw]

lemma measurable_flipAt (F : FlipData) (n : ℕ) : Measurable (flipAt F n) := by
  refine Measurable.of_eval (fun i => ?_)
  by_cases h : i = n
  · have : (fun ω : ℕ → Fin 4 => flipAt F n ω i) = fun ω => F.sw (ω i) := by
      funext ω; simp [flipAt, h]
    rw [this]; exact (measurable_of_finite F.sw).comp (measurable_pi_apply i)
  · have : (fun ω : ℕ → Fin 4 => flipAt F n ω i) = fun ω => ω i := by
      funext ω; simp [flipAt, h]
    rw [this]; exact measurable_pi_apply i

/-- The flip as a measurable equivalence. -/
def flipEquiv (F : FlipData) (n : ℕ) : (ℕ → Fin 4) ≃ᵐ (ℕ → Fin 4) where
  toFun := flipAt F n
  invFun := flipAt F n
  left_inv := flipAt_flipAt F n
  right_inv := flipAt_flipAt F n
  measurable_toFun := measurable_flipAt F n
  measurable_invFun := measurable_flipAt F n

lemma unif4_map_sw (F : FlipData) : unif4.map F.sw = unif4 := by
  refine Measure.ext_of_singleton (fun a => ?_)
  rw [Measure.map_apply (measurable_of_finite F.sw) MeasurableSet.of_discrete]
  have : F.sw ⁻¹' {a} = {F.sw a} := by
    ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h; rw [← h, F.sw_sw]
    · intro h; rw [h, F.sw_sw]
  rw [this, unif4_singleton, unif4_singleton]

lemma measurePreserving_flipAt (F : FlipData) (n : ℕ) : MeasurePreserving (flipAt F n) P P := by
  refine ⟨measurable_flipAt F n, ?_⟩
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => unif4)
    (f := fun i => if i = n then F.sw else id) (fun i => by
      by_cases h : i = n
      · simp only [h, ↓reduceIte]; exact measurable_of_finite F.sw
      · simp only [h, ↓reduceIte]; exact measurable_id)
  have e : (fun (x : ℕ → Fin 4) (i : ℕ) => (if i = n then F.sw else id) (x i)) = flipAt F n := by
    funext x i; by_cases h : i = n <;> simp [flipAt, h]
  rw [e] at h
  unfold P
  rw [h]
  congr 1
  funext i
  by_cases h : i = n
  · simp only [h, ↓reduceIte]; exact unif4_map_sw F
  · simp only [h, ↓reduceIte]; exact Measure.map_id

/-- If `G` is unchanged by the flip at `n`, then `E[G · e(ω n)] = 0`. -/
lemma integral_mul_e_eq_zero (F : FlipData) (n : ℕ) (G : (ℕ → Fin 4) → ℝ)
    (hinv : ∀ ω, G (flipAt F n ω) = G ω) :
    ∫ ω, G ω * F.e (ω n) ∂P = 0 := by
  have h := (measurePreserving_flipAt F n).integral_comp' (f := flipEquiv F n)
    (fun ω => G ω * F.e (ω n))
  have e : ∀ ω, G (flipEquiv F n ω) * F.e (flipEquiv F n ω n) = -(G ω * F.e (ω n)) := by
    intro ω
    show G (flipAt F n ω) * F.e (flipAt F n ω n) = _
    rw [hinv]; simp [flipAt, F.e_sw]
  simp_rw [e, integral_neg] at h
  linarith

/-- The argument series does not see the flip. -/
lemma Y_fArg_flipAt (n : ℕ) (ω : ℕ → Fin 4) : Y fArg (flipAt flipR n ω) = Y fArg ω := by
  have : ∀ M, S fArg M (flipAt flipR n ω) = S fArg M ω := by
    intro M
    simp only [S, X]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : i = n
    · subst h; simp only [flipAt, ↓reduceIte]
      generalize ω i = k; fin_cases k <;> simp [fArg, flipR, swapK]
    · simp [flipAt, h]
  simp only [Y, this]

end LockedPhase
