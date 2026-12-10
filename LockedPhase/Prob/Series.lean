module

public import LockedPhase.Prob.Space

@[expose] public section

/-!
# Almost sure convergence of the model series

For `f n : Fin 4 → ℝ` with mean zero and `∑_n ∑_k f n k ^ 2 < ∞`, the partial sums
`S f N ω = ∑_{n ≤ N} f n (ω n)` converge for almost every `ω`. The partial sums form a martingale for
the filtration of the first coordinates, bounded in `L²`, and Doob's theorem applies.
-/

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace LockedPhase

/-- The coordinate maps are independent under `P`. -/
lemma iIndepFun_coord : iIndepFun (fun n (ω : ℕ → Fin 4) => ω n) P := by
  have := iIndepFun_infinitePi (P := fun _ : ℕ => unif4) (X := fun _ => (id : Fin 4 → Fin 4))
    (fun _ => measurable_id)
  exact this

/-- Functions of disjoint finite sets of coordinates are independent. -/
lemma indep_of_disjoint (A B : Finset ℕ) (hAB : Disjoint A B) (g : (A → Fin 4) → ℝ)
    (h : (B → Fin 4) → ℝ) :
    IndepFun (fun ω => g (fun i : A => ω i)) (fun ω => h (fun i : B => ω i)) P := by
  have := iIndepFun_coord.indepFun_finset A B hAB (fun i => measurable_pi_apply i)
  exact this.comp (measurable_of_finite g) (measurable_of_finite h)

lemma S_eq (f : ℕ → Fin 4 → ℝ) (N : ℕ) (ω : ℕ → Fin 4) :
    S f N ω = (fun x : (Finset.range (N + 1)) → Fin 4 => ∑ i : Finset.range (N + 1), f i.1 (x i))
      (fun i : Finset.range (N + 1) => ω i) := by
  simp only [S, X]
  exact (Finset.sum_coe_sort (Finset.range (N + 1)) (fun i => f i (ω i))).symm

lemma X_eq (f : ℕ → Fin 4 → ℝ) (n : ℕ) (ω : ℕ → Fin 4) :
    X f n ω = (fun x : ({n} : Finset ℕ) → Fin 4 => f n (x ⟨n, by simp⟩))
      (fun i : ({n} : Finset ℕ) => ω i) := rfl

lemma measurable_S (f : ℕ → Fin 4 → ℝ) (N : ℕ) : Measurable (S f N) := by
  unfold S; exact Finset.measurable_sum _ (fun n _ => measurable_X f n)

lemma abs_X_le (f : ℕ → Fin 4 → ℝ) (n : ℕ) (ω : ℕ → Fin 4) :
    |X f n ω| ≤ ∑ k, |f n k| :=
  Finset.single_le_sum (f := fun k => |f n k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

lemma integrable_X (f : ℕ → Fin 4 → ℝ) (n : ℕ) : Integrable (X f n) P :=
  Integrable.of_bound (measurable_X f n).aestronglyMeasurable _
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_X_le f n ω)

lemma memLp_X (f : ℕ → Fin 4 → ℝ) (n : ℕ) (p : ENNReal) : MemLp (X f n) p P :=
  MemLp.of_bound (measurable_X f n).aestronglyMeasurable _
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_X_le f n ω)

lemma memLp_S (f : ℕ → Fin 4 → ℝ) (N : ℕ) (p : ENNReal) : MemLp (S f N) p P := by
  unfold S
  have := memLp_finsetSum' (Finset.range (N + 1)) (fun n _ => memLp_X f n p)
  convert this using 1
  funext ω; simp [Finset.sum_apply]

lemma integrable_S (f : ℕ → Fin 4 → ℝ) (N : ℕ) : Integrable (S f N) P :=
  memLp_one_iff_integrable.mp (memLp_S f N 1)

lemma integral_X_zero (f : ℕ → Fin 4 → ℝ) (hmean : ∀ n, ∑ k, f n k = 0) (n : ℕ) :
    ∫ ω, X f n ω ∂P = 0 := by
  rw [integral_X, hmean]; simp

/-- The second moment of a partial sum is the sum of the second moments. -/
lemma integral_S_sq (f : ℕ → Fin 4 → ℝ) (hmean : ∀ n, ∑ k, f n k = 0) (N : ℕ) :
    ∫ ω, S f N ω ^ 2 ∂P = ∑ n ∈ Finset.range (N + 1), (1 / 4) * ∑ k, f n k ^ 2 := by
  induction N with
  | zero =>
    simp only [S, zero_add, Finset.range_one, Finset.sum_singleton]
    have := integral_X (fun n k => f n k ^ 2) 0
    simpa [X] using this
  | succ N ih =>
    have hsplit : ∀ ω, S f (N + 1) ω = S f N ω + X f (N + 1) ω := by
      intro ω; simp only [S]; rw [Finset.sum_range_succ]
    have hind : IndepFun (S f N) (X f (N + 1)) P := by
      have := indep_of_disjoint (Finset.range (N + 1)) {N + 1} (by simp)
        (fun x : (Finset.range (N + 1)) → Fin 4 => ∑ i : Finset.range (N + 1), f i.1 (x i))
        (fun x : ({N + 1} : Finset ℕ) → Fin 4 => f (N + 1) (x ⟨N + 1, by simp⟩))
      convert this using 1
      all_goals first | rfl | (funext ω; exact S_eq f N ω)
    have hcross : ∫ ω, S f N ω * X f (N + 1) ω ∂P = 0 := by
      rw [hind.integral_fun_mul_eq_mul_integral (measurable_S f N).aestronglyMeasurable
        (measurable_X f (N + 1)).aestronglyMeasurable, integral_X_zero f hmean, mul_zero]
    have h2 : ∫ ω, X f (N + 1) ω ^ 2 ∂P = (1 / 4) * ∑ k, f (N + 1) k ^ 2 := by
      have := integral_X (fun n k => f n k ^ 2) (N + 1)
      simpa [X] using this
    have hexp : ∀ ω, S f (N + 1) ω ^ 2 =
        S f N ω ^ 2 + 2 * (S f N ω * X f (N + 1) ω) + X f (N + 1) ω ^ 2 := by
      intro ω; rw [hsplit]; ring
    simp_rw [hexp]
    have i1 : Integrable (fun ω => S f N ω ^ 2) P := (memLp_S f N 2).integrable_sq
    have i2 : Integrable (fun ω => 2 * (S f N ω * X f (N + 1) ω)) P :=
      ((memLp_S f N 2).integrable_mul (memLp_X f (N + 1) 2)).const_mul 2
    have i3 : Integrable (fun ω => X f (N + 1) ω ^ 2) P := (memLp_X f (N + 1) 2).integrable_sq
    rw [integral_add (f := fun ω => S f N ω ^ 2 + 2 * (S f N ω * X f (N + 1) ω))
      (g := fun ω => X f (N + 1) ω ^ 2) (i1.add i2) i3,
      integral_add (f := fun ω => S f N ω ^ 2) (g := fun ω => 2 * (S f N ω * X f (N + 1) ω)) i1 i2, integral_const_mul, hcross, ih, h2,
      Finset.sum_range_succ (n := N + 1)]
    ring


/-- The filtration of the first coordinates. -/
abbrev F : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin 4)) :=
  Filtration.piLE (X := fun _ : ℕ => Fin 4)

lemma stronglyAdapted_S (f : ℕ → Fin 4 → ℝ) : StronglyAdapted F (S f) := by
  intro N
  rw [show (F N) = MeasurableSpace.pi.comap (Preorder.frestrictLe N) from
    Filtration.piLE_eq_comap_frestrictLe N]
  have hg : S f N = (fun x : (Finset.Iic N) → Fin 4 =>
      ∑ i : Finset.Iic N, f i.1 (x i)) ∘ Preorder.frestrictLe N := by
    funext ω
    simp only [S, X, Function.comp, Preorder.frestrictLe_apply]
    rw [Finset.sum_coe_sort (Finset.Iic N) (fun i => f i (ω i))]
    congr 1
    ext n; simp
  rw [hg]
  exact ((measurable_of_finite _).comp (comap_measurable _)).stronglyMeasurable

lemma setIntegral_X_zero (f : ℕ → Fin 4 → ℝ) (hmean : ∀ n, ∑ k, f n k = 0) (i : ℕ)
    (s : Set (ℕ → Fin 4)) (hs : MeasurableSet[F i] s) :
    ∫ ω in s, X f (i + 1) ω ∂P = 0 := by
  rw [show (F i) = MeasurableSpace.pi.comap (Preorder.frestrictLe i) from
    Filtration.piLE_eq_comap_frestrictLe i] at hs
  obtain ⟨t, -, rfl⟩ := hs
  have hind := indep_of_disjoint (Finset.Iic i) {i + 1} (by simp)
    (t.indicator (fun _ => (1 : ℝ)))
    (fun x : ({i + 1} : Finset ℕ) → Fin 4 => f (i + 1) (x ⟨i + 1, by simp⟩))
  have hmeas : MeasurableSet (Preorder.frestrictLe i ⁻¹' t : Set (ℕ → Fin 4)) :=
    (measurable_of_finite (fun x : (Finset.Iic i) → Fin 4 => x)).comp
      (Preorder.measurable_frestrictLe i) (MeasurableSet.of_discrete)
  rw [← integral_indicator hmeas]
  have heq : (Preorder.frestrictLe i ⁻¹' t).indicator (X f (i + 1)) =
      fun ω => t.indicator (fun _ => (1 : ℝ)) (fun j : Finset.Iic i => ω j) *
        f (i + 1) ((fun j : ({i + 1} : Finset ℕ) => ω j) ⟨i + 1, by simp⟩) := by
    funext ω
    by_cases h : Preorder.frestrictLe i ω ∈ t
    · have h' : (fun j : Finset.Iic i => ω j) ∈ t := h
      simp [Set.indicator, h, h', X]
    · have h' : (fun j : Finset.Iic i => ω j) ∉ t := h
      simp [Set.indicator, h, h']
  rw [heq, hind.integral_fun_mul_eq_mul_integral
    ((measurable_of_finite (t.indicator fun _ => (1 : ℝ))).comp
      (Measurable.of_eval (fun j : Finset.Iic i => measurable_pi_apply (j : ℕ)))).aestronglyMeasurable
    (measurable_X f (i + 1)).aestronglyMeasurable]
  have := integral_X_zero f hmean (i + 1)
  simp only [X] at this
  rw [this, mul_zero]

lemma martingale_S (f : ℕ → Fin 4 → ℝ) (hmean : ∀ n, ∑ k, f n k = 0) :
    Martingale (S f) F P := by
  refine martingale_of_setIntegral_eq_succ (stronglyAdapted_S f) (integrable_S f) ?_
  intro i s hs
  have hsplit : S f (i + 1) = fun ω => S f i ω + X f (i + 1) ω := by
    funext ω; simp only [S]; rw [Finset.sum_range_succ]
  rw [hsplit, integral_add (integrable_S f i).integrableOn (integrable_X f (i + 1)).integrableOn,
    setIntegral_X_zero f hmean i s hs, add_zero]

/-- The model series converges almost surely. -/
theorem ae_tendsto_S (f : ℕ → Fin 4 → ℝ) (hmean : ∀ n, ∑ k, f n k = 0)
    (hsq : Summable (fun n => ∑ k, f n k ^ 2)) :
    ∀ᵐ ω ∂P, ∃ c, Tendsto (fun N => S f N ω) atTop (𝓝 c) := by
  set C : ℝ := ∑' n, (1 / 4) * ∑ k, f n k ^ 2
  have hC : ∀ N, ∫ ω, S f N ω ^ 2 ∂P ≤ C := by
    intro N
    rw [integral_S_sq f hmean N]
    exact (hsq.mul_left (1 / 4)).sum_le_tsum _ (fun n _ => by positivity)
  have hC0 : 0 ≤ 1 + C := by
    have := hC 0; have : 0 ≤ ∫ ω, S f 0 ω ^ 2 ∂P := integral_nonneg (fun _ => sq_nonneg _)
    linarith
  refine (martingale_S f hmean).submartingale.exists_ae_tendsto_of_bdd (R := ⟨1 + C, hC0⟩) ?_
  intro N
  rw [eLpNorm_one_eq_lintegral_enorm]
  have hle : ∀ ω, ‖S f N ω‖ₑ ≤ ENNReal.ofReal (1 + S f N ω ^ 2) := by
    intro ω
    rw [Real.enorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [abs_nonneg (S f N ω), sq_abs (S f N ω)]
  refine le_trans ?_ (ENNReal.ofReal_eq_coe_nnreal hC0).le
  calc ∫⁻ ω, ‖S f N ω‖ₑ ∂P ≤ ∫⁻ ω, ENNReal.ofReal (1 + S f N ω ^ 2) ∂P := lintegral_mono hle
    _ = ENNReal.ofReal (∫ ω, (1 + S f N ω ^ 2) ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact (integrable_const 1).add (memLp_S f N 2).integrable_sq
        · exact Eventually.of_forall (fun ω => by positivity)
    _ ≤ ENNReal.ofReal (1 + C) := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_add (integrable_const 1) (memLp_S f N 2).integrable_sq]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        linarith [hC N]
  exact (measurable_S f N).aestronglyMeasurable

end LockedPhase
