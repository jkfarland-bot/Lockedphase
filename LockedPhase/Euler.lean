module

public import LockedPhase.Local

@[expose] public section

/-!
# Euler products over the odd primes

`zetaN N s` and `hasProd_zetaN` are copied, with their proofs, from the author's
FixedOrderFactor-lean (https://github.com/jkfarland-bot/FixedOrderFactor-lean, Apache-2.0), as
reused in LocalModel.
-/

open Real Filter Topology

noncomputable section

namespace LockedPhase

/-- `n` is divisible by no prime of `N`. -/
def PrimeTo (N : Finset Nat.Primes) (n : ℕ) : Prop := ∀ q ∈ N, ¬ (q : ℕ) ∣ n

instance instDecidablePrimeTo (N : Finset Nat.Primes) : DecidablePred (PrimeTo N) :=
  fun n => inferInstanceAs (Decidable (∀ q ∈ N, ¬ (q : ℕ) ∣ n))

/-- `ζ(s)` with the Euler factors at the primes of `N` removed, as a series over `n ≥ 1`. -/
def zetaN (N : Finset Nat.Primes) (s : ℕ) : ℝ :=
  ∑' n : ℕ, if 0 < n ∧ PrimeTo N n then 1 / (n : ℝ) ^ s else 0

lemma primeTo_one (N : Finset Nat.Primes) : PrimeTo N 1 := by
  intro q _ h; exact q.prop.one_lt.ne' (Nat.dvd_one.mp h)

lemma primeTo_mul_iff (N : Finset Nat.Primes) (m n : ℕ) :
    PrimeTo N (m * n) ↔ PrimeTo N m ∧ PrimeTo N n := by
  unfold PrimeTo
  constructor
  · intro h; exact ⟨fun q hq hm => h q hq (hm.mul_right n), fun q hq hn => h q hq (hn.mul_left m)⟩
  · rintro ⟨hm, hn⟩ q hq hmn
    rcases (Nat.Prime.dvd_mul q.prop).mp hmn with h | h
    exacts [hm q hq h, hn q hq h]

/-- The completely multiplicative function `n ↦ 1_{PrimeTo N}(n) n⁻ˢ`. -/
def fN (N : Finset Nat.Primes) (s : ℕ) (hs : s ≠ 0) : ℕ →*₀ ℝ where
  toFun n := if PrimeTo N n then 1 / (n : ℝ) ^ s else 0
  map_zero' := by simp [hs]
  map_one' := by simp [primeTo_one]
  map_mul' m n := by
    simp only [primeTo_mul_iff, Nat.cast_mul, mul_pow]
    by_cases hm : PrimeTo N m <;> by_cases hn : PrimeTo N n <;> simp [hm, hn, one_div, mul_comm]

lemma fN_apply (N : Finset Nat.Primes) {s : ℕ} (hs : s ≠ 0) (n : ℕ) :
    fN N s hs n = if 0 < n ∧ PrimeTo N n then 1 / (n : ℝ) ^ s else 0 := by
  show (if PrimeTo N n then 1 / (n : ℝ) ^ s else 0) = _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hs]
  · simp [hn]

lemma summable_fN (N : Finset Nat.Primes) {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun n => ‖fN N s (by omega) n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < s))
  rw [fN_apply]; split_ifs <;> simp

lemma zetaN_eq_tsum_fN (N : Finset Nat.Primes) {s : ℕ} (hs : s ≠ 0) :
    zetaN N s = ∑' n, fN N s hs n := by
  simp only [zetaN, fN_apply]

/-- Euler product for `zetaN`, over the primes outside `N`. -/
theorem hasProd_zetaN (N : Finset Nat.Primes) {s : ℕ} (hs : 2 ≤ s) :
    HasProd (fun q : {q : Nat.Primes // q ∉ N} => (1 - (1 / (q : ℝ)) ^ s)⁻¹) (zetaN N s) := by
  have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd (summable_fN N hs)
  rw [← zetaN_eq_tsum_fN] at h
  have hsupp : Function.mulSupport (fun p : Nat.Primes => (1 - fN N s (by omega) p)⁻¹) ⊆
      {q | q ∉ N} := by
    intro q hq
    simp only [Set.mem_ofPred_eq]
    intro hqN
    apply hq
    show (1 - (if PrimeTo N q then 1 / ((q : ℕ) : ℝ) ^ s else 0))⁻¹ = 1
    have hn : ¬ PrimeTo N q := fun h => h q hqN dvd_rfl
    simp [hn]
  have h2 : HasProd (fun q : {q : Nat.Primes // q ∉ N} => (1 - fN N s (by omega) q.1)⁻¹)
      (zetaN N s) := (hasProd_subtype_iff_of_mulSupport_subset hsupp).mpr h
  convert h2 using 1
  funext q
  show _ = (1 - (if PrimeTo N q.1 then 1 / ((q.1 : ℕ) : ℝ) ^ s else 0))⁻¹
  have hp : PrimeTo N q.1 := by
    intro p hp hdvd
    have := (Nat.prime_dvd_prime_iff_eq p.prop q.1.prop).mp hdvd
    exact q.2 (by rwa [← Subtype.ext this])
  simp [hp, one_div, inv_pow]

lemma summable_zetaN_terms (N : Finset Nat.Primes) {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun n : ℕ => if 0 < n ∧ PrimeTo N n then 1 / (n : ℝ) ^ s else 0) := by
  exact (summable_fN N hs).of_norm.congr (fun n => fN_apply N _ n)

lemma one_le_zetaN (N : Finset Nat.Primes) {s : ℕ} (hs : 2 ≤ s) : 1 ≤ zetaN N s := by
  have h := (summable_zetaN_terms N hs).le_tsum 1 (fun n _ => by split_ifs <;> positivity)
  simpa [primeTo_one, zetaN] using h

lemma zetaN_pos (N : Finset Nat.Primes) {s : ℕ} (hs : 2 ≤ s) : 0 < zetaN N s :=
  lt_of_lt_of_le one_pos (one_le_zetaN N hs)

lemma inv_q_pos (q : Nat.Primes) : 0 < 1 / (q : ℝ) := by
  have := q.prop.pos; positivity

lemma inv_q_lt_one (q : Nat.Primes) : 1 / (q : ℝ) < 1 := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast q.prop.two_le
  rw [div_lt_one (by linarith)]; linarith

lemma pow_inv_q_lt_one (q : Nat.Primes) {s : ℕ} (hs : s ≠ 0) : (1 / (q : ℝ)) ^ s < 1 :=
  pow_lt_one₀ (inv_q_pos q).le (inv_q_lt_one q) hs

/-- Euler product for `zetaN`, over all primes, with the factors at `N` equal to `1`. -/
theorem zetaN_eq_mul_prod (N : Finset Nat.Primes) {s : ℕ} (hs : 2 ≤ s) :
    zetaN ∅ s = (∏ q ∈ N, (1 - (1 / (q : ℝ)) ^ s)⁻¹) * zetaN N s := by
  set g : Nat.Primes → ℝ := fun q => (1 - (1 / (q : ℝ)) ^ s)⁻¹
  have hall : HasProd g (zetaN ∅ s) := by
    have h := hasProd_zetaN ∅ hs
    have hsupp : Function.mulSupport g ⊆ {q | q ∉ (∅ : Finset Nat.Primes)} := by
      intro q _; simp
    exact (hasProd_subtype_iff_of_mulSupport_subset hsupp).mp h
  have hN : HasProd (g ∘ (↑) : (↑(N : Set Nat.Primes) : Type) → ℝ) (∏ q ∈ N, g q) := by
    have := hasProd_fintype (g ∘ ((↑) : (↑(N : Set Nat.Primes) : Type) → Nat.Primes))
    convert this using 1
    exact (Finset.prod_coe_sort N g).symm.trans (by rfl)
  have hc : HasProd (g ∘ (↑) : (↑((N : Set Nat.Primes)ᶜ) : Type) → ℝ) (zetaN N s) :=
    hasProd_zetaN N hs
  exact hall.unique (hN.mul_isCompl isCompl_compl hc)

lemma zetaN_empty_eq {s : ℕ} (hs : s ≠ 0) : zetaN ∅ s = ∑' n : ℕ, 1 / (n : ℝ) ^ s := by
  unfold zetaN
  congr 1; funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_pow hs]
  · simp [hn, PrimeTo]

lemma zetaN_empty_two : zetaN ∅ 2 = π ^ 2 / 6 := by
  rw [zetaN_empty_eq (by norm_num)]; exact hasSum_zeta_two.tsum_eq

lemma zetaN_empty_four : zetaN ∅ 4 = π ^ 4 / 90 := by
  rw [zetaN_empty_eq (by norm_num)]; exact hasSum_zeta_four.tsum_eq

lemma zetaN_two_eq {s : ℕ} (hs : 2 ≤ s) : zetaN {two} s = zetaN ∅ s * (1 - (1 / 2) ^ s) := by
  have h := zetaN_eq_mul_prod {two} hs
  rw [Finset.prod_singleton] at h
  have h2 : ((two : Nat.Primes) : ℝ) = 2 := by simp [two]
  rw [h2] at h
  have hne : (1 - (1 / 2 : ℝ) ^ s) ≠ 0 := by
    have : (1 / 2 : ℝ) ^ s < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  rw [h]; field_simp

/-- `∑_{n odd} n⁻² = π²/8`. -/
lemma zetaN_two_two : zetaN {two} 2 = π ^ 2 / 8 := by
  rw [zetaN_two_eq le_rfl, zetaN_empty_two]; ring

/-- `∑_{n odd} n⁻⁴ = π⁴/96`. -/
lemma zetaN_two_four : zetaN {two} 4 = π ^ 4 / 96 := by
  rw [zetaN_two_eq (by norm_num), zetaN_empty_four]; ring

end LockedPhase
