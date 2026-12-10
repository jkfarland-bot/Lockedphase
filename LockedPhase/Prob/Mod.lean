module

public import LockedPhase.Prob.Flip

@[expose] public section

/-!
# The modulus model

At the odd prime `q = oddP n`, with `x = 1/q`, the factor `|1 - z/q|^{-2}` contributes
`ℓ = -2 log(1 - x), -log(1 + x²), -2 log(1 + x), -log(1 + x²)` to `log |L|²` at
`z = 1, i, -1, -i`. Write `mM n` for the mean of `ℓ n`, `fM = ℓ - mM` (mean zero), and
`ℓ n k - ℓ n 1 = u n · ρ k + w n · ε k` with `|u n| ≤ 3 x²` and `|w n| ≤ 3 x`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

noncomputable section

namespace LockedPhase

/-- `x = 1 / q`. -/
def xP (n : ℕ) : ℝ := 1 / rP n

lemma xP_pos (n : ℕ) : 0 < xP n := by unfold xP; have := rP_pos n; positivity

lemma xP_le (n : ℕ) : xP n ≤ 1 / 3 := by
  unfold xP; have := rP_ge n
  apply one_div_le_one_div_of_le (by norm_num); have : (0 : ℝ) ≤ n := by positivity
  linarith

/-- The contribution of the odd prime `oddP n` to `log |L|²`, at `z = i^k`. -/
def ell (n : ℕ) (k : Fin 4) : ℝ :=
  ![-((2 : ℕ) : ℝ) * log (1 - xP n), -log (1 + xP n ^ 2), -((2 : ℕ) : ℝ) * log (1 + xP n),
    -log (1 + xP n ^ 2)] k

/-- The mean of `ell n`. -/
def mM (n : ℕ) : ℝ := (1 / ((4 : ℕ) : ℝ)) * ∑ k, ell n k

/-- The centred coordinate. -/
def fM (n : ℕ) (k : Fin 4) : ℝ := ell n k - mM n

/-- `u n = (ℓ(1) + ℓ(-1))/2 - ℓ(i)`. -/
def uM (n : ℕ) : ℝ := (ell n 0 + ell n 2) / 2 - ell n 1

/-- `w n = (ℓ(1) - ℓ(-1))/2`. -/
def wM (n : ℕ) : ℝ := (ell n 0 - ell n 2) / 2

/-- `ρ = 1, 0, 1, 0`. -/
def rho (k : Fin 4) : ℝ := ![1, 0, 1, 0] k

lemma ell_sub (n : ℕ) (k : Fin 4) : ell n k - ell n 1 = uM n * rho k + wM n * eps k := by
  fin_cases k <;> simp [ell, uM, wM, rho, eps] <;> try ring

lemma fM_mean (n : ℕ) : ∑ k, fM n k = 0 := by
  simp only [fM, Finset.sum_sub_distrib, mM]; simp

-- elementary bounds on logarithms
lemma abs_log_one_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : |log (1 - x)| ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have hle : log (1 - x) ≤ 0 := log_nonpos hpos.le (by linarith)
  rw [abs_of_nonpos hle]
  have := log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [log_inv] at this
  have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]; nlinarith
  linarith

lemma abs_log_one_add_le {x : ℝ} (h0 : 0 ≤ x) : |log (1 + x)| ≤ x := by
  rw [abs_of_nonneg (log_nonneg (by linarith))]
  have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x); linarith

lemma abs_ell_le (n : ℕ) (k : Fin 4) : |ell n k| ≤ 4 * xP n := by
  have h0 := (xP_pos n).le; have h1 := xP_le n
  have hx2 : xP n ^ 2 ≤ xP n := by nlinarith
  have a := abs_log_one_sub_le h0 (by linarith)
  have b := abs_log_one_add_le h0
  have c := abs_log_one_add_le (sq_nonneg (xP n))
  fin_cases k <;> simp only [ell] <;> simp [abs_neg, abs_mul] <;> linarith

lemma abs_wM_le (n : ℕ) : |wM n| ≤ 4 * xP n := by
  unfold wM
  have := abs_ell_le n 0; have := abs_ell_le n 2
  rw [abs_div, abs_two]
  have := abs_sub (ell n 0) (ell n 2)
  linarith

lemma abs_uM_le (n : ℕ) : |uM n| ≤ 3 * xP n ^ 2 := by
  have h0 := (xP_pos n).le; have h1 := xP_le n
  have e : uM n = -log (1 - xP n ^ 2) + log (1 + xP n ^ 2) := by
    simp only [uM, ell, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hp : 0 < 1 - xP n := by linarith
    have hq : 0 < 1 + xP n := by linarith
    rw [show 1 - xP n ^ 2 = (1 - xP n) * (1 + xP n) by ring, log_mul hp.ne' hq.ne']
    ring
  rw [e]
  have a := abs_log_one_sub_le (sq_nonneg (xP n)) (by nlinarith)
  have b := abs_log_one_add_le (sq_nonneg (xP n))
  calc |-log (1 - xP n ^ 2) + log (1 + xP n ^ 2)|
      ≤ |log (1 - xP n ^ 2)| + |log (1 + xP n ^ 2)| := by
        rw [← abs_neg (log (1 - xP n ^ 2))]; exact abs_add_le _ _
    _ ≤ 3 * xP n ^ 2 := by linarith

lemma abs_mM_le (n : ℕ) : |mM n| ≤ 3 * xP n ^ 2 := by
  have h0 := (xP_pos n).le; have h1 := xP_le n
  have e : mM n = -(1 / 2) * log (1 - xP n ^ 2) - (1 / 2) * log (1 + xP n ^ 2) := by
    simp only [mM, ell, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hp : 0 < 1 - xP n := by linarith
    have hq : 0 < 1 + xP n := by linarith
    rw [show 1 - xP n ^ 2 = (1 - xP n) * (1 + xP n) by ring, log_mul hp.ne' hq.ne']
    ring
  rw [e]
  have a := abs_log_one_sub_le (sq_nonneg (xP n)) (by nlinarith)
  have b := abs_log_one_add_le (sq_nonneg (xP n))
  calc |-(1 / 2) * log (1 - xP n ^ 2) - (1 / 2) * log (1 + xP n ^ 2)|
      ≤ (1 / 2) * |log (1 - xP n ^ 2)| + (1 / 2) * |log (1 + xP n ^ 2)| := by
        have := abs_sub (-(1 / 2) * log (1 - xP n ^ 2)) ((1 / 2) * log (1 + xP n ^ 2))
        rw [abs_mul, abs_mul] at this; norm_num at this ⊢; linarith
    _ ≤ 3 * xP n ^ 2 := by nlinarith

lemma summable_xP_sq : Summable (fun n => xP n ^ 2) := by
  have := summable_rP
  convert this using 1; funext n; simp [xP]

end LockedPhase
