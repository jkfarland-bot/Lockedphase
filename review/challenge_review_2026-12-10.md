# Independent review of the version 1.1 statements (LockedPhase)

Commit reviewed: 7580c1a1fbeb9717045c68036c46804f76b7ea31 (branch v1.1-dev). Toolchain Lean 4.35, Mathlib v4.35.0.
Reviewer: an independent instance with no part in writing the development. Date: 10 December 2026.

Scope: the ten statements added in version 1.1 (`model_converges`, `arg_tail_pos`, `arg_tail_ratio_tendsto`,
`arg_pin_tendsto`, `pinned_value`, `deep_crossing_class_number`, `large_L_phase`, `small_L_phase`,
`arg_tail_ratio_pow_tendsto`, `one_sided_crossing`) and the sixteen definitions they use (`unif4` with its instance,
`P`, `X`, `S`, `Y`, `oddP`, `rP`, `fArg`, `xP`, `ell`, `mM`, `fM`, `logL2`, `logL2i`, `thetaM`). The 35 statements of
version 1.0 were checked for regressions only.

## Summary

- Counts: 2 REQUIRED, 7 SUGGESTED, 0 errors in the Lean statements or proofs.
- Comparator: "Your solution is okay!" (Lean kernel, nanoda and con-ron all accept; 45 theorems, no regressions).
- Axioms of all ten: propext, Classical.choice, Quot.sound only. No sorry, admit, native_decide, axiom, unsafe or
  implemented_by outside Challenge.lean (Challenge.lean has the expected 45 sorries, one per statement).
- The ten Lean statements say what Theorem B(1) to B(6) say. The only real gap is not in the Lean code but in a
  sentence of the paper about positivity of conditioning events (R1), and the fact that for B(5) that positivity is
  not exposed as a Lean statement (S1).
- No em-dash or en-dash characters in README.md, formalization.yaml, numerics/, LockedPhase/ or the paper source
  (the paper's bibliography uses TeX `--`, which typesets as an en-dash; see S5).
- Numerics reproduce exactly and agree with an independent script.

## REQUIRED

R1. /home/claude/paper/lockedphase_companion_v1_1.tex:553-554. The sentence "Its conditional probabilities are
written as ratios P(A cap B)/P(B), with P(B) > 0 by Theorem B(2)" is false as written for Theorem B(5). Theorem B(2)
(`arg_tail_pos`) gives positivity only of the events {Y fArg >= V}. That covers the denominators of B(3)
(`arg_pin_tendsto`), B(4) (`deep_crossing_class_number`, because {thetaM <= -arctan(1/2) - V} is the same set as
{V <= Y fArg}) and B(6) (`one_sided_crossing`, because {thetaM <= -L} = {Y fArg >= L - arctan(1/2)}, and for k = 0
the denominator is 1). It does not cover the denominators `P {T <= logL2}` and `P {logL2 <= -T}` of `large_L_phase`
and `small_L_phase`. Nothing among the ten exposed statements says those are positive; if they were 0 the ratio
would be 0/0 = 0 in Lean and the statement would be vacuously true. They are in fact positive: the internal lemma
`Growth.measure_pos` (LockedPhase/Prob/Ratio.lean:60) is applied to the modulus coordinates in
LockedPhase/Prob/DMod.lean:149, and my own simulation shows both tails are non-negligible at moderate levels. So
the theorems are true and non-vacuous, but the paper's justification is wrong for B(5). Fix the sentence (say that
for B(5) positivity comes from Theorem 7.4 applied to the modulus coordinates, which is proved in the development
but not among the compared statements) or, better, do S1. The same caveat belongs in the `fidelity.divergences`
sentence "Conditional probabilities are ratios of toReal measures" in formalization.yaml (line about the version 1.1
model) and in README.md's version 1.1 section.

R2. Three placeholders "[REVIEW TO BE RECORDED]" remain and must be replaced by this review before release:
/home/claude/paper/lockedphase_companion_v1_1.tex:582, README.md (last paragraph, "The ten statements of version
1.1 [REVIEW TO BE RECORDED]"), formalization.yaml (review.notes, "... one_sided_crossing) [REVIEW TO BE RECORDED]").
They should say that this report (review/challenge_review_2026-12-10.md) was written by an independent instance
and that the changes it asked for were made.

## SUGGESTED

S1. LockedPhase/Challenge.lean (after line 361). Add two statements, for example
`large_L_tail_pos (T) : 0 < (P {omega | T <= logL2 omega}).toReal` and
`small_L_tail_pos (T) : 0 < (P {omega | logL2 omega <= -T}).toReal`, proved from the existing `Growth.measure_pos`
for `fMs`, `fMn` through the same `measure_congr` rewriting used in Final.lean:75-83 and 98-103, and add them to
comparator.json. This makes B(5) non-vacuity checkable from the statement file and removes the need for R1's
caveat. Alternatively add a one-line remark in the docstrings of `large_L_phase` and `small_L_phase`.

S2. LockedPhase/Challenge.lean:316-318 and 307. `model_converges` is about the centred series `S fM`, whereas
Theorem B(1) says the series of `ell` converges. The step "sum of the means mM is summable" is not exposed, and
`logL2` uses `tsum mM`, which would silently be 0 if it were not summable. I checked by hand that
mM n = -(1/2) log(1 - x^4) with x = 1/oddP n (since the four values of ell sum to -2 log(1-x^2) - 2 log(1+x^2)), which is
O(x^4) and summable, so `logL2` is the model value of log|L|^2 as intended, and `large_L_phase`, `small_L_phase`
do not depend on that constant at all. Still, a statement `Summable mM` (or `model_converges` phrased for
`fun N => log (4/5) + sum_{n<=N} ell n (omega n)`) would let the reader see this without trusting the paper.
`pinned_value` already rules out junk for the constant of `logL2i`.

S3. /home/claude/paper/lockedphase_companion_v1_1.tex:555-558 (Section 9) uses the symbol S ("Given S <= -V") which
is not defined in the paper (the paper's argument is Theta, with S = Theta - c = sum of the s_q). Write
"Given Theta - c <= -V" or define S. Also numerics/README.md (the `large_L_phase` bullet) says "given a large
log|L|^2 at three levels", whereas the script conditions on the centred quantity log|L|^2 minus the sum of means >= T
with T = 0.5, 1.0, 1.5, that is on {Y fM >= T}; say so. Only the large side of B(5) is illustrated numerically
(small values and `one_sided_crossing` are not), which the README does not claim, so this is only a note.

S4. LockedPhase/Challenge.lean:325, 342, 350, 357 (and Prob/Final.lean:26, 68, 91, Prob/DPin.lean, DMod.lean,
Const.lean) label the results "Corollary T'", "Theorem D(i)", "Theorem D(ii)", which are old working names. The paper
calls them Theorem 7.4 / B(2), B(4), B(5). Docstrings are not compared, but a reader of the statement file will
look for D(i) in the paper and not find it.

S5. /home/claude/paper/lockedphase_companion_v1_1.tex:588, 604, 607, 613, 616 (bibliography page ranges `155--169`
etc.) typeset as en-dashes. If the "no en-dash" rule applies to the compiled paper, write the ranges with a plain
hyphen or with "pp. 155 to 169".

S6. /home/claude/paper/lockedphase_companion_v1_1.tex:508-509: "conditional-free Chebyshev and Markov bounds" is
unclear; presumably "Chebyshev and Markov bounds that avoid conditional expectations".

S7. The formalization.yaml alignment entry for `one_sided_crossing` quotes "Theorem B(6): Proposition B''"; fine in
YAML (the doubled quote is an escape), but the `arg_tail_ratio_pow_tendsto` entry is sourced to "Theorem B(2);
Theorem 7.4" and `arg_pin_tendsto` to "Proposition 8.1"; consider also citing Lemma 8.2 for the two B(4), B(5)
entries, since their proofs use it (this affects only the traceability of the table).

## What checked out

1. Challenge vs Solution. `lake comparator` accepts. The 16 definitions in the Model section of Challenge.lean
(lines 259-313) are character-for-character equal to those in LockedPhase/Prob/{Space,Primes,Mod,Arg,Chernoff,
DPin,Final}.lean (I extracted each by regex and compared strings: all 16 identical, including `instProbUnif4`).
Each of the ten Solution proofs (Solution.lean:214-283) is a single `exact` of a development lemma
(`ae_tendsto_S`, `Growth.measure_pos`, `arg_tail_ratio`, `arg_pin`, `logL2i_eq`, `deep_crossing_pins_class_number'`,
`large_L_pins_phase`, `small_L_pins_phase`, `Growth.tendsto_ratio_pow`, `crossing_one_sided`). Challenge and Solution
each have 45 `theorem`s; comparator.json lists 45 distinct names (35 + 10). comparator.json has no definition
targets, as README and yaml say; the definitions are compared through the statements that use them.

2. Faithfulness.
   - `unif4` is (1/4) times counting measure with a proved probability instance, `P` is `Measure.infinitePi`, so
     the model is the product of uniform measures on `Fin 4`, with `k = 0,1,2,3` meaning z = 1, i, -1, -i.
   - `oddP n = Nat.nth Nat.Prime (n+1)`: I proved in Lean `oddP 0 = 3`, `oddP 1 = 5`, `oddP 2 = 7`, `oddP 3 = 11`
     (scratch file in /tmp), so `ω n₀ ≠ 1` in `arg_pin_tendsto` is z_q ≠ i at q = oddP n₀, with n₀ = 0 the prime 3.
   - `fArg n k = (![0,1,0,-1] k) * arctan(1/q)`: values 0, a_q, 0, -a_q at z = 1, i, -1, -i, verified in Lean for
     n = 0. So fArg = -s_q with s_q = -a_q at z = i, as in the paper (Euler factor (1 - conj z/q)^-1 has argument
     -a_q at z = i). `thetaM = -arctan(1/2) - Y fArg` is c + sum s_q, and {thetaM <= c - V} = {V <= Y fArg}: all
     inequality directions in B(2) to B(6) are consistent with the paper (Theta <= c - V is a deep lower crossing;
     `deep_crossing_class_number` uses strict ε < |.|, B(5) uses ε <= |.|, matching the paper's ">" and ">=").
   - `ell` has the values -2 log(1-1/q), -log(1+1/q^2), -2 log(1+1/q), -log(1+1/q^2) at z = 1, i, -1, -i (checked in
     Lean for n = 0, all four k). These are -2 log|1 - conj z/q|, hence the model log|w_q|^2. `logL2` adds
     log(4/5) = log|1 + i/2|^-2, the fixed factor at 2. The centring is exact: sum of the four values over 4 is mM.
   - `Y f` is `limUnder`, 0 where the partial sums diverge. That set is P-null by `model_converges`, and every
     event in the ten statements is measurable, so the junk value changes no probability. It cannot make a
     statement misleading: for events like {V <= Y fArg} with V <= 0 the divergence set is included, still null.
     Conjugation symmetry (Y(conj omega) = -Y omega) holds pointwise including the junk branch.
   - Ratios. The denominators of `arg_tail_ratio_tendsto`, `arg_tail_ratio_pow_tendsto`, `arg_pin_tendsto`,
     `deep_crossing_class_number` and `one_sided_crossing` (k >= 1) are all of the form P{V <= Y fArg} with V real,
     positive by `arg_tail_pos` (for V = L - arctan(1/2) in the last). So these statements are not vacuous. For
     `one_sided_crossing` with k = 0 the statement reads P(Theta >= L) -> 0, which is true and not trivial. Powers
     are on the denominator, so k >= 1 is stronger than k = 1 and there is no x/x^0 degeneracy (for k = 0 in
     `arg_tail_ratio_pow_tendsto` the claim is P(Y >= V + δ) -> 0, still true). The exception is the positivity
     of the B(5) denominators (R1, S1).
   - `pinned_value`: logL2i = log(4/5) + sum of -log(1+x^2); since 4/5 differs from π²/15 = 0.658, a non-summable
     junk 0 would make the statement false, so the proof certifies convergence. Numerically (4/5)∏(1+q^-2)^-1 over
     q < 20000 is 0.65797666 and π²/15 = 0.65797363.
   - Theorem B(2) to (6) in the paper correspond one to one with the Lean names in the Section 9 table.

3. Non-vacuity. My simulation (below) gives P(S <= -0.5) = 0.0553 +- 0.0003 and the ratio P(S <= -0.8)/P(S <= -0.5)
   about 0.045 from the paper's numbers, so the tail ratios are genuinely between 0 and 1 at moderate V, the
   hypotheses (δ > 0, ε > 0, any n₀, any k) are satisfiable, and the conditional probability of z_3 = i is 0.937 at
   V = 0.5. All sets are non-trivial events.

4. Axioms. `#print axioms` for each of the ten: [propext, Classical.choice, Quot.sound]. A scan of LockedPhase/
   for `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by` finds nothing outside Challenge.lean.

5. Comparator. `bash scripts/verify-comparator.sh` printed "Lean default kernel accepts the solution" and "Your
   solution is okay!"; con-ron accepted 53810 declarations and nanoda accepted. `lake build` succeeds (only unused
   simp-argument linter warnings and the expected Challenge sorries).

6. Numerics. `python3 numerics/pinning_check.py` reproduces numerics/pinning_check_out.txt exactly (seeded RNG), and
   the values quoted in numerics/README.md, README.md and paper Section 9 (0.0398, 0.0357, 0.0345; z_3 = i
   probabilities 0.935, 0.9997, 1.0000; 0.252 to 0.200, 0.162, 0.124; 7/136) all match the output. My independent
   plain Monte Carlo (own script, 600000 samples, primes q < 20000, no importance weights) gave P(S <= -0.5) =
   0.0553 +- 0.0003 (script: 0.05513), conditional mean of h^-/p = 0.03980 (script 0.03975), P(z_3 = i | .) =
   0.937 (script 0.935). Exact check: with the per-prime mean of |w_q|^2 equal to (1+x^4)/((1+x^2)(1-x^2)^2) the
   product is (4/5) zeta(2) zeta(4)^2 / zeta(8) times the 2-factors, which equals 7π²/68, so E[h^-/p] = 7/136 exactly
   (finite product to q < 20000 gives 0.0514704). The pinned value 0.65797666 vs π²/15 is as stated.

7. Mathematics of Sections 7 and 8. I found no wrong step.
   - Lemma 7.3 (Chernoff): the bound for n <= N, the use of e^x <= 1 + x + x^2 on [-1,1] for n > N, and Fatou are correct.
   - Lemma 7.2 (forcing): correct, including the strict versus non-strict threshold.
   - Theorem 7.4: I redid the arithmetic. Chernoff at index N+1 with t = θR gives exp(θ - θRδ/4) <= e^{1 - θRδ/4}
     (the term θ²R²T_{N+1} <= θRδ/4 uses θ <= δ/(4D)); forcing with η = δ/2 and T_{N+1} <= δ²/8 gives
     4^{-(N+2)}/2; the final exponent matches the displayed bound, and positivity with η = 1 is correct.
   - Proposition 8.1: the upper bound needs only containment; the lower bound P(Y >= V) >= (1/4)P(Y' >= V - b)
     needs independence of omega_{n0} and Y', which holds. The gap d = a_q at z = i for fArg is right.
   - Lemma 8.2 and Theorem B(4): the decomposition ell(z) - ell(i) = u rho + w eps with u = -log(1-x^2) +
     log(1+x^2) in [0, 3x^2] and |w| = |log((1+x)/(1-x))| <= 4x for x <= 1/3 is correct, and the bound 16 T / (2ε/3)^2
     follows. The set {Theta <= c - V} is sigma_n-invariant because fArg(0) = fArg(2) = 0. Cross terms vanish because
     1_B eps_m is sigma_n-invariant for m != n.
   - Theorem B(5): the largest value of the scaled modulus coordinate is at z = 1 (ell(1) >= 2/q, others <= 0) for
     large values, and at z = -1 for small values with gap log((1+x)^2/(1+x^2)) > 0; conjugation leaves the modulus
     events invariant since ell(i) = ell(-i); Theta - c = -sum a_q eps'(z_q) is right. The Lean proof does the same
     through `fMs = fM/7` and `fMn = -fM/7`, with the shift `cL`, which does not affect limits as T -> infinity.
   - Theorem B(6): {Theta >= L} = {-Y >= L + a}, {Theta <= -L} = {Y >= L - a}, equal law of Y and -Y, then
     Theorem 7.4 with δ = 2a. Correct, and it is what `crossing_one_sided` does (via `measure_neg_Y_fArg`).
   - All Lean names cited in the paper (`ae_tendsto_S`, `count_rP`, `Tl_rP_le`, `tendsto_Acc_fArg`,
     `Hyp.measure_ge_le`, `Hyp.lower`, `Growth.tendsto_ratio_pow`, `Growth.measure_pos`, `Growth.pin`, `arg_pin`,
     `crossing_one_sided`, `measure_neg_Y_fArg`, `integral_mul_e_eq_zero`, `measure_inter_abs_Y_sign_ge`,
     `deep_crossing_pins_class_number'`, `large_L_pins_phase`, `small_L_pins_phase`, `logL2i_eq`) exist.

8. Prose. README.md, numerics/README.md, formalization.yaml and the paper agree with the Lean code on: 45 theorems,
   16 copied definitions with numerals as Nat casts, toolchain, axioms, `Y` junk value 0, `fArg = -s_q`,
   `logL2 = log(4/5) + sum mM + Y fM`, 28 + 7 = 35 statements of version 1.0 and 10 of version 1.1,
   "no sorry" (in the development, with Challenge.lean the statement file). The yaml field `sorry_count: 0` refers to the
   development, which is consistent with the comparator setup. No em-dash or en-dash characters were found by a Unicode
   grep in the files listed (see S5 for the TeX `--`). Only the two points R1 and S3 are mismatches between prose and code.
