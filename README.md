# LockedPhase

Lean 4 / Mathlib formalization of the random Euler product model of the argument of a pinned quartic L-value. The model phase is `Θ = -arctan(1/2) + Σ_{q odd} s_q`, the unwrapped real sum of the angles of the local Euler factors (not reduced modulo `2π`, so not a principal argument), where `z_q = χ(q)` is uniform on `μ₄` and each prime moves either the modulus or the phase of `L(1, χ̄)`. Version 1.0 proves the model constants (the finite, local and Euler-product part). Version 1.1 builds the infinite model as a probability space and proves its pinning theorems: given a deep lower crossing of `Θ`, the model log modulus converges in conditional probability to `log(π²/15)` (under the class-number normalization `h⁻/p = |L(1, χ)|²/(2π²)` this is the model prediction `h⁻/p = 1/30`), an extreme modulus pins `Θ` to `-arctan(1/2)`, and crossings of `Θ` past `±L` are one-sided. No L-function and no limit over the family of primes appears: the class-number formula and the passage from the model to the primes `p` are outside the formalized scope.

Companion paper: J. S. Farland, *The locked phase of a pinned quartic L-value: the constants of its argument law and the pinning theorems, formalized in Lean* (Zenodo, 2026), doi:[10.5281/zenodo.24988558](https://doi.org/10.5281/zenodo.24988558) (all versions); v1.1 is doi:[10.5281/zenodo.25060575](https://doi.org/10.5281/zenodo.25060575).

Software archive: doi:[10.5281/zenodo.24987863](https://doi.org/10.5281/zenodo.24987863) (all versions); v1.1.0 is doi:[10.5281/zenodo.25060496](https://doi.org/10.5281/zenodo.25060496).

`mu4 k = i^k`. `R q z = (1 - z̄/q)/(1 - z/q)`; for `q ≠ 0` and `z ≠ q` it is the squared phase `w/w̄` of the Euler factor `w = (1 - z/q)⁻¹`. `avg4 F` is the mean over `μ₄`. `modelSum w x = Σ_q z_q w_q`. `phaseMean r m` is the model mean of `∏_q R_{r_q}(z_q)^m` over independent uniform `z_q ∈ μ₄`. `ang q = arctan(1/q)`, `Pi m = ∏_{q odd} cos²(m arctan(1/q))`, `lockConst = Π₁ · i (3 - 4i)/5`. `Lambda4 t = Σ_{q odd} log cosh²(t/(2q))` and `Lambda2 t = Σ_{q odd} log cosh(t/q)`.

## Statements

The local factor:

- `R_eq_div_conj`: `R q z = w / w̄` with `w = (1 - z/q)⁻¹`, an algebraic identity for all `q`, `z` under Lean's totalized inverse and division. It is the squared-phase interpretation only for `q ≠ 0` and `z ≠ q`; at the pole `z = q` both sides are `0`.
- `one_add_I_mul_eq`: `1 + ix = √(1 + x²) e^{i arctan x}`.
- `phase_eq_exp`: `(1 + ix)/(1 - ix) = e^{2i arctan x}`.
- `factor_at_two`, `R_two_neg_I`: `(3 - 4i)/5 = e^{-2i arctan(1/2)}`, and `R_2(-i) = (3 - 4i)/5` (the factor at `2`).
- `centre_eq`: `arctan(3/4) = π/2 - 2 arctan(1/2)` (the centre of the locked phase).
- `exp_centre`: `e^{i arctan(3/4)} = (4 + 3i)/5 = i (3 - 4i)/5`.
- `R_mean_pow`: for `q > 1`, the mean of `R_q^m` over `μ₄` is `cos²(m arctan(1/q))`.
- `R_mean`: the mean of `R_q` over `μ₄` is `q²/(q² + 1)`.

The model:

- `axis_real_one`, `axis_real_neg_one`, `axis_imag`: the axis lemma (stated for every real `q`; for `q > 1` these are the Euler factors). At `z = ±1` the Euler factor is the real number `(1 ∓ 1/q)⁻¹`; at `z = εi` it is `(1 + q⁻²)^{-1/2} e^{iε arctan(1/q)}`.
- `rotation`: the rotation principle. For any weights, the law of `Σ_q z_q w_q` over independent uniform `z_q ∈ μ₄` is invariant under multiplication by `i`.
- `rotation_re_im`, `rotation_symm`: its real and imaginary parts have the same law, and that law is symmetric.
- `phaseMean_eq`: the model mean of `∏_q R_q(z_q)^m` is `∏_q cos²(m arctan(1/q))`.
- `mgf_local`: `E_{z ∈ μ₄} e^{t Re z/q} = cosh²(t/(2q))` (stated for every real `q`; at `q = 0` both sides are `1`).
- `Lambda4_eq`, `summable_Lambda2`, `summable_Lambda4`: both series converge for every `t`, and `Λ₄(t) = 2Λ₂(t/2)`. That `Λ₄` and `Λ₂` are the log moment generating functions of the infinite model sums (limits of the finite ones) is in the paper, not formalized.

The constants:

- `hasProd_Pi_one`, `Pi_one`: `Π₁ = ∏_{q odd} (1 + q⁻²)⁻¹ = π²/12`.
- `hasProd_Pi_two`, `Pi_two`: `Π₂ = ∏_{q odd} cos²(2 arctan(1/q)) = 4/9`.
- `hasProd_one_add_inv_sq`, `hasProd_ratio_sq`: the same products as `∏_{q odd} (1 + q⁻²)⁻¹ = π²/12` and `∏_{q odd} ((1 - q⁻²)/(1 + q⁻²))² = 4/9`.
- `hasProd_Pi`: for every `m`, the product defining `Π_m` converges to `Π_m`.
- `not_rootOfUnity`: for an integer `q ≥ 2`, `(q + i)/(q - i)` is not a root of unity.
- `cos_ne_zero`: `cos(m arctan(1/q)) ≠ 0` for every integer `q ≥ 2` and every `m`.
- `Pi_pos`: `Π_m > 0` for every `m`.
- `tendsto_phaseMean`: over finite sets `S` of odd primes, the model mean of `∏_{q ∈ S} R_q(z_q)^m` tends to `Π_m`.
- `lockConst_eq`: the locking constant is `(π²/12)(4 + 3i)/5 = Π₁ e^{i arctan(3/4)}`.
- `pinConst_eq`: the pinning constant `(4/5) Π₁ = π²/15`, with `4/5 = cos²(arctan(1/2))` the factor at `2`.

The thirteen-step count (`firstTwelve`, `firstThirteen`: the twelve and thirteen smallest odd primes):

- `twelve_steps_short`: for any set `S` of at most `12` odd primes, `-arctan(1/2) - Σ_{q ∈ S} arctan(1/q) > -π/2` (the configuration with every step downward; since each step is at least `-arctan(1/q)`, any signs follow, in the paper).
- `thirteen_steps_cross`: the thirteen smallest odd primes, all moving it down, give `-arctan(1/2) - Σ_{q ≤ 43} arctan(1/q) < -π/2`.

So the model's phase reaches `-π/2` with `13` nonzero steps and no fewer. The partial sums are computed exactly: their tangents are `643251602/326272379 < 2` after twelve primes and `151276169/72359247 > 2` after thirteen, and `π/2 - arctan(1/2) = arctan 2`.

`not_rootOfUnity` uses the trace: `z + z⁻¹ = 2(q² - 1)/(q² + 1)` lies strictly between `1` and `2`, while the trace of a root of unity is a rational algebraic integer, hence an integer.

`zetaN` and its Euler product (`LockedPhase/Euler.lean`) are copied, with their proofs, from the author's [FixedOrderFactor-lean](https://github.com/jkfarland-bot/FixedOrderFactor-lean), as reused in [LocalModel](https://github.com/jkfarland-bot/LocalModel). LocalModel's `hasProd_one_add_sq` (`∏_{q ≥ 3} (1 + q⁻²) = 12/π²`) is the reciprocal of `Π₁`; here `Π₁` appears as a mean of phases.

Toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
python3 numerics/lockedphase_check.py
python3 numerics/pinning_check.py
```

`LockedPhase/Challenge.lean` imports only Mathlib and states the 48 theorems with verbatim copies of the definitions of `LockedPhase/Defs.lean` and of the model definitions of `LockedPhase/Prob/`; `LockedPhase/Solution.lean` proves each with the same name and type from the development. Lean's comparator (`scripts/verify-comparator.sh`, which needs bubblewrap) checks the 48 theorems listed in `comparator.json`, each statement together with the definitions it uses, against the development, and replays the proofs in the Lean, nanoda and con-ron kernels. `comparator.json` lists no definition targets, so a copied definition is compared only through the selected theorems whose statements use it. No `sorry`, no `native_decide`; the axioms are `propext`, `Quot.sound` and `Classical.choice`.

The scripts in `numerics/` check the statements on examples (`pinning_check.py` illustrates Theorem B by tilted Monte Carlo in the model truncated at `q < 20000`); `numerics/README.md` says what each check tests, over what range, and whether it is exact or floating point. It is not part of the formal verification.

## Version 1.1: the model as a probability space (`LockedPhase/Prob/`)

The model space is `ℕ → Fin 4` with `P = Measure.infinitePi (fun _ => unif4)`; coordinate `n` is the `n`-th odd prime `oddP n` and `z = i^k`. `X f n ω = f n (ω n)`, `S f N` is the partial sum over `n ≤ N`, and `Y f` its limit (`0` where it diverges). `fArg` gives `-s_q` (`0, a_q, 0, -a_q`), so `thetaM = -arctan(1/2) - Y fArg` is the unwrapped model phase `Θ`, a real number with unbounded tails in both directions. All tail, crossing and pinning statements below are about this unwrapped `Θ`. `ell n k` is the contribution `-2 log |1 - z/q|` to `log |L|²`, `mM` its mean and `fM = ell - mM`, so `logL2 = log(4/5) + Σ mM + Y fM` is the model `log |L(1, χ̄)|²`; `logL2i` is its value when every `z_q = i`.

- `model_converges`, `means_summable`: the series for the argument and for `log |L|²` converge almost surely (a martingale bounded in `L²`; Doob), and the means `mM` are summable, so `logL2` is the model value and not a junk `tsum`.
- `arg_tail_pos`, `arg_tail_ratio_tendsto`: `P(Θ ≤ c - V) > 0`, and `P(Θ ≤ c - V - δ) / P(Θ ≤ c - V) → 0` as `V → ∞` for every `δ > 0`, `c = -arctan(1/2)` (Chernoff and a forcing lower bound, with Chebyshev's prime counting bound).
- `arg_pin_tendsto`: given `Θ ≤ c - V`, `z_q = i` at each fixed odd prime with conditional probability tending to `1`.
- `pinned_value`: `logL2i = log(π²/15)`.
- `deep_crossing_class_number`: on the product probability space, given `Θ ≤ c - V`, the model log modulus `logL2` converges in conditional probability to `log(π²/15)` as `V → ∞`. Under the class-number normalization `h⁻/p = |L(1, χ)|²/(2π²)` this corresponds to the model prediction `h⁻/p = 1/30`; the class-number formula and the passage from the model to the primes `p` are not formalized.
- `large_L_tail_pos`, `small_L_tail_pos`: `P(log |L|² ≥ T) > 0` and `P(log |L|² ≤ -T) > 0` for every `T`, so the conditional statements below are not vacuous.
- `large_L_phase`, `small_L_phase`: given `log |L|² ≥ T`, or `≤ -T`, `Θ` converges in probability to `c` as `T → ∞`.
- `arg_tail_ratio_pow_tendsto`: `P(Θ ≤ c - V - δ) / P(Θ ≤ c - V)^k → 0` for every `k` (the tail is faster than any power).
- `one_sided_crossing` (Theorem B(6)): `P(Θ ≥ L) / P(Θ ≤ -L)^k → 0` as `L → ∞` for every `k`. Complex conjugation of every coordinate preserves `P` and reverses the argument series, so its law is symmetric about the centre `c < 0`, and the shift makes upper crossings negligible.

The proofs use the symmetries `z = 1 ↔ -1` (which the argument does not see) and `z = i ↔ -i` (which the modulus does not see) to compute the second moments of the remaining series on the conditioning events. Numerals inside the new definitions are written as casts of natural numbers, so that the copies in the Challenge file elaborate to the same terms.

## AI assistance

The Lean code and the numerical script were drafted and repaired by Claude (Anthropic), an AI model, and compiled with lake; every proof is checked by the Lean kernel and the statements by Lean's comparator. The author, Joseph S. Farland, chose the scope and the statements, directed the work, and is responsible for the contents. A separate instance of Claude Sonnet (Anthropic), with no part in writing the development, compared the 28 Challenge statements of the reviewed version with the companion paper on 8 December 2026; the seven statements added in response (`one_add_I_mul_eq`, `R_two_neg_I`, `hasProd_Pi`, `hasProd_one_add_inv_sq`, `hasProd_ratio_sq`, `summable_Lambda2`, `summable_Lambda4`) were not re-reviewed; its report is `review/challenge_review_2026-12-08.md`. A second separate instance of Claude Sonnet, also with no part in writing the development, reviewed the ten statements first proposed for version 1.1 and the definitions they use on 10 December 2026; it found no error in them, and the three statements it asked for (`means_summable`, `large_L_tail_pos`, `small_L_tail_pos`) were added, bringing the count to 48. Its report is `review/challenge_review_2026-12-10.md`. No external human reviewer has checked the formalization.
