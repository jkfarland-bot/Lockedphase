# LockedPhase

Lean 4 / Mathlib formalization of the model constants of the argument law of a pinned quartic L-value: the finite, local and Euler-product part of the random model `Θ = -arctan(1/2) + Σ_{q odd} s_q`, where `z_q = χ(q)` is uniform on `μ₄` and each prime moves either the modulus or the phase of `L(1, χ̄)`. No L-function and no limit over the family of primes appears.

`mu4 k = i^k`. `R q z = (1 - z̄/q)/(1 - z/q)` is the squared phase `w/w̄` of the Euler factor `w = (1 - z/q)⁻¹`. `avg4 F` is the mean over `μ₄`. `modelSum w x = Σ_q z_q w_q`. `phaseMean r m` is the model mean of `∏_q R_{r_q}(z_q)^m` over independent uniform `z_q ∈ μ₄`. `ang q = arctan(1/q)`, `Pi m = ∏_{q odd} cos²(m arctan(1/q))`, `lockConst = Π₁ · i (3 - 4i)/5`. `Lambda4 t = Σ_{q odd} log cosh²(t/(2q))` and `Lambda2 t = Σ_{q odd} log cosh(t/q)`.

## Statements

The local factor:

- `R_eq_div_conj`: `R q z = w / w̄` with `w = (1 - z/q)⁻¹`.
- `phase_eq_exp`: `(1 + ix)/(1 - ix) = e^{2i arctan x}`.
- `factor_at_two`: `(3 - 4i)/5 = e^{-2i arctan(1/2)}` (the factor at `2`).
- `centre_eq`: `arctan(3/4) = π/2 - 2 arctan(1/2)` (the centre of the locked phase).
- `exp_centre`: `e^{i arctan(3/4)} = (4 + 3i)/5 = i (3 - 4i)/5`.
- `R_mean_pow`: for `q > 1`, the mean of `R_q^m` over `μ₄` is `cos²(m arctan(1/q))`.
- `R_mean`: the mean of `R_q` over `μ₄` is `q²/(q² + 1)`.

The model:

- `axis_real_one`, `axis_real_neg_one`, `axis_imag`: the axis lemma. At `z = ±1` the Euler factor is the real number `(1 ∓ 1/q)⁻¹`; at `z = εi` it is `(1 + q⁻²)^{-1/2} e^{iε arctan(1/q)}`.
- `rotation`: the rotation principle. For any weights, the law of `Σ_q z_q w_q` over independent uniform `z_q ∈ μ₄` is invariant under multiplication by `i`.
- `rotation_re_im`, `rotation_symm`: its real and imaginary parts have the same law, and that law is symmetric.
- `phaseMean_eq`: the model mean of `∏_q R_q(z_q)^m` is `∏_q cos²(m arctan(1/q))`.
- `mgf_local`: `E_{z ∈ μ₄} e^{t Re z/q} = cosh²(t/(2q))`.
- `Lambda4_eq`: `Λ₄(t) = 2Λ₂(t/2)`.

The constants:

- `hasProd_Pi_one`, `Pi_one`: `Π₁ = ∏_{q odd} (1 + q⁻²)⁻¹ = π²/12`.
- `hasProd_Pi_two`, `Pi_two`: `Π₂ = ∏_{q odd} ((1 - q⁻²)/(1 + q⁻²))² = 4/9`.
- `not_rootOfUnity`: for an integer `q ≥ 2`, `(q + i)/(q - i)` is not a root of unity.
- `cos_ne_zero`: `cos(m arctan(1/q)) ≠ 0` for every integer `q ≥ 2` and every `m`.
- `Pi_pos`: `Π_m > 0` for every `m`.
- `tendsto_phaseMean`: over finite sets `S` of odd primes, the model mean of `∏_{q ∈ S} R_q(z_q)^m` tends to `Π_m`.
- `lockConst_eq`: the locking constant is `(π²/12)(4 + 3i)/5 = Π₁ e^{i arctan(3/4)}`.
- `pinConst_eq`: the pinning constant `(4/5) Π₁ = π²/15`, with `4/5 = cos²(arctan(1/2))` the factor at `2`.

The thirteen-step count (`firstTwelve`, `firstThirteen`: the twelve and thirteen smallest odd primes):

- `twelve_steps_short`: if at most `12` odd primes move the phase, `-arctan(1/2) - Σ_{q ∈ S} arctan(1/q) > -π/2`.
- `thirteen_steps_cross`: the thirteen smallest odd primes, all moving it down, give `-arctan(1/2) - Σ_{q ≤ 43} arctan(1/q) < -π/2`.

So the model's phase reaches `-π/2` with `13` nonzero steps and no fewer. The partial sums are computed exactly: their tangents are `643251602/326272379 < 2` after twelve primes and `151276169/72359247 > 2` after thirteen, and `π/2 - arctan(1/2) = arctan 2`.

`not_rootOfUnity` uses the trace: `z + z⁻¹ = 2(q² - 1)/(q² + 1)` lies strictly between `1` and `2`, while the trace of a root of unity is a rational algebraic integer, hence an integer.

`zetaN` and its Euler product (`LockedPhase/Euler.lean`) are copied, with their proofs, from the author's [FixedOrderFactor-lean](https://github.com/jkfarland-bot/FixedOrderFactor-lean), as reused in [LocalModel](https://github.com/jkfarland-bot/LocalModel). LocalModel's `hasProd_one_add_sq` (`∏_{q ≥ 3} (1 + q⁻²) = 12/π²`) is the reciprocal of `Π₁`; here `Π₁` appears as a mean of phases.

Toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
python3 check/statements.py
```

The comparator replays `Solution` against `Challenge` in the Lean, nanoda and con-ron kernels. No `sorry`, no `native_decide`; the axioms are `propext`, `Quot.sound` and `Classical.choice`.
