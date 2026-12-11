# Numerical checks

`lockedphase_check.py` (Python 3 with mpmath and sympy) checks most statements of `LockedPhase/Challenge.lean` on examples; the list below says which, and the last paragraph lists those it does not test. It is not part of the formal verification. Output: `lockedphase_check_out.txt`.

```
python3 lockedphase_check.py > lockedphase_check_out.txt
```

What each check tests, and how:

- `R_eq_div_conj`, `R_mean_pow` (for `m ≤ 8`), `R_mean`: at `q ∈ {3, 5, 7, 11, 13, 101}`. Floating point, mpmath at 50 digits, tolerance `1e-45`.
- `phase_eq_exp` at `x ∈ {-3, 0.25, 7}`; `factor_at_two`, `centre_eq`, `exp_centre`: floating point at 50 digits, tolerance `1e-45`; the identity `(4 + 3i)/5 = i(3 - 4i)/5` is checked exactly with sympy.
- `axis_real_one`, `axis_real_neg_one`, `axis_imag`: at `q ∈ {3, 7, 19}`, the complex inverse against the real number (or the polar form), 50 digits, tolerance `1e-45`.
- `rotation`, `rotation_re_im`, `rotation_symm`: exact, in rational arithmetic over `Q(i)`, for the weights `1/q`, `q` in `{3, 5}`, `{3, 5, 7}` and `{3, 5, 7, 11}`: the multiset of model sums is invariant under multiplication by `i`, and the multisets of real parts, of imaginary parts and of negated real parts coincide.
- `phaseMean_eq`: for `T = {3, 5, 7, 11}` and `m ≤ 4`, the mean over all `4^4` choices against the product of `cos²`, 50 digits, tolerance `1e-40`.
- `mgf_local`: at `t ∈ {0.3, 5, -12}`, `q ∈ {3, 11}`, 50 digits, tolerance `1e-45`.
- `hasProd_Pi_one`, `hasProd_Pi_two`: the products over the odd primes below `10^6`, at 30 digits, against `π²/12` and `4/9` with relative tolerance `4 × 10^{-6}` and `1.6 × 10^{-5}` (the omitted factors change the products by a relative amount below `4 × 10^{-6}`). This is a truncated product, not a proof of the limit.
- `pinConst_eq`: 50 digits, tolerance `1e-45`.
- For `m ≤ 8`, the minimum of `|cos(m arctan(1/q))|` over the first 2000 odd primes is printed and is positive, at 30 digits. This is consistent with `cos_ne_zero` and `Pi_pos` and is not a proof of them.
- `not_rootOfUnity`: exact; the trace `2(q² - 1)/(q² + 1)` lies strictly between `1` and `2` and is not an integer for `2 ≤ q < 200`.
- `twelve_steps_short`, `thirteen_steps_cross`: exact; the tangents of the partial sums of `arctan(1/q)` over the odd primes up to `41` and up to `43` are `643251602/326272379 < 2` and `151276169/72359247 > 2`, computed with the addition formula in rational arithmetic (each step checks `xy < 1`), and printed; the partial sums are also compared with `arctan 2` at 30 digits. The minimality over all sets of at most twelve primes is proved in Lean, not tested here.

Not tested by the script: `one_add_I_mul_eq` and `R_two_neg_I` (tested only through `phase_eq_exp` and `factor_at_two`), `hasProd_Pi` for general `m`, `hasProd_one_add_inv_sq` and `hasProd_ratio_sq` (the same truncated products as `hasProd_Pi_one` and `hasProd_Pi_two` in another form), `tendsto_phaseMean`, `lockConst_eq`, `Lambda4_eq`, `summable_Lambda2` and `summable_Lambda4`. `Pi_one` and `Pi_two` are covered only by the truncated products.

## `pinning_check.py` (version 1.1)

`pinning_check.py` (Python 3 with numpy) illustrates Theorem B in the model. It takes the odd primes `q < 20000`, so the omitted variance `Σ_{q ≥ 20000} arctan(1/q)²` is below `10⁻⁴`. It samples the rare events by exponential tilting of each coordinate with importance weights, in five repetitions of 40,000 samples, and reports the mean and its standard error. Output: `pinning_check_out.txt`.

- `pinned_value`: the truncated product `(4/5) ∏ (1 + q⁻²)⁻¹ = 0.6579767` against `π²/15 = 0.6579736`.
- `deep_crossing_class_number`, `arg_pin_tendsto`: `P(Θ - c ≤ -V)`, the conditional mean of the model quantity `|L|²/(2π²)` (the model counterpart of `h⁻/p` under the class-number normalization) and `P(z_3 = i | Θ - c ≤ -V)` at `V = 0.5, 0.8, 1.0`, for the unwrapped model phase `Θ`. The conditional mean falls from the unconditional `7/136 = 0.0515` to `0.0398`, `0.0357` and `0.0345`, toward the model prediction `1/30`.
- `large_L_phase`: given a large centred `log |L|²` (the sum of the means subtracted) at the three levels `T = 0.5, 1.0, 1.5`, `E[|Θ + arctan(1/2)|]` falls from `0.252` (unconditional) to `0.200`, `0.162` and `0.124`.

These are illustrations of limit statements at finite levels, not tests of them.

