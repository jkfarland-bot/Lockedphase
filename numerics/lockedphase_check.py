#!/usr/bin/env python3
"""Numerical check of the statements of LockedPhase.

Labels: EXACT (rational or Gaussian-integer arithmetic), HP (mpmath, 50 digits). Every check prints
OK or raises. The Euler products are checked to the precision a truncation at 10^6 allows, with the
tail bounded by sum_{n > N} n^-2.

Usage: python3 numerics/lockedphase_check.py   (needs mpmath and sympy)
"""

from fractions import Fraction as Fr
import itertools
import mpmath as mp
import sympy as sp

mp.mp.dps = 50
ok = lambda name: print(f"OK  {name}")
I = mp.mpc(0, 1)

# ---------------------------------------------------------------- local factor
def R(q, z):
    return (1 - mp.conj(z) / q) / (1 - z / q)

mu4 = [I ** k for k in range(4)]

for q in [3, 5, 7, 11, 13, 101]:
    w = lambda z: 1 / (1 - z / q)
    for z in mu4:
        assert mp.almosteq(R(q, z), w(z) / mp.conj(w(z)), 1e-45)
    for m in range(0, 9):
        mean = sum(R(q, z) ** m for z in mu4) / 4
        assert mp.almosteq(mean, mp.cos(m * mp.atan(mp.mpf(1) / q)) ** 2, 1e-45)
    assert mp.almosteq(sum(R(q, z) for z in mu4) / 4, mp.mpf(q * q) / (q * q + 1), 1e-45)
ok("R_eq_div_conj, R_mean_pow (m <= 8), R_mean at q in {3, 5, 7, 11, 13, 101}  [HP]")

for x in [mp.mpf(-3), mp.mpf("0.25"), mp.mpf(7)]:
    assert mp.almosteq((1 + I * x) / (1 - I * x), mp.exp(2 * mp.atan(x) * I), 1e-45)
ok("phase_eq_exp  [HP]")

assert mp.almosteq((3 - 4 * I) / 5, mp.exp(-2 * mp.atan(mp.mpf(1) / 2) * I), 1e-45)
assert mp.almosteq(mp.atan(mp.mpf(3) / 4), mp.pi / 2 - 2 * mp.atan(mp.mpf(1) / 2), 1e-45)
assert mp.almosteq(mp.exp(mp.atan(mp.mpf(3) / 4) * I), (4 + 3 * I) / 5, 1e-45)
assert (sp.Rational(4) + 3 * sp.I) / 5 == sp.expand(sp.I * (3 - 4 * sp.I) / 5)
ok("factor_at_two, centre_eq, exp_centre  [HP; the last identity EXACT]")

# ---------------------------------------------------------------- axis lemma
for q in [3, 7, 19]:
    one = mp.mpc(1, 0)
    assert mp.almosteq(1 / (1 - one / q), mp.mpc(1 / (1 - mp.mpf(1) / q), 0), 1e-45)
    assert mp.almosteq(1 / (1 - (-one) / q), mp.mpc(1 / (1 + mp.mpf(1) / q), 0), 1e-45)
    for e in [1, -1]:
        lhs = 1 / (1 - e * I / q)
        rhs = mp.exp(e * mp.atan(mp.mpf(1) / q) * I) / mp.sqrt(1 + mp.mpf(1) / q ** 2)
        assert mp.almosteq(lhs, rhs, 1e-45)
ok("axis_real_one, axis_real_neg_one, axis_imag  [HP]")

# ---------------------------------------------------------------- rotation principle
# Exact: the multiset of model sums over mu4^T is invariant under z -> iz. Gaussian rationals.
Q4 = [(1, 0), (0, 1), (-1, 0), (0, -1)]
for T in [[3, 5], [3, 5, 7], [3, 5, 7, 11]]:
    sums = []
    for choice in itertools.product(range(4), repeat=len(T)):
        re = sum(Fr(Q4[k][0], q) for k, q in zip(choice, T))
        im = sum(Fr(Q4[k][1], q) for k, q in zip(choice, T))
        sums.append((re, im))
    rotated = sorted((-im, re) for re, im in sums)
    assert rotated == sorted(sums)
    assert sorted(r for r, _ in sums) == sorted(i for _, i in sums)
    assert sorted(r for r, _ in sums) == sorted(-r for r, _ in sums)
ok("rotation, rotation_re_im, rotation_symm on T = {3,5}, {3,5,7}, {3,5,7,11}  [EXACT]")

# ---------------------------------------------------------------- joint mean
T = [3, 5, 7, 11]
for m in range(0, 5):
    tot = mp.mpc(0)
    for choice in itertools.product(range(4), repeat=len(T)):
        p = mp.mpc(1)
        for k, q in zip(choice, T):
            p *= R(q, mu4[k]) ** m
        tot += p
    tot /= 4 ** len(T)
    want = mp.fprod(mp.cos(m * mp.atan(mp.mpf(1) / q)) ** 2 for q in T)
    assert mp.almosteq(tot, want, 1e-40)
ok("phaseMean_eq on T = {3, 5, 7, 11}, m <= 4  [HP]")

# ---------------------------------------------------------------- rate function
for t in [mp.mpf("0.3"), mp.mpf(5), mp.mpf(-12)]:
    for q in [3, 11]:
        lhs = sum(mp.exp(t * mp.re(z) / q) for z in mu4) / 4
        assert mp.almosteq(lhs, mp.cosh(t / (2 * q)) ** 2, 1e-45)
ok("mgf_local  [HP]")

# ---------------------------------------------------------------- Euler products
N = 10 ** 6
odd_primes = list(sp.primerange(3, N))
mp.mp.dps = 30
def prod_over(f):
    return mp.fprod(f(mp.mpf(q)) for q in odd_primes)
tail = mp.mpf(4) / N  # crude bound on the relative effect of the omitted factors (m <= 2)
P1 = prod_over(lambda q: mp.cos(mp.atan(1 / q)) ** 2)
P2 = prod_over(lambda q: mp.cos(2 * mp.atan(1 / q)) ** 2)
assert abs(P1 / (mp.pi ** 2 / 12) - 1) < tail
assert abs(P2 / (mp.mpf(4) / 9) - 1) < 4 * tail
ok(f"hasProd_Pi_one: {mp.nstr(P1, 12)} vs pi^2/12 = {mp.nstr(mp.pi**2/12, 12)}  [HP, truncated]")
ok(f"hasProd_Pi_two: {mp.nstr(P2, 12)} vs 4/9  [HP, truncated]")
mp.mp.dps = 50
assert mp.almosteq(mp.cos(mp.atan(mp.mpf(1) / 2)) ** 2 * mp.pi ** 2 / 12, mp.pi ** 2 / 15, 1e-45)
assert mp.almosteq(mp.cos(mp.atan(mp.mpf(1) / 2)) ** 2, mp.mpf(4) / 5, 1e-45)
ok("pinConst_eq  [HP]")
mp.mp.dps = 30
for m in range(1, 9):
    mn = min(abs(mp.cos(m * mp.atan(mp.mpf(1) / q))) for q in odd_primes[:2000])
    assert mn > 0
    print(f"    m = {m}: min over the first 2000 odd primes of |cos(m arctan(1/q))| = {mp.nstr(mn, 6)}")
ok("cos(m arctan(1/q)) != 0 on the first 2000 odd primes, m <= 8 (consistent with cos_ne_zero; not a proof)  [30 digits]")

# ---------------------------------------------------------------- not a root of unity
for q in range(2, 200):
    tr = Fr(2 * (q * q - 1), q * q + 1)
    assert 1 < tr < 2 and tr.denominator != 1
ok("not_rootOfUnity: the trace 2(q^2 - 1)/(q^2 + 1) lies in (1, 2) for 2 <= q < 200  [EXACT]")

# ---------------------------------------------------------------- thirteen steps
P13 = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
r = Fr(0)
for k, q in enumerate(P13, 1):
    y = Fr(1, q)
    assert r * y < 1
    r = (r + y) / (1 - r * y)
    if k == 12:
        assert r == Fr(643251602, 326272379) and r < 2
assert r == Fr(151276169, 72359247) and r > 2
print(f"    tangent after 12 primes = 643251602/326272379 = {float(Fr(643251602, 326272379)):.10f}; after 13 = {float(r):.10f}")
s12 = mp.fsum(mp.atan(mp.mpf(1) / q) for q in P13[:12])
s13 = s12 + mp.atan(mp.mpf(1) / 43)
assert s12 < mp.atan(2) < s13
ok("twelve_steps_short, thirteen_steps_cross: tangents of the partial sums < 2 after 12 primes, > 2 after 13  [EXACT]")
