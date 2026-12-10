"""Numerical illustration of Theorem B (version 1.1) in the random Euler product model.

The model: independent z_q uniform on {1, i, -1, -i} at the odd primes q < QMAX.
  s_q   = 0, -a_q, 0, +a_q at z = 1, i, -1, -i, with a_q = arctan(1/q)   (argument step)
  Theta = -arctan(1/2) + sum s_q
  |L|^2 = (4/5) prod |1 - z_q/q|^{-2},   h^-/p = |L|^2 / (2 pi^2)

Rare events are sampled by exponential tilting of each coordinate, with importance weights.
This is an illustration, not part of the formal verification: the primes are truncated at QMAX
(the omitted variance sum_{q > QMAX} a_q^2 is below 1e-4) and the estimates carry Monte Carlo error.
"""
import numpy as np
from math import atan, pi, log, sqrt

QMAX = 20000
RNG = np.random.default_rng(20261210)


def odd_primes(n):
    sieve = np.ones(n, dtype=bool)
    sieve[:2] = False
    for k in range(2, int(n ** 0.5) + 1):
        if sieve[k]:
            sieve[k * k::k] = False
    ps = np.nonzero(sieve)[0]
    return ps[ps > 2].astype(float)


Q = odd_primes(QMAX)
A = np.arctan(1.0 / Q)
# per-prime values at z = 1, i, -1, -i
S_VAL = np.stack([0 * A, -A, 0 * A, A], axis=1)                       # argument steps
ELL = np.stack([-2 * np.log(1 - 1 / Q), -np.log(1 + Q ** -2),
                -2 * np.log(1 + 1 / Q), -np.log(1 + Q ** -2)], axis=1)  # contributions to log|L|^2
C = -atan(0.5)


def tilted_sample(score, theta, n):
    """Sample coordinates with probabilities proportional to exp(theta * score); return choices and log weights."""
    logits = theta * score                                    # shape (primes, 4)
    logits -= logits.max(axis=1, keepdims=True)
    p = np.exp(logits)
    p /= p.sum(axis=1, keepdims=True)
    u = RNG.random((n, len(Q)))
    cum = np.cumsum(p, axis=1)
    k = (u[:, :, None] > cum[None, :, :]).sum(axis=2)       # index in 0..3
    k = np.minimum(k, 3)
    logw = (np.log(0.25) - np.log(p[np.arange(len(Q))[None, :], k])).sum(axis=1)
    return k, logw


def estimates(event_score, threshold, theta, n=40000, reps=5):
    """Event {sum event_score >= threshold}; return P(event), E[h/p | event], E[|Theta - C| | event], P(z_3 = i | event)."""
    out = []
    for _ in range(reps):
        k, logw = tilted_sample(event_score, theta, n)
        idx = np.arange(len(Q))[None, :]
        tot = event_score[idx, k].sum(axis=1)
        w = np.exp(logw) * (tot >= threshold)
        s = S_VAL[idx, k].sum(axis=1)
        ell = ELL[idx, k].sum(axis=1)
        hp = 0.8 * np.exp(ell) / (2 * pi ** 2)
        pe = w.mean()
        out.append((pe, (w * hp).sum() / w.sum(), (w * np.abs(s)).sum() / w.sum(),
                    (w * (k[:, 0] == 1)).sum() / w.sum()))
    out = np.array(out)
    return out.mean(axis=0), out.std(axis=0) / sqrt(reps)


def main():
    print(f"odd primes below {QMAX}: {len(Q)}")
    pinned = 0.8 * np.prod(1 / (1 + Q ** -2))
    print(f"pinned value (4/5) prod (1+q^-2)^-1 over these primes: {pinned:.8f}; pi^2/15 = {pi**2/15:.8f}")
    print(f"unconditional E[h^-/p] in the model: 7/136 = {7/136:.6f}")
    print()
    print("Theorem B(3), B(4): conditioning on a deep crossing S <= -V (tilt toward z = i)")
    print("   V    P(S <= -V)     E[h^-/p | .]   (1/30 = 0.033333)   P(z_3 = i | .)")
    for V, theta in [(0.5, 6.0), (0.8, 9.0), (1.0, 12.0)]:
        m, e = estimates(-S_VAL, V, theta)
        print(f"  {V:.1f}   {m[0]:.3e}      {m[1]:.5f} +- {e[1]:.5f}               {m[3]:.4f}")
    print()
    print("Theorem B(5): conditioning on a large modulus log|L|^2 - E log|L|^2 >= T (tilt toward z = 1)")
    mean_ell = ELL.mean(axis=1).sum()
    print("   T    P(event)       E[|Theta + arctan(1/2)| | .]")
    for T, theta in [(0.5, 3.0), (1.0, 5.0), (1.5, 8.0)]:
        m, e = estimates(ELL - ELL.mean(axis=1, keepdims=True), T, theta)
        print(f"  {T:.1f}   {m[0]:.3e}      {m[2]:.5f} +- {e[2]:.5f}")
    print("unconditional E[|Theta + arctan(1/2)|] for comparison:", end=" ")
    k, _ = tilted_sample(np.zeros_like(S_VAL), 0.0, 40000)
    print(f"{np.abs(S_VAL[np.arange(len(Q))[None, :], k].sum(axis=1)).mean():.5f}")


if __name__ == "__main__":
    main()
