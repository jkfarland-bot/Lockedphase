module

public import Mathlib

@[expose] public section

/-!
# Definitions

* `mu4 k = i^k`, the fourth roots of unity indexed by `Fin 4`.
* `R q z = (1 - z̄/q)/(1 - z/q)`, the squared phase `w / w̄` of the Euler factor `w = (1 - z/q)⁻¹`.
* `avg4 F`, the mean of `F` over `μ₄`.
* `modelSum w x = ∑_q z_q w_q` at the choice `z_q = mu4 (x q)`.
* `phaseMean r m`, the model mean of `∏_q R_{r_q}(z_q)^m` over independent uniform `z_q ∈ μ₄`.
* `two`, `OddPrime`: the prime `2` and the odd primes.
* `ang q = arctan(1/q)`, `Pi m = ∏_{q odd} cos²(m arctan(1/q))`.
* `phaseMeanS S m`, the model mean over a finite set `S` of odd primes.
* `lockConst = Π₁ · i (3 - 4i)/5`, the locking constant.
* `firstTwelve`, `firstThirteen`: the twelve and thirteen smallest odd primes.
* `Lambda4`, `Lambda2`: the log moment generating functions of either coordinate of
  `∑_q z_q/q` (`z_q ∈ μ₄`) and of `∑_q ε_q/q` (`ε_q = ±1`), over the odd primes.
-/

open Real
open Complex (I)

noncomputable section

namespace LockedPhase

/-- The fourth roots of unity, indexed by `Fin 4`: `k ↦ i^k`. -/
def mu4 (k : Fin 4) : ℂ := I ^ (k : ℕ)

/-- The squared phase `w / conj w` of the Euler factor `w = (1 - z/q)⁻¹`. -/
def R (q : ℝ) (z : ℂ) : ℂ := (1 - (starRingEnd ℂ) z / q) / (1 - z / q)

/-- The mean over `μ₄` of a function of `z`. -/
def avg4 (F : ℂ → ℂ) : ℂ := (1 / 4) * ∑ k : Fin 4, F (mu4 k)

/-- The model sum `∑_q z_q w_q` at the choice `x : T → Fin 4` of fourth roots of unity. -/
def modelSum {T : Type*} [Fintype T] (w : T → ℝ) (x : T → Fin 4) : ℂ :=
  ∑ q, mu4 (x q) * w q

/-- The model mean of `∏_{q ∈ T} R_q(z_q)^m` over independent uniform `z_q ∈ μ₄`, where
`R_q = R (r q)`. -/
def phaseMean {T : Type*} [Fintype T] [DecidableEq T] (r : T → ℝ) (m : ℕ) : ℂ :=
  (1 / 4 : ℂ) ^ Fintype.card T * ∑ x : T → Fin 4, ∏ q, R (r q) (mu4 (x q)) ^ m

/-- The prime `2`. -/
def two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The odd primes. -/
abbrev OddPrime := {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)}

/-- The angle `a_q = arctan(1/q)` at an odd prime. -/
def ang (q : OddPrime) : ℝ := arctan (1 / ((q.1 : ℕ) : ℝ))

/-- `Π_m = ∏_{q odd} cos²(m arctan(1/q))`. -/
def Pi (m : ℕ) : ℝ := ∏' q : OddPrime, Real.cos (m * ang q) ^ 2

/-- The model mean of `∏_{q ∈ S} R_q(z_q)^m` over a finite set `S` of odd primes. -/
def phaseMeanS (S : Finset OddPrime) (m : ℕ) : ℂ :=
  phaseMean (fun q : S => ((q.1.1 : ℕ) : ℝ)) m

/-- The locking constant `Π₁ · i e^{-2i arctan(1/2)}`. -/
def lockConst : ℂ := (Pi 1 : ℂ) * (I * ((3 - 4 * I) / 5))

/-- The log moment generating function of either coordinate of `∑_q z_q/q`, `z_q ∈ μ₄`. -/
def Lambda4 (t : ℝ) : ℝ := ∑' q : OddPrime, Real.log (Real.cosh (t / (2 * ((q.1 : ℕ) : ℝ))) ^ 2)

/-- The log moment generating function of the real model `∑_q ε_q/q`, `ε_q = ±1`. -/
def Lambda2 (t : ℝ) : ℝ := ∑' q : OddPrime, Real.log (Real.cosh (t / ((q.1 : ℕ) : ℝ)))

/-- The twelve smallest odd primes. -/
def firstTwelve : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}

/-- The thirteen smallest odd primes. -/
def firstThirteen : Finset ℕ := insert 43 firstTwelve

end LockedPhase
