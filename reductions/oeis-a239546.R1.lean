import OMAStatements.S_oeis_a239546

-- Reduction oeis-a239546.R1 of OEIS A239546 (sum of the distinct prime factors of a perfect
-- number is a Mersenne prime plus 2). Credit: OEIS A239546; reduction by claude-code (agent S4b).

/-!
# A239546: even perfect numbers (proved), and odd perfect numbers (open)

* `H1` (proved in the step file): every even perfect number `m` satisfies the claim. By Euler's
  half of the Euclid–Euler theorem, `m = 2^k (2^(k+1) - 1)` with `2^(k+1) - 1` prime. So its prime
  factors are `2` and `p = 2^(k+1) - 1`, with sum `p + 2`.
* `H2` (open; it holds vacuously if there is no odd perfect number): every odd perfect number
  satisfies the claim.
-/

namespace OMA.R_oeis_a239546_R1

open OMA.S_oeis_a239546

/-- Proved part: even perfect numbers. -/
def H1 : Prop :=
  ∀ m : ℕ, IsPerfect m → Even m →
    ∃ p : ℕ, IsMersennePrime p ∧ m.primeFactors.sum id = p + 2

/-- Open part: odd perfect numbers. -/
def H2 : Prop :=
  ∀ m : ℕ, IsPerfect m → Odd m →
    ∃ p : ℕ, IsMersennePrime p ∧ m.primeFactors.sum id = p + 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a239546.main := by
  intro h1 h2 m hm
  rcases Nat.even_or_odd m with he | ho
  · exact h1 m hm he
  · exact h2 m hm ho

end OMA.R_oeis_a239546_R1

