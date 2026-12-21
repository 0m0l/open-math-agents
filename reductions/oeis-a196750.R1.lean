import OMAStatements.S_oeis_a196750

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a196750.R1: the four survivors split into exhaustiveness and the four witnesses

A196750 lists the `k` such that none of `3, 5, 7, 11` divides the swinging factorial
`swing k = k! / (⌊k/2⌋!)^2` (A056040); the data are `0, 1, 2, 6320` and the entry conjectures that
there is nothing else, stated as the equality of `{k | ¬ 3 ∣ swing k ∧ … ∧ ¬ 11 ∣ swing k}` with
`{0, 1, 2, 6320}`.

The two inclusions:

* `H1` (no others): every `k` at which none of the four primes divides `swing k` is one of
  `0, 1, 2, 6320`. This is the exhaustive half, where the `p`-adic valuations of the factorial
  quotient have to be controlled for all `k`; the entry records that a machine check up to `2*10^6`
  reproduces exactly these four values.
* `H2` (the witnesses): `0, 1, 2, 6320` do satisfy the condition. `swing 0 = swing 1 = 1` and
  `swing 2 = 2`, so the divisors `3, 5, 7, 11` miss; at `6320` the four primes also miss, which is
  the one nontrivial finite check.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a196750_R1

open OMA.S_oeis_a196750

/-- Any k surviving all four divisibility tests is in the list: the exhaustive half. -/
def H1 : Prop :=
  {k : ℕ | ¬ 3 ∣ swing k ∧ ¬ 5 ∣ swing k ∧ ¬ 7 ∣ swing k ∧ ¬ 11 ∣ swing k} ⊆ {0, 1, 2, 6320}

/-- The four listed values survive all four tests: the finite verification. -/
def H2 : Prop :=
  {0, 1, 2, 6320} ⊆ {k : ℕ | ¬ 3 ∣ swing k ∧ ¬ 5 ∣ swing k ∧ ¬ 7 ∣ swing k ∧ ¬ 11 ∣ swing k}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a196750.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a196750_R1
