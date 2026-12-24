import OMAStatements.S_oeis_a275602

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a275602.R1: the concatenation sequence split into the odd-digit condition, distinctness and range

A275602: `a(1) = 1`, and each later term is the smallest positive integer not used before for which
the concatenation of `|a(n) - a(n+1)|` and `a(n+1)` is prime and differs from every earlier such
concatenation. Angelini and Falcoz conjecture (2016) that the sequence is a permutation of the odd
integers not ending in the digit 5, `Set.BijOn a {n | 1 ≤ n} {m | Odd m ∧ m % 10 ≠ 5}`.

Three separate claims:

* `H1` (codomain): every term is odd and does not end in 5. The greedy rule is arithmetic here: an
  even term or a term ending in 5 makes the concatenated decimal number composite, so the least
  admissible candidate cannot be one of those. The statement also rules out the junk value 0.
* `H2` (distinctness): the rule asks for a term not used before, so a repeat can only come from the
  `sInf` junk value.
* `H3` (range): every odd integer not ending in 5 occurs. The rule lets the difference be
  arbitrarily large and nothing bounds which odd integers are reached; this is the open core, and it
  is also what says the greedy step never runs out of candidates.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a275602_R1

open OMA.S_oeis_a275602

/-- Every term is odd and does not end with the digit 5. -/
def H1 : Prop :=
  Set.MapsTo a {n | 1 ≤ n} {m | Odd m ∧ m % 10 ≠ 5}

/-- No value is taken twice. -/
def H2 : Prop :=
  Set.InjOn a {n | 1 ≤ n}

/-- Every odd number not ending in 5 occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n | 1 ≤ n} {m | Odd m ∧ m % 10 ≠ 5}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a275602.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a275602_R1
