import OMAStatements.S_oeis_a292224

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a292224.R1: the two diameter-six prime constellations split apart

The entry conjectures infinitely many prime triples of each of the two forms `(p, p+2, p+6)` and
`(p, p+4, p+6)`; the starting primes of the two claims are independent. The target is the
conjunction of the two corresponding `Set.Infinite` statements.

The two halves are separate problems:

* `H1` (pattern 0-2-6): infinitely many `p` with `p`, `p+2`, `p+6` all prime. This is a
  prime-constellation statement of the same family as the twin prime conjecture.
* `H2` (pattern 0-4-6): infinitely many `p` with `p`, `p+4`, `p+6` all prime, a different
  admissible pattern with its own local conditions.

Neither implies the other: the two patterns have different residues at `5` and `7`, so a sieve that
produces one says nothing about the other.

`main` pairs the two halves of the conjunction.
-/

namespace OMA.R_oeis_a292224_R1

open OMA.S_oeis_a292224

/-- Infinitely many p with p, p+2, p+6 prime. -/
def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime}

/-- Infinitely many p with p, p+4, p+6 prime. -/
def H2 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (p + 4).Prime ∧ (p + 6).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292224.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a292224_R1
