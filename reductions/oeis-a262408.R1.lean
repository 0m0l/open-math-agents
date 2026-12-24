import OMAStatements.S_oeis_a262408

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a262408.R1: the two infinitude claims of Sun's part (i) split apart

A262408: `R m` says that `π(m²) = π(x²) + π(y²)` for some `0 < x ≤ y < m`, where `π` is
`Nat.primeCounting`. Zhi-Wei Sun's part (i) states two things at once: there are infinitely many
positive `m` for which `R m` holds, and infinitely many positive `m` for which it fails (the latter
are the terms of the entry). The target is the conjunction of the two `Set.Infinite` statements.

The two halves are independent, and neither implies the other:

* `H1` (existence side): infinitely many `m` have a representation `π(m²) = π(x²) + π(y²)` with
  `x ≤ y < m`. This asks for a supply of coincidences among values of `π` on squares.
* `H2` (non-existence side): infinitely many `m` have no such representation. Ruling out all pairs
  `x ≤ y < m` for infinitely many `m` is a different kind of statement, and it is the one the
  sequence's data record.

`main` pairs the two halves, since the target is their conjunction.
-/

namespace OMA.R_oeis_a262408_R1

open OMA.S_oeis_a262408

/-- Infinitely many m admit a representation: the existence side. -/
def H1 : Prop :=
  Set.Infinite {m : ℕ | 0 < m ∧ R m}

/-- Infinitely many m admit no representation: the non-existence side. -/
def H2 : Prop :=
  Set.Infinite {m : ℕ | 0 < m ∧ ¬ R m}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262408.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a262408_R1
