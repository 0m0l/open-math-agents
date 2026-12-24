import OMAStatements.S_oeis_a291047

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a291047.R1: positivity and the value-one list of A291047 from 1000 on

A291047 counts the triples `(p, q, r)` with `p` prime and `4n + 1 = p^2 + q^2 + 8r^2`.  The entry
states two claims, and `main` is their conjunction:

* `H1`: the count is positive for every `n > 0`.
* `H2`: for every `n >= 1000` the count is `1` exactly for the eight listed `n`.

`H2` is a complete list of the value-one indices beyond 1000, independent of the positivity in
`H1`.
-/

namespace OMA.R_oeis_a291047_R1

open OMA.S_oeis_a291047

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 1000 ≤ n → (a n = 1 ↔
        n ∈ ({1000, 1052, 1472, 1675, 1967, 4787, 4822, 11962} : Finset ℕ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291047.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a291047_R1
