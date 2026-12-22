import OMAStatements.S_oeis_a349942

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a349942.R1: positivity and the value-one family of A349942, split under the universal quantifier

A349942 counts the quadruples `(a, b, c, d)` with `25 | c^4 + d^2` and
`n = a^4 + b^2 + (c^4 + d^2)/25`.  The entry states one conjecture in two parts, and `main` is
`∀ n, P n ∧ Q n`:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` only for `n = 0` and the numbers `16^k * m` with `m` in `7, 8, 23, 44, 47`.

The target keeps the two parts inside one `∀ n`; here each part gets its own `∀ n`, which is
equivalent and is reassembled pointwise.
-/

namespace OMA.R_oeis_a349942_R1

open OMA.S_oeis_a349942

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n = 1 →
    n = 0 ∨
    (∃ k m : ℕ, m ∈ ({7, 8, 23, 44, 47} : Finset ℕ) ∧ n = 16 ^ k * m))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349942.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a349942_R1
