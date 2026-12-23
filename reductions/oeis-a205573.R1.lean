import OMAStatements.S_oeis_a205573

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a205573.R1: the triangle identity and the row convergence of A205573

A205573 is the array of lower right corner entries of powers of Jeffery's tridiagonal matrices
`B_n`.  His conjecture has two parts, the two conjuncts of `main`:

* `H1`: `M(n, j) = C(j, floor(j/2))` for all `j <= 2n + 1`, one full diagonal block.
* `H2`: for each column `j` the entries equal `C(j, floor(j/2))` from some row on, i.e. the rows
  converge to A001405.

`H2` is the limiting statement; `H1` is the exact identity on the block where it is claimed.
-/

namespace OMA.R_oeis_a205573_R1

open OMA.S_oeis_a205573

/-- Step H1: the identity on the block j <= 2n+1 -/
def H1 : Prop :=
  (∀ n j : ℕ, j ≤ 2 * n + 1 → M n j = Nat.choose j (j / 2))

/-- Step H2: pointwise convergence of the columns to A001405 -/
def H2 : Prop :=
  (∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M n j = Nat.choose j (j / 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205573.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a205573_R1
