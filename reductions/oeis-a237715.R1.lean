import OMAStatements.S_oeis_a237715

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a237715.R1: prime(p)-p+1 and prime(prime(q))-prime(q)+1: positivity and the unique value-one case

A237715 counts the ordered ways to write `n = p + q` with `q > 0`, `p` prime, and
`prime(p) - p + 1`, `prime(prime(q)) - prime(q) + 1` both prime.  The entry states two conjectures
(Zhi-Wei Sun), and `main` is their conjunction:

* `H1`: the count is positive for every `n > 2`.
* `H2`: whenever the count is `1`, `n = 3`.

`H2` pins down the only place where the witness is unique; `H1` is the existence statement.
-/

namespace OMA.R_oeis_a237715_R1

open OMA.S_oeis_a237715

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → a n = 1 → n = 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237715.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a237715_R1
