import OMAStatements.S_oeis_a070251

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a070251.R1: the powerful, the squarefree and the divisibility parts of A070251

A070251 multiplies the numbers in `1..n` that share a factor with `n` without dividing it.  The
entry's three conjectures are the three conjuncts of `main`:

* `H1`: `4` is the only powerful term exceeding `1`.
* `H2`: `6` is the only squarefree term exceeding `1`.
* `H3`: for composite `n > 9` that is not twice an odd prime, `n` divides `a(n)`.

`H1` and `H2` fix the shape of the terms; `H3` is the divisibility predicted for almost every
composite index.  Nothing is weakened.
-/

namespace OMA.R_oeis_a070251_R1

open OMA.S_oeis_a070251

/-- Step H1: the only powerful term above 1 is 4 -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < a n → IsPowerful (a n) → a n = 4)

/-- Step H2: the only squarefree term above 1 is 6 -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < a n → Squarefree (a n) → a n = 6)

/-- Step H3: composite n > 9 outside the even semiprimes divides a(n) -/
def H3 : Prop :=
  (∀ n : ℕ, 9 < n → ¬ Nat.Prime n → (¬ ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ n = 2 * p) → n ∣ a n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a070251.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a070251_R1
