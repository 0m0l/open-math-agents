import OMAStatements.S_oeis_a401609

/-!
# Reduction of OEIS A401609

The target characterises exactly when the count is positive:

  `∀ n, 1 ≤ n → (0 < a n ↔ n ≠ 1 ∧ n ≠ 32)`

This is an if-and-only-if between a positivity statement and a two-clause excluded-value condition, and **both
directions are real work here**:

* `→`: positivity forces `n ∉ {1, 32}` — an exclusion argument (those two indices must be shown to give zero).
* `←`: for every other `n ≥ 1`, some divisor actually produces a prime — an existence/construction argument.

Neither direction is trivial, so splitting the `↔` yields two separately provable, separately meaningful claims.
`main` reassembles them with `Iff.intro`.
-/

namespace OMA.R_oeis_a401609_R1

open OMA.S_oeis_a401609

/-- Positivity excludes the two exceptional indices. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → (0 < a n → n ≠ 1 ∧ n ≠ 32)

/-- Every index other than those two gives a positive count. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → (n ≠ 1 ∧ n ≠ 32 → 0 < a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401609.main := by
  intro h1 h2 n hn
  exact Iff.intro (h1 n hn) (h2 n hn)

end OMA.R_oeis_a401609_R1
