import OMAStatements.S_oeis_a296179

/-!
# Reduction of OEIS A296179

The target says two descriptions of the same sequence agree for every `n ≥ 2`:

  `∀ n, 2 ≤ n → a n = aOuter n`

(one defined from the inner discrete Theodorus spiral, the other from the outer one). For naturals, agreement is
the conjunction of the two opposite inequalities, and here the two directions really are different work: bounding
the inner count by the outer one and bounding the outer by the inner. Either one-sided bound by itself is a
meaningful statement about the two spirals.

`main` reassembles the equality with `le_antisymm`.
-/

namespace OMA.R_oeis_a296179_R1

open OMA.S_oeis_a296179

/-- The inner count is bounded above by the outer count. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → a n ≤ aOuter n

/-- The outer count is bounded above by the inner count. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → aOuter n ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a296179.main := by
  intro h1 h2 n hn
  exact le_antisymm (h1 n hn) (h2 n hn)

end OMA.R_oeis_a296179_R1
