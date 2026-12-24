import OMAStatements.S_oeis_a235934
import Mathlib

/-!
# A235934: unboundedness versus infinitude

The OEIS comment (Zhi-Wei Sun) expects A235934 to have infinitely many terms.  For a set of
natural numbers, being infinite is the same as being unbounded.  This reduction separates the
structural half from the arithmetic half:

* `H1`: any set of naturals that is unbounded above is infinite.  This is a general fact and
  is proved in the accompanying step file.
* `H2`: the terms of A235934 are unbounded, that is, for every `N` there is a term at least `N`.
  This is the open arithmetic content (equivalently, the conjecture that the sequence is
  infinite).
-/

open OMA.S_oeis_a235934

namespace OMA.R_oeis_a235934_R1

/-- The structural step: unboundedness of a set of naturals implies that it is infinite. -/
def H1 : Prop :=
  (∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p ∈ S) → S.Infinite

/-- The open arithmetic step: the terms of A235934 are unbounded. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p ∈ S

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235934.main := by
  intro h1 h2
  exact h1 h2

end OMA.R_oeis_a235934_R1
