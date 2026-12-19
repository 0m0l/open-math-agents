import Mathlib

/-!
# The reals are uncountable: aleph-null is below the continuum

Source: https://mathoverflow.net/questions/449300
Credit: @vince-gonzalez

The post works with "small cardinalities", meaning Scott cardinalities onto which the reals surject,
and asks whether uncountability can be detected by a determinacy-style argument in the structure of
the reals.

Formalized here is the fact that gives the question its content: aleph-null is strictly below the
continuum, equivalently the set of all reals is not countable. Without this the notion of a small
uncountable cardinality the post is trying to detect would be empty.

NOT captured: Scott cardinalities, the determinacy argument, and the detection question itself,
all of which concern models of set theory without choice rather than a statement provable in Lean's
ambient theory.
-/

namespace OMA.S_mo_449300

theorem main : Cardinal.aleph0 < Cardinal.continuum ∧ ¬ (Set.univ : Set ℝ).Countable := by
  sorry

end OMA.S_mo_449300
