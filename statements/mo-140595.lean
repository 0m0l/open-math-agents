import Mathlib

/-!
# Uniqueness of sequential limits in a Hausdorff space

Source: https://mathoverflow.net/questions/140595
Credit: @vince-gonzalez

The post asks for a consistent example of a compact Hausdorff space carrying an uncountable subset
whose points are reached by sequences in a prescribed way, a question about pseudocharacter and
sequential convergence.

Formalized here is the property of Hausdorff spaces that makes such a question well posed: a
sequence in a Hausdorff space has at most one limit, so "the" limit of a convergent sequence is
well defined and counting the points reachable by sequences makes sense.

NOT captured: compactness, pseudocharacter, the cardinal $\aleph_1$, and the consistency question
the post asks, which concerns models of set theory rather than a theorem of ordinary mathematics.
-/

namespace OMA.S_mo_140595

theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X] (f : ℕ → X) (a b : X),
    Filter.Tendsto f Filter.atTop (nhds a) → Filter.Tendsto f Filter.atTop (nhds b) → a = b := by
  sorry

end OMA.S_mo_140595
