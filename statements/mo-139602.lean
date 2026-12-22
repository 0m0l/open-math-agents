import Mathlib

/-!
# The Krein-Milman lemma: a nonempty compact set has an extreme point

The question asks whether an ergodic invariant measure exists for a Markov operator on a complete
separable state space, noting that the ergodic invariant measures are the extreme points of the set of
invariant measures, which are nonempty by the Krein-Milman theorem when that set is compact.
Formalized here: that lemma: in a Hausdorff locally convex real topological vector space, every
nonempty compact set has an extreme point.

Source: https://mathoverflow.net/questions/139602
-/

namespace OMA.S_mo_139602

theorem main : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] (s : Set E), IsCompact s → s.Nonempty →
    (s.extremePoints ℝ).Nonempty := by
  sorry

end OMA.S_mo_139602
