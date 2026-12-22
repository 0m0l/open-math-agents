import Mathlib

/-!
# The Banach-Alaoglu theorem

The question derives the Sommerfeld radiation condition from the limiting absorption principle: the
approximate solutions are bounded in a weighted `L²` space, 'so the Banach-Alaoglu theorem furnishes
a weak* limit'. Formalized here: that theorem: every closed ball of the dual of a real normed space
is compact in the weak-* topology.

Source: https://mathoverflow.net/questions/421950
-/

namespace OMA.S_mo_421950

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (x' : StrongDual ℝ E) (r : ℝ),
    IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall x' r) := by
  sorry

end OMA.S_mo_421950
