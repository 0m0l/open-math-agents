import Mathlib

/-!
# The Banach-Alaoglu theorem

Source: https://mathoverflow.net/questions/227870
Credit: @vince-gonzalez

The post asks what it means for a divergence expression built from a bounded sequence of measure
valued functions to be pre-compact in `H^(-1)_loc`, and how that pre-compactness is used.

Formalized here is the mechanism behind pre-compactness of a bounded family of measures: closed
balls in the dual of a normed space are compact in the weak-star topology. A bounded sequence of
measures sits in such a ball, and this theorem is what hands back a convergent subnet, which is the
step a Young measure argument starts from.

NOT captured: Carathéodory vector fields and the `L²_loc` bound, the divergence expression and its
integral over `[p, ∞)`, the space `H^(-1)_loc`, compensated compactness, Young measures, and the
questions the post asks about them.
-/

namespace OMA.S_mo_227870

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x' : StrongDual ℝ E) (r : ℝ),
    IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall x' r) := by
  sorry

end OMA.S_mo_227870
