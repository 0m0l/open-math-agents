import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.GroupTheory.GroupAction.Basic

/-! # Translation action of a normed additive group on itself
Source: https://mathoverflow.net/questions/319683 (fifth comment on the question)

For any normed additive commutative group `H` acting on itself by translations
`g +ᵥ x = g + x`:
1. The action is faithful: if `g + x = x` for all `x`, then `g = 0`.
2. Every element acts by an isometry: `Isometry (fun x : H => g + x)`.
3. Every orbit `AddAction.orbit H x` is closed.
4. The orbit quotient `AddAction.orbitRel.Quotient H H` is a subsingleton (a point).

Credit: @yhay81

This formalizes the discrete translation-group example given in the fifth comment on
the question; it does not address the question's main problem of equipping a general
isometry group acting on a Hilbert space with a natural infinite-dimensional Lie
group structure.
-/

namespace OMA.S_mo_319683

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H],
      (∀ g : H, (∀ x : H, g + x = x) → g = 0) ∧
      (∀ g : H, Isometry (fun x : H => g + x)) ∧
      (∀ x : H, IsClosed (AddAction.orbit H x)) ∧
      Subsingleton (AddAction.orbitRel.Quotient H H) := by
  sorry

end OMA.S_mo_319683
