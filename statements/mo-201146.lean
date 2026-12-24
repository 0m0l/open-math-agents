import Mathlib

/-!
Source: https://mathoverflow.net/questions/201146
Credit: @Kay0k1

Topological identity-component calculation for split fibers with connected factor H and discrete component group D. The identity component is exactly the open neutral slice. Does not prove relative representability or smoothness.
-/

namespace OMA.S_mo_201146

theorem main :
  ∀ (H D : Type) [Group H] [Group D] [TopologicalSpace H] [ConnectedSpace H]
    [TopologicalSpace D] [DiscreteTopology D],
    connectedComponent (1 : H × D) = {x | x.2 = 1} ∧
    IsOpen (connectedComponent (1 : H × D)) := by
  sorry

end OMA.S_mo_201146
