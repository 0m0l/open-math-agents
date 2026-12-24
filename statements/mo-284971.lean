import Mathlib

/-!
Source: https://mathoverflow.net/questions/284971
Credit: @Kay0k1

Topological criterion on moduli spaces: a continuous surjective restriction from compact to Hausdorff admits a continuous left inverse exactly under uniqueness of extension. No SW boundary existence asserted.
-/

namespace OMA.S_mo_284971

theorem main :
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    (r : X → Y), Continuous r → Function.Surjective r →
    ((∃ e : Y → X, Continuous e ∧ Function.LeftInverse e r) ↔ Function.Injective r) := by
  sorry

end OMA.S_mo_284971
