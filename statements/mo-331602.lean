import Mathlib

/-!
Source: https://mathoverflow.net/questions/331602
Credit: @Kay0k1

Open restriction on crystalline objects: intersecting the open support with a fixed open preserves arbitrary covering unions and binary pullbacks of opens. The PD thickening is unchanged. Only the open-cover part, not a general classification.
-/

namespace OMA.S_mo_331602

theorem main :
  ∀ (X : Type) [TopologicalSpace X] (U : Set X), IsOpen U →
    ∀ (ι : Type) (V : ι → Set X), (∀ i, IsOpen (V i)) →
    (∀ i, IsOpen (U ∩ V i)) ∧
    U ∩ (⋃ i, V i) = ⋃ i, U ∩ V i ∧
    (∀ i j, U ∩ (V i ∩ V j) = (U ∩ V i) ∩ (U ∩ V j)) := by
  sorry

end OMA.S_mo_331602
