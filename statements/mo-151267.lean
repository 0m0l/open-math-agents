import Mathlib

/-!
Source: https://mathoverflow.net/questions/151267
Credit: @Kay0k1

Conditional two-curve criterion in the ambient topology. If one connected curve is maximal proper special and another meets it and escapes it, their connected union lies in no proper special member. Does not establish existence in Siegel moduli.
-/

namespace OMA.S_mo_151267

theorem main :
  ∀ (X : Type) [TopologicalSpace X] (S : Set (Set X)) (C D : Set X),
    IsConnected C → IsConnected D → (C ∩ D).Nonempty → ¬ D ⊆ C →
    (∀ Z ∈ S, C ⊂ Z → Z = Set.univ) →
    IsConnected (C ∪ D) ∧ ∀ Z ∈ S, C ∪ D ⊆ Z → Z = Set.univ := by
  sorry

end OMA.S_mo_151267
