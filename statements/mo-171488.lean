import Mathlib

/-!
Source: https://mathoverflow.net/questions/171488
Credit: @Kay0k1

Topological gluing criterion for an embedded filling: two closed pieces covering a sphere have the sphere as their pushout along the intersection. Works for any ambient space. Smooth collar compatibility and finding the embedding are not proved.
-/

open CategoryTheory

namespace OMA.S_mo_171488

theorem main : ∀ {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    (A B : Set S) (ha : IsClosed A) (hb : IsClosed B) (hc : A ∪ B = Set.univ)
    (f g : S → Y) (hf : ContinuousOn f A) (hg : ContinuousOn g B)
    (he : Set.EqOn f g (A ∩ B)),
    ∃! h : S → Y, Continuous h ∧ Set.EqOn h f A ∧ Set.EqOn h g B := by
  sorry

end OMA.S_mo_171488
