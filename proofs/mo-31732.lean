import OMAStatements.S_mo_31732
import Mathlib
open CategoryTheory OMA.S_mo_31732
 theorem OMA.solution : type_of% @OMA.S_mo_31732.main := by
  intro M H _ _ A B h cover
  have surj : Function.Surjective (point (A := A)) := by
    intro p
    obtain ⟨e, he, hp⟩ := cover p
    exact ⟨⟨⟨e, he⟩, ⟨p, hp⟩⟩, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · constructor; intro X Y f g hfg; exact Subsingleton.elim _ _
    · constructor
      intro X Y f
      exact ⟨⟨Discrete.eq_of_hom f⟩, Subsingleton.elim _ _⟩
    · constructor
      intro p
      obtain ⟨x, hx⟩ := surj p.as
      exact ⟨x, ⟨Discrete.eqToIso (by cases p; simpa [projection] using hx)⟩⟩
  · constructor
    · constructor; intro X Y f g hfg; exact Subsingleton.elim _ _
    · constructor
      intro X Y f
      exact ⟨⟨f.down⟩, Subsingleton.elim _ _⟩
    · constructor
      intro y
      obtain ⟨x, hx⟩ := surj (point y)
      refine ⟨x, ⟨{ hom := ⟨hx⟩, inv := ⟨hx.symm⟩ }⟩⟩
  · have hc : Continuous (point (A := A)) := by
      apply continuous_sigma
      intro e
      exact continuous_subtype_val
    have ho : IsOpenMap (point (A := A)) := by
      apply isOpenMap_sigma.mpr
      intro e
      exact e.val.open_source.isOpenMap_subtype_val
    exact ho.isQuotientMap hc surj
