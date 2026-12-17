import OMAStatements.S_mo_31732
import Mathlib

open CategoryTheory OMA.S_mo_31732

theorem OMA.solution : type_of% @OMA.S_mo_31732.main := by
  intro M H _ _ A B h hcov
  refine ⟨?_, ?_, ?_⟩
  · refine { faithful := ?_, full := ?_, essSurj := ?_ }
    · exact ⟨fun _ => Subsingleton.elim _ _⟩
    · exact ⟨fun {x y} f => ⟨⟨Discrete.eq_of_hom f⟩, Subsingleton.elim _ _⟩⟩
    · refine ⟨fun p => ?_⟩
      obtain ⟨e, he, hp⟩ := hcov p.as
      exact ⟨⟨⟨e, he⟩, ⟨p.as, hp⟩⟩, ⟨Discrete.eqToIso rfl⟩⟩
  · refine { faithful := ?_, full := ?_, essSurj := ?_ }
    · exact ⟨fun _ => Subsingleton.elim _ _⟩
    · exact ⟨fun {x y} f => ⟨⟨f.down⟩, Subsingleton.elim _ _⟩⟩
    · refine ⟨fun y => ?_⟩
      obtain ⟨e, he, hp⟩ := hcov (point y)
      exact ⟨⟨⟨e, he⟩, ⟨point y, hp⟩⟩, ⟨⟨rfl⟩, ⟨rfl⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  · have hc : Continuous (point (A := A)) :=
      continuous_sigma fun i => (continuous_subtype_val : Continuous (Subtype.val : i.val.source → M))
    have ho : IsOpenMap (point (A := A)) := by
      rw [isOpenMap_sigma]
      intro i
      exact i.val.open_source.isOpenMap_subtype_val
    have hs : Function.Surjective (point (A := A)) := by
      intro p
      obtain ⟨e, he, hp⟩ := hcov p
      exact ⟨⟨⟨e, he⟩, ⟨p, hp⟩⟩, rfl⟩
    exact ho.isQuotientMap hc hs
