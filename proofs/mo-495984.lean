import OMAStatements.S_mo_495984
import Mathlib.Data.Quot

open OMA.S_mo_495984

theorem OMA.solution : type_of% @OMA.S_mo_495984.main := by
  have trans : ∀ {A B C}, wadgeLE A B → wadgeLE B C → wadgeLE A C := by
    rintro A B C ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨g ∘ f, hg.comp hf, rfl⟩
  have comp : ∀ {A B}, wadgeLE A B → wadgeLE Aᶜ Bᶜ := by
    rintro A B ⟨f, hf, rfl⟩
    exact ⟨f, hf, Set.preimage_compl.symm⟩
  constructor
  · intro A B
    exact ⟨comp, fun h => by simpa only [compl_compl] using comp h⟩
  · refine ⟨Quot.lift₂ (r := wadgeEquiv) (s := wadgeEquiv) wadgeLE ?_ ?_,
      fun _ _ => Iff.rfl, ?_, ?_, ?_⟩
    · intro A B C h
      exact propext ⟨fun p => trans p h.1, fun p => trans p h.2⟩
    · intro A B C h
      exact propext ⟨fun p => trans h.2 p, fun p => trans h.1 p⟩
    · rintro ⟨A⟩
      exact ⟨id, continuous_id, rfl⟩
    · rintro ⟨A⟩ ⟨B⟩ ⟨C⟩
      exact trans
    · rintro ⟨A⟩ ⟨B⟩ h k
      exact Quot.sound (show wadgeEquiv A B from ⟨h, k⟩)
