import OMAStatements.S_mo_320844
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320844.main := by
  refine ⟨ℕ, inferInstance, ℕ, ∅, inferInstance, inferInstance, ?_, ?_⟩
  · intro U _ hne
    obtain ⟨x, _⟩ := hne
    exact False.elim x.2
  · intro A _
    refine ⟨fun _ => ∅, fun n => ⟨isClosed_empty, interior_empty⟩, ?_⟩
    ext y
    obtain ⟨y, z, hz, _⟩ := y
    exact absurd hz (by simp)
