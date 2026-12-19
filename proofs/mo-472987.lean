import OMAStatements.S_mo_472987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472987.main := by
  refine ⟨continuous_bot, fun Y f _ => ⟨f, ⟨continuous_top, rfl⟩, fun g hg => hg.2⟩, ?_⟩
  intro h
  have h1 : @IsOpen Bool ⊥ ({true} : Set Bool) := trivial
  rw [← h, induced_top] at h1
  rcases (TopologicalSpace.isOpen_top_iff _).1 h1 with h2 | h2
  · have : true ∈ ({true} : Set Bool) := rfl
    rw [h2] at this; exact this
  · have : false ∈ ({true} : Set Bool) := by rw [h2]; trivial
    simp at this
