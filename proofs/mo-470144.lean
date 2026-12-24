import OMAStatements.S_mo_470144
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_470144.main := by
  intro K _ V V₁ V₂ _ _ _ _ _ _ φ φ₁ φ₂ T₁ T₂ F₁ F₂ h h1 h2 h3 hF
  refine ⟨(T₁.symm.trans h).trans T₂, fun v => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := T₁.surjective v
    rw [← h1]
    simp [h3, h2]
  · subst hF
    ext x
    simp [Submodule.mem_map]
