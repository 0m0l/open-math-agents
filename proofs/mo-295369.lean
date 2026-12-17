import OMAStatements.S_mo_295369
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295369.main := by
  intro X _ _ _
  have : (uniformity Bool).IsCountablyGenerated := by
    have h : uniformity Bool = Filter.principal SetRel.id := rfl
    rw [h]; infer_instance
  infer_instance
