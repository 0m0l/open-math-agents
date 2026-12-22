import OMAStatements.S_mo_157952
import Mathlib
-- Credit: @pankajarm

open MeasureTheory MeasureTheory.Measure TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_157952.main := by
  intro G _ _ _ _ _ _ K₀
  refine ⟨inferInstance, haarMeasure_self, ?_⟩
  intro mu _ _
  constructor
  · intro h
    have := haarMeasure_unique mu K₀
    rw [h, one_smul] at this
    exact this.symm
  · rintro rfl
    exact haarMeasure_self
