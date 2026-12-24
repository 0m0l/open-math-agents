import OMAStatements.S_mo_397315
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_397315.main := by
  intro α _ mu nu _
  exact (MeasureTheory.Measure.haveLebesgueDecomposition_add mu nu).symm
