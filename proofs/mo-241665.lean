import OMAStatements.S_mo_241665
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_241665.main := by
  intro M _ _ _
  have : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  exact ⟨Module.finrank ℤ M, ⟨(Module.finBasis ℤ M).equivFun.toAddEquiv⟩⟩
