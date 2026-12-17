import OMAStatements.S_mo_353561
import Mathlib.GroupTheory.Nilpotent

theorem OMA.solution : type_of% @OMA.S_mo_353561.main := by
  intro G _ _ p _ hp
  refine ⟨hp.isNilpotent, fun _ => hp.center_nontrivial⟩
