import OMAStatements.S_mo_181767
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩
  · intro v
    revert v
    decide +kernel
  · decide +kernel
  · intro v w
    revert v w
    decide +kernel
