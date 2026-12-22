import OMAStatements.S_mo_269421
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_269421.main := by
  dsimp
  norm_num [Fin.prod_univ_succ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> norm_num
