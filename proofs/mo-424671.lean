import OMAStatements.S_mo_424671
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424671.main := by
  dsimp only
  refine ⟨?_, ?_, fun t => ?_, by decide⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
