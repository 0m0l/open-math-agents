import OMAStatements.S_mo_424671
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_424671.main := by
  intro J L R
  refine ⟨?_, ?_, fun t => ?_, by decide⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [J, L, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [J, R, Matrix.mul_apply, Fin.sum_univ_two]
