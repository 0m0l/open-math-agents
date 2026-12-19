import OMAStatements.S_mo_238894
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_238894.main := by
  intro p hp hp'
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_, ?_⟩
  · simp only [OMA.S_mo_238894.transition]; split_ifs <;> linarith
  · fin_cases i <;> simp [OMA.S_mo_238894.transition, Fin.sum_univ_two] <;> ring
  · fin_cases j <;> simp [OMA.S_mo_238894.transition, Fin.sum_univ_two] <;> ring
  · simp [OMA.S_mo_238894.transition, Fin.sum_univ_two]; ring
