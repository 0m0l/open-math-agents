import OMAStatements.S_mo_138406
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_138406.main := by
  intro A h1 h2 d j l
  have z1 : ∀ i k l, A d i i k l = 0 := fun i k l => by linarith [h1 d i i k l]
  have z2 : ∀ i j k, A d i j k k = 0 := fun i j k => by linarith [h2 d i j k k]
  have s := h1 d 0 1 0 1
  have s2 := h2 d 0 1 0 1
  have s3 := h1 d 0 1 1 0
  fin_cases j <;> fin_cases l <;> simp [Fin.sum_univ_two, z1, z2] <;> linarith
