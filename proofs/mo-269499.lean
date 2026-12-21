import OMAStatements.S_mo_269499
import Mathlib

open Matrix OMA.S_mo_269499

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269499.main) := by
  intro h
  have := h 3 ![2, 1, 1] ?_ !![1, 0, 0; 0, 1/2, 1/2; 0, 1/2, 1/2] ?_ ?_ ?_ ⟨!![-1, 1, 1; 1, -1/2, -1/2], ?_⟩
    ![1, 1, 2] ![1, 1, 1] ![1, 1, 2] ?_ ?_ ?_ 0
  · norm_num [designMatrix, mul_apply, Fin.sum_univ_succ, diagonal_apply] at this
  all_goals first
    | intro i; fin_cases i <;> simp
    | ext i j; fin_cases i <;> fin_cases j <;> simp [designMatrix, mul_apply, Fin.sum_univ_succ] <;> norm_num
