import OMAStatements.S_arxiv_2307_06069
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06069.main := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih]
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
