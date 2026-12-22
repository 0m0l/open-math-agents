import OMAStatements.S_mo_473003
import Mathlib.Tactic.Ring

open OMA.S_mo_473003

theorem OMA.solution : type_of% @OMA.S_mo_473003.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_⟩
    · simp only [matA, Matrix.det_fin_two_of, mul_zero, sub_zero, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero]
    · simp only [matB, Matrix.det_fin_two_of]
      have h := Real.cosh_sq_sub_sinh_sq t
      rw [sq, sq] at h
      exact h
    · simp only [matK, Matrix.det_fin_two_of]
      have h := Real.cos_sq_add_sin_sq t
      rw [sq, sq] at h
      linarith
  · intro s t
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matA, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matB, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matK, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
  · refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [genA, genB, genK, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [genA, genB, genK, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [genA, genB, genK, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
