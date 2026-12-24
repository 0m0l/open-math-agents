import OMAStatements.S_mo_473003
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open OMA.S_mo_473003

theorem OMA.solution : type_of% @OMA.S_mo_473003.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_⟩
    · simp [matA, Matrix.det_fin_two, ← Real.exp_add]
    · simp [matB, Matrix.det_fin_two, ← pow_two]
    · simp [matK, Matrix.det_fin_two, ← pow_two, Real.cos_sq_add_sin_sq]
  · intro s t
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matA, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add, mul_comm]
    · ext i j
      apply Complex.ofReal_injective
      fin_cases i <;> fin_cases j <;>
        simp [matB, Matrix.mul_apply, Fin.sum_univ_two, Complex.cosh_add,
          Complex.sinh_add] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matK, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
  · refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [genA, genB, genK] <;> ring
