import OMAStatements.S_mo_273641
import Mathlib

private lemma centralSq (x y t : Matrix (Fin 2) (Fin 2) ℂ) :
    (x*y-y*x)^2*t = t*(x*y-y*x)^2 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_273641.main := by
  intro x y _ _ h
  have hc (t : Matrix (Fin 2) (Fin 2) ℂ) : (x^2+y^2)*t = t*(x^2+y^2) := by
    rw [h, add_mul, mul_add, one_mul, mul_one, centralSq]
  constructor
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    suffices he : x*(x*y-y*x)+(x*y-y*x)*x = 0 by rw [he, smul_zero]
    linear_combination (norm := noncomm_ring) hc y
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    suffices he : y*(x*y-y*x)+(x*y-y*x)*y = 0 by rw [he, smul_zero]
    linear_combination (norm := noncomm_ring) -hc x
