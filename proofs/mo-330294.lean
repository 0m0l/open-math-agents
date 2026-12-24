import OMAStatements.S_mo_330294
import Mathlib

open OMA.S_mo_330294 in
theorem OMA.solution : type_of% @OMA.S_mo_330294.main := by
  constructor
  · intro ε hε
    set t : ℂ := ((ε / 2 : ℝ) : ℂ)
    have ht : t ≠ 0 := by simp [t]; linarith
    refine ⟨!![t, 0; 0, 1], ?_, ?_⟩
    · simp [Matrix.det_fin_two, ht]
    · have hinv : (!![t, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![t⁻¹, 0; 0, 1] := by
        apply Matrix.inv_eq_right_inv
        ext i j; fin_cases i <;> fin_cases j <;> simp [ht]
      rw [hinv]
      intro i j
      have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
      fin_cases i <;> fin_cases j <;> simp [B, Fin.sum_univ_two, t, hε'] <;>
        first | linarith | (rw [abs_of_pos (by linarith)]; linarith)
  · rintro ⟨A, hA, h⟩
    have : B = 1 := by
      calc B = (A⁻¹ * A) * B * (A⁻¹ * A) := by
            rw [Matrix.nonsing_inv_mul _ hA, Matrix.one_mul, Matrix.mul_one]
        _ = A⁻¹ * (A * B * A⁻¹) * A := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h, Matrix.mul_one, Matrix.nonsing_inv_mul _ hA]
    have := congrFun (congrFun this 0) 1
    simp [B] at this
