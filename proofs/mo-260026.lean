import OMAStatements.S_mo_260026
import Mathlib

open OMA.S_mo_260026

theorem OMA.solution : type_of% @OMA.S_mo_260026.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Trace powers, det, and charpoly coefficients lie in invSubalg
    intro R _ n
    refine ⟨?_, ?_, ?_⟩
    · intro k g X
      dsimp only
      have hpow : (g.1 * X * g⁻¹.1) ^ k = g.1 * X ^ k * g⁻¹.1 := by
        induction k with
        | zero =>
          simp only [pow_zero, mul_one]
          exact (congrArg Units.val (mul_inv_cancel g)).symm
        | succ k ih =>
          rw [pow_succ, ih, pow_succ]
          have hinv : g⁻¹.1 * g.1 = 1 := congrArg Units.val (inv_mul_cancel g)
          calc (g.1 * X ^ k * g⁻¹.1) * (g.1 * X * g⁻¹.1)
              = g.1 * X ^ k * (g⁻¹.1 * g.1) * X * g⁻¹.1 := by simp only [Matrix.mul_assoc]
            _ = g.1 * (X ^ k * X) * g⁻¹.1 := by rw [hinv]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      rw [hpow, Matrix.trace_mul_cycle]
      have hinv : g⁻¹.1 * g.1 = 1 := congrArg Units.val (inv_mul_cancel g)
      rw [hinv, Matrix.one_mul]
    · intro g X
      dsimp only
      rw [Matrix.det_mul, Matrix.det_mul]
      have hdet : g.1.det * g⁻¹.1.det = 1 := by
        rw [← Matrix.det_mul, show g.1 * g⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel g), Matrix.det_one]
      linear_combination X.det * hdet
    · intro k g X
      dsimp only
      have hinv : g⁻¹.1 = g.1⁻¹ := (Matrix.inv_eq_right_inv (congrArg Units.val (mul_inv_cancel g))).symm
      rw [hinv, Matrix.charpoly_units_conj g X]
  · -- 2. GL_2 Newton / Chern-character identities
    intro R _ X
    refine ⟨by rw [pow_one], ?_, ?_⟩
    · rw [sq, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · rw [pow_succ, sq, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · -- 3. SO(2) skew-symmetric invariants: odd vanish, det = Pf^2, p_2 = -2 Pf^2
    intro R _ t
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [skew2, Matrix.trace_fin_two]
    · simp [skew2, Matrix.det_fin_two]; rw [sq]
    · rw [sq, Matrix.trace_fin_two]
      simp [skew2, Matrix.mul_apply, Fin.sum_univ_two]; try ring
    · rw [pow_succ, sq, Matrix.trace_fin_two]
      simp [skew2, Matrix.mul_apply, Fin.sum_univ_two]; try ring
