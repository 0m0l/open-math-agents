import OMAStatements.S_mo_376639
import Mathlib
open Polynomial OMA.S_mo_376639

set_option maxHeartbeats 4000000 in
private lemma cp : cartanE6.charpoly = (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) := by
  simp [Matrix.charpoly, Matrix.charmatrix, cartanE6, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.det_fin_two, Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.scalar_apply, Fin.succAbove, Fin.predAbove] <;> norm_num [Matrix.vecCons]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_376639.main := by
  refine ⟨cp, ?_⟩
  rw [Matrix.charpoly_map, cp]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat, Polynomial.map_one]
  have h3 : (Real.sqrt 3)^2 = (3:ℝ) := by norm_num
  have ha : (Real.sqrt (2 + Real.sqrt 3))^2 = (2 + Real.sqrt 3) := by
    rw [Real.sq_sqrt]
    positivity
  have hb : (Real.sqrt (2 - Real.sqrt 3))^2 = (2 - Real.sqrt 3) := by
    rw [Real.sq_sqrt]
    nlinarith [Real.sqrt_nonneg 3, h3]
  simp only [map_add, map_sub, map_ofNat, map_one]
  ring_nf
  simp only [← map_pow, ha, hb, map_add, map_sub, map_ofNat]
  ring_nf
  simp only [← map_pow, h3, map_ofNat]
  ring
