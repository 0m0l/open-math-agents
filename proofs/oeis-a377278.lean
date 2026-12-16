import OMAStatements.S_oeis_a377278
import Mathlib

open OMA.S_oeis_a377278 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a377278.main := by
  have h (k : ℕ) : 0 < rowDivisor (k+1) := sub_pos.2 (one_lt_pow₀ one_lt_two (by omega))
  intro r
  have t : row r = 1 - ∑ i ∈ range r, 1/rowDivisor (i+2) := by
    induction r
    · norm_num [row, rowDivisor]
    next n ih =>
      have := h n
      simp only [row, sum_range_succ, ← sub_sub, ← ih,
        show rowDivisor (n+2) = 2 * rowDivisor (n+1) + 1 by unfold rowDivisor; ring]
      field
  have e : Matrix.diagonal (fun i : Fin r => rowDivisor (i+2))⁻¹ *
      Matrix.diagonal (fun i : Fin r => rowDivisor (i+2)) = 1 := by simp [(h _).ne']
  have := invertibleOfLeftInverse _ _ e
  show _ = (Matrix.fromBlocks (.of 1) (.of 1) (.of 1) _).det / _
  simp [t, Matrix.det_fromBlocks₂₂, invOf_eq_left_inv e, twoFactorial, prod_eq_zero_iff, (h _).ne',
    Matrix.mul_apply, Matrix.diagonal_apply, sum_range]
