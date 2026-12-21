import OMAStatements.S_mo_377940
open Finset

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_377940.main := by
  intro n m A B a b _ _
  dsimp only
  intro z hz
  obtain ⟨i | k, h⟩ := eigenvalue_mem_ball hz
  · left
    refine ⟨i, ?_⟩
    rw [mem_closedBall_iff_norm, sum_erase_eq_sub (mem_univ _)] at h
    simp only [Fintype.sum_sum_type, Matrix.map_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, ← mul_sum] at h
    rw [sum_erase_eq_sub (mem_univ _)]
    convert h using 1 <;> ring
  · right
    refine ⟨k, ?_⟩
    rw [mem_closedBall_iff_norm, sum_erase_eq_sub (mem_univ _)] at h
    simpa [Fintype.sum_sum_type, sum_const_zero, ← mul_sum] using h
