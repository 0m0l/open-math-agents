import OMAStatements.S_mo_463808
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_463808.main := by
  intro n d B C hB _ _ μ hμ
  set D : Matrix (Fin n) (Fin n) ℂ := diagonal d
  set N := fromBlocks D B C (-Dᴴ) with hN
  set M := fromBlocks D B Cᴴ (-Dᴴ) with hM
  set J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 0 1 (-1) 0 with hJ
  have hJJ : J * (-J) = 1 := by
    rw [hJ, fromBlocks_neg, fromBlocks_multiply, ← fromBlocks_one]
    simp
  have hdetJ : J.det ≠ 0 := by
    intro h
    have := congrArg det hJJ
    rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  have key : M * J = -(J * Nᴴ) := by
    rw [hM, hN, hJ, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
      fromBlocks_neg, hB]
    simp
  have key2 : (algebraMap ℂ _ (-(starRingEnd ℂ μ)) - M) * J = J * (N - algebraMap ℂ _ μ)ᴴ := by
    rw [sub_mul, key, conjTranspose_sub, mul_sub]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, conjTranspose_smul,
      conjTranspose_one, mul_smul_comm, mul_one, sub_neg_eq_add]
    simp only [neg_smul]
    rw [Complex.star_def]
    abel
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ ⊢
  have h2 : (N - algebraMap ℂ _ μ).det = 0 := by
    rw [← neg_sub, det_neg, hμ, mul_zero]
  have := congrArg det key2
  rw [det_mul, det_mul, det_conjTranspose, h2, star_zero, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_right hdetJ
