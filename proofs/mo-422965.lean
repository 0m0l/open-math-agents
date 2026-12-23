import OMAStatements.S_mo_422965
import Mathlib
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_422965.main := by
  intro n B hB a b ha hb z
  have h1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hs := hB.isHermitian.spectral_theorem
  simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs h1
  set U := (hB.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set μ := hB.isHermitian.eigenvalues
  have hzz : (Uᵀ *ᵥ z) ⬝ᵥ (Uᵀ *ᵥ z) = z ⬝ᵥ z := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h1, one_mulVec]
  have hzB : z ⬝ᵥ B *ᵥ z = ∑ i, μ i * ((Uᵀ *ᵥ z) i * (Uᵀ *ᵥ z) i) := by
    rw [hs, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp [dotProduct, mulVec_diagonal, mul_left_comm]
  rw [← Real.sqrt_mul (hB.posSemidef.eigenvalues_nonneg _), ← Real.sqrt_mul (hB.posSemidef.eigenvalues_nonneg _), ← hzz, hzB, dotProduct, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (mul_self_nonneg _)), Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (mul_self_nonneg _))⟩
