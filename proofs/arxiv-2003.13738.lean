import OMAStatements.S_arxiv_2003_13738
import Mathlib

open OMA.S_arxiv_2003_13738
open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13738.main := by
  intro K ι _ _ _ M p c hp hc hM hE
  dsimp only
  have hk : p⁻¹ / c ≠ 0 := div_ne_zero (inv_ne_zero hp) hc
  have hφinv : ((p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹ = (p⁻¹ / c)⁻¹ • Mᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hk, one_smul, ← transpose_mul,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM), transpose_one]
  rw [det_mul, det_nonsing_inv, hφinv, smul_smul]
  have : p⁻¹ * (p⁻¹ / c)⁻¹ = c := by field_simp
  rw [this]
  have h2 : (1 - c • Mᵀ) = (1 - c • M)ᵀ := by simp [transpose_sub, transpose_smul]
  rw [h2, det_transpose]
  simp only [eulerValue]
  rw [Ring.inverse_eq_inv', div_eq_mul_inv, mul_comm]
