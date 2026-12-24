import OMAStatements.S_arxiv_2301_13351
import Mathlib
open Matrix in
open scoped MatrixOrder in
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_13351.main := by
  intro n _ _ M G Δt κ hM hG hΔ hκ
  intro S c A B
  have hM0 : 0 ≤ M := Matrix.nonneg_iff_posSemidef.2 hM.posSemidef
  have hSS : S * S = M := CFC.sqrt_mul_sqrt_self M hM0
  have hSu : IsUnit S := (CFC.isUnit_sqrt_iff M hM0).2 hM.isUnit
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg M
  have hSsa : Sᴴ = S := (IsSelfAdjoint.of_nonneg hS0).star_eq
  have hSt : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSsa
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hSu
  have hSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have hMS : M * S⁻¹ = S := by
    rw [← hSS, Matrix.mul_assoc, hSinv, Matrix.mul_one]
  refine ⟨hSu, ?_, ?_⟩
  · simp only [A, B]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSinv, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    simp only [Matrix.mul_assoc]
    rw [hMS]
  · simp only [B]
    have hc : 0 ≤ c := by positivity
    have hY : (S * (G⁻¹)ᵀ * M * G⁻¹ * S) = (G⁻¹ * S)ᴴ * M * (G⁻¹ * S) := by
      rw [Matrix.conjTranspose_mul, hSsa, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [Matrix.mul_assoc]
    rw [hY]
    exact Matrix.PosDef.one.add_posSemidef
      ((hM.posSemidef.conjTranspose_mul_mul_same (G⁻¹ * S)).smul hc)
