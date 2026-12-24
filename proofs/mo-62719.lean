import OMAStatements.S_mo_62719
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_62719.main := by
  intro n g J hg hJ hJJ c
  have hgH : gᴴ = g := hg.1
  have hJH : Jᴴ = -J := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hJ]
  have herm : (g + c • (g * J - J * g)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hgH, hJH, star_trivial]
    noncomm_ring
  have hJv : ∀ v : Fin (2 * n) → ℝ, (J *ᵥ v) ⬝ᵥ (g *ᵥ v) = -(v ⬝ᵥ (J *ᵥ (g *ᵥ v))) := by
    intro v
    have : J *ᵥ v = v ᵥ* Jᵀ := (Matrix.vecMul_transpose J v).symm
    rw [this, ← Matrix.dotProduct_mulVec, hJ, Matrix.neg_mulVec, dotProduct_neg]
  have key : ∀ v : Fin (2 * n) → ℝ, star v ⬝ᵥ ((g + c • (g * J - J * g)) *ᵥ v) =
      ((1 + c • J) *ᵥ v) ⬝ᵥ (g *ᵥ ((1 + c • J) *ᵥ v)) - ((c • J) *ᵥ v) ⬝ᵥ (g *ᵥ ((c • J) *ᵥ v)) := by
    intro v
    rw [star_trivial]
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_sub, smul_eq_mul, hJv]
    ring
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  simp only [herm, true_and]
  constructor
  · intro h v hv
    have := h hv
    rw [key] at this
    linarith
  · intro h v hv
    have := h v hv
    rw [key]
    linarith
