import OMAStatements.S_mo_149163
import Mathlib

/-!
MathOverflow 149163 (argument of the merged proof). The characteristic polynomial identity is
Mathlib's `Matrix.charpoly_mul_comm_of_le` for `(Xᵀ, X)`. For `μ > 0` and any pair `A`, `B`, if
`A B v = μ v` then `B A (B v) = B (A B v) = μ B v` and `μ^(-1/2) A (μ^(-1/2) B v) = v`; applying this to
`(X, Xᵀ)` and `(Xᵀ, X)` makes `v ↦ μ^(-1/2) Xᵀ v` and `w ↦ μ^(-1/2) X w` inverse maps between the
eigenspaces, and `(Xᵀ v) ⬝ (Xᵀ w) = v ⬝ (X Xᵀ w) = μ (v ⬝ w)` gives the isometry.
-/

open OMA.S_mo_149163 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_149163.main := by
  intro n T X hnT
  refine ⟨by simpa using charpoly_mul_comm_of_le Xᵀ X (by simpa using hnT), fun μ hμ => ?_⟩
  have hinv : (√μ)⁻¹ * (√μ)⁻¹ * μ = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hμ.le, inv_mul_cancel₀ hμ.ne']
  have h {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) (v : Fin m → ℝ)
      (hv : v ∈ Module.End.eigenspace (A * B).mulVecLin μ) :
      (√μ)⁻¹ • (B *ᵥ v) ∈ Module.End.eigenspace (B * A).mulVecLin μ ∧
        (√μ)⁻¹ • (A *ᵥ ((√μ)⁻¹ • (B *ᵥ v))) = v := by
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at *
    constructor
    · rw [mulVec_smul, mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, hv, mulVec_smul, smul_comm]
    · rw [mulVec_smul, mulVec_mulVec, hv, smul_smul, smul_smul, hinv, one_smul]
  refine ⟨.ofLinear (((√μ)⁻¹ • Xᵀ.mulVecLin).restrict fun v hv => (h X Xᵀ v hv).1)
    (((√μ)⁻¹ • X.mulVecLin).restrict fun w hw => (h Xᵀ X w hw).1)
    (LinearMap.ext fun w => Subtype.ext (h Xᵀ X w.1 w.2).2)
    (LinearMap.ext fun v => Subtype.ext (h X Xᵀ v.1 v.2).2), fun _ => rfl, fun _ => rfl, fun v w => ?_⟩
  show ((√μ)⁻¹ • (Xᵀ *ᵥ v.1)) ⬝ᵥ ((√μ)⁻¹ • (Xᵀ *ᵥ w.1)) = v.1 ⬝ᵥ w.1
  have hw : (X * Xᵀ) *ᵥ w.1 = μ • w.1 := Module.End.mem_eigenspace_iff.mp w.2
  rw [smul_dotProduct, dotProduct_smul, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, hw,
    dotProduct_smul, smul_smul, smul_smul, hinv, one_smul]
