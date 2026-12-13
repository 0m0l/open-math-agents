import OMAStatements.S_mo_417498
import Mathlib

namespace OMA.W275

open Matrix in
theorem firstRow_mul {𝕂 : Type} [RCLike 𝕂] (n : ℕ)
    (M N : Matrix (Fin (n+1)) (Fin (n+1)) 𝕂) :
    OMA.S_mo_417498.firstRow (M * N) = OMA.S_mo_417498.firstRow M * N := by
  ext i j
  simp [OMA.S_mo_417498.firstRow, Matrix.mul_apply]

open Matrix in
theorem aux417 {𝕂 : Type} [RCLike 𝕂] (n : ℕ)
    (V : Matrix (Fin (n+1)) (Fin (n+1)) 𝕂) (hV : Vᴴ * V = 1) (x y : Fin (n+1) → 𝕂) :
    V *ᵥ x = V *ᵥ y ↔ x = y := by
  constructor
  · intro h
    have := congrArg (fun z => Vᴴ *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, hV] using this
  · rintro rfl; rfl

end OMA.W275

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_417498.main := by
  intro 𝕂 _ n A U V s hs hU hV hV' D hA B R Q G
  have hB : B = Q * Vᴴ := by
    show Matrix.fromRows A (OMA.S_mo_417498.firstRow A) = Matrix.fromRows (U * D) R * Vᴴ
    rw [Matrix.fromRows_mul, hA, OMA.W275.firstRow_mul, OMA.W275.firstRow_mul]
  have hG : Qᴴ * Q = G := by
    show (Matrix.fromRows (U * D) R)ᴴ * Matrix.fromRows (U * D) R = Dᴴ * D + Rᴴ * R
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
  have hBB : Bᴴ * B * V = V * G := by
    rw [hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← hG]
    simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hBV : B * V = Q := by
    rw [hB, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hBh : Bᴴ = V * Qᴴ := by
    rw [hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine ⟨?_, ?_⟩
  · intro σ x
    rw [Matrix.mulVec_mulVec, hBB, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul,
      OMA.W275.aux417 n V hV]
  · intro σ x y
    rw [Matrix.mulVec_mulVec, hBV, hBh, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul,
      OMA.W275.aux417 n V hV]
