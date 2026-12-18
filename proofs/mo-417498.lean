import OMAStatements.S_mo_417498
open OMA.S_mo_417498 Matrix
theorem firstRow_mul {𝕂 : Type} [RCLike 𝕂] (n : ℕ)
    (M N : Matrix (Fin (n+1)) (Fin (n+1)) 𝕂) :
    firstRow (M * N) = firstRow M * N := by
  ext i j
  simp [firstRow, mul_apply]

theorem aux417 {𝕂 : Type} [RCLike 𝕂] (n : ℕ)
    (V : Matrix (Fin (n+1)) (Fin (n+1)) 𝕂) (hV : Vᴴ * V = 1) (x y : Fin (n+1) → 𝕂) :
    V *ᵥ x = V *ᵥ y ↔ x = y := by
  constructor
  · intro h
    have := congrArg (fun z => Vᴴ *ᵥ z) h
    simpa [mulVec_mulVec, hV] using this
  · rintro rfl; rfl

theorem OMA.solution : type_of% @OMA.S_mo_417498.main := by
  intro 𝕂 _ n A U V s hs hU hV hV' D hA B R Q G
  have hB : B = Q * Vᴴ := by
    show fromRows A (firstRow A) = fromRows (U * D) R * Vᴴ
    rw [fromRows_mul, hA, firstRow_mul, firstRow_mul]
  have hG : Qᴴ * Q = G := by
    show (fromRows (U * D) R)ᴴ * fromRows (U * D) R = Dᴴ * D + Rᴴ * R
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
  have hBB : Bᴴ * B * V = V * G := by
    rw [hB, conjTranspose_mul, conjTranspose_conjTranspose, ← hG]
    simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hBV : B * V = Q := by
    rw [hB, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hBh : Bᴴ = V * Qᴴ := by
    rw [hB, conjTranspose_mul, conjTranspose_conjTranspose]
  refine ⟨?_, ?_⟩
  · intro σ x
    rw [mulVec_mulVec, hBB, ← mulVec_mulVec, ← mulVec_smul,
      aux417 n V hV]
  · intro σ x y
    rw [mulVec_mulVec, hBV, hBh, ← mulVec_mulVec, ← mulVec_smul,
      aux417 n V hV]
