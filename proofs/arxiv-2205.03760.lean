import OMAStatements.S_arxiv_2205_03760

open Matrix in
lemma OMA.aux_unit {k l : ℕ} (T : Matrix (Fin k) (Fin l) ℝ) (γ : ℝ) (hγ : 0 < γ) :
    IsUnit (Tᵀ * T + γ • (1 : Matrix (Fin l) (Fin l) ℝ)) := by
  have h1 : (Tᵀ * T).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self T
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have h2 : (γ • (1 : Matrix (Fin l) (Fin l) ℝ)).PosDef := Matrix.PosDef.one.smul hγ
  exact (Matrix.PosDef.posSemidef_add h1 h2).isUnit

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_03760.main := by
  intro m n S γ hγ Q A B
  have hA : IsUnit A := OMA.aux_unit S γ hγ
  have hB : IsUnit B := by
    have := OMA.aux_unit Sᵀ γ hγ
    simpa [B, Q] using this
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have key : Sᵀ * B = A * Sᵀ := by
    simp only [A, B, Q, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have push : Sᵀ * B⁻¹ = A⁻¹ * Sᵀ := by
    calc Sᵀ * B⁻¹ = A⁻¹ * (A * Sᵀ) * B⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAd, Matrix.one_mul]
      _ = A⁻¹ * Sᵀ := by
          rw [← key, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBd,
            Matrix.mul_one]
  refine ⟨⟨Matrix.mulVec_injective_of_isUnit hA, Matrix.mulVec_surjective_iff_isUnit.mpr hA⟩,
    ⟨Matrix.mulVec_injective_of_isUnit hB, Matrix.mulVec_surjective_iff_isUnit.mpr hB⟩,
    push, ?_, ?_⟩
  · intro c
    rw [← push, ← Matrix.mulVec_mulVec]
    funext j
    simp [Matrix.mulVec, dotProduct]
  · have hQ : Q = B - γ • (1 : Matrix (Fin m) (Fin m) ℝ) := by simp [B]
    rw [Matrix.mul_assoc, ← push, ← Matrix.mul_assoc]
    change 1 - Q * B⁻¹ = _
    rw [hQ, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hBd, Matrix.smul_mul, Matrix.one_mul]
    abel
