import OMAStatements.S_mo_132634

open OMA.S_mo_132634

lemma OMA_H_S.key (R : Type) [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.transpose * J2 R * A = A.det • J2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_132634.main := by
  refine ⟨fun G _ H Γ K V f hΓ hK => ⟨fun γ hγ h => hΓ _ hγ _, fun k hk h => hK _ hk _, by
      rintro h₁ _ ⟨γ, hγ, k, hk, rfl⟩
      exact ⟨γ, hγ, k, hk, rfl⟩⟩,
    fun G _ H Γ h₁ h₂ ⟨γ, hγ, e⟩ =>
      ⟨⟨γ, (H.mul_mem_cancel_right h₁.2).1 (e ▸ h₂.2)⟩, hγ, Subtype.ext e⟩, OMA_H_S.key, ?_⟩
  intro R _ A B J M
  have hJt : (J2 R).transpose = -J2 R := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J2]
  have hJJ : J2 R * J2 R = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J2, Matrix.mul_apply, Fin.sum_univ_two]
  have aux : ∀ d : R, d • J2 R = J2 R ↔ d = 1 := fun d =>
    ⟨fun h => by simpa [J2] using congrFun₂ h 0 1, fun h => by simp [h]⟩
  exact ⟨by simp [J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hJt],
    by simp [J, Matrix.fromBlocks_multiply, hJJ, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg],
    by simp [M, J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, OMA_H_S.key,
      Matrix.fromBlocks_inj, aux]⟩
