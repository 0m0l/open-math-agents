import OMAStatements.S_mo_283107

open OMA.S_mo_283107 TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_283107.main := by
  intro A B _ _ _
  have hcomul : ∀ b₁ b₂ : B, comul A B (b₁ ⊗ₜ[A] b₂) = b₁ ⊗ₜ[A] ((1 : B) ⊗ₜ[A] b₂) := fun _ _ => rfl
  have hcounit : ∀ b₁ b₂ : B, counit A B (b₁ ⊗ₜ[A] b₂) = b₁ * b₂ := fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply TensorProduct.ext'
      intro b₁ b₂
      simp [hcounit, mul_assoc]
    · apply TensorProduct.ext'
      intro b₁ b₂
      simp [hcounit, mul_assoc]
    · apply TensorProduct.ext'
      intro b₁ b₂
      simp [hcomul]
    · apply TensorProduct.ext'
      intro b₁ b₂
      simp [hcomul]
  · apply TensorProduct.ext'
    intro b₁ b₂
    simp [hcomul, hcounit]
  · apply TensorProduct.ext'
    intro b₁ b₂
    simp [hcomul, hcounit]
  · apply TensorProduct.ext'
    intro b₁ b₂
    simp [hcomul]
