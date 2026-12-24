import OMAStatements.S_mo_198958
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_198958.main := by
  intro A B _ _ _
  refine ⟨Algebra.TensorProduct.lmul' A,
    Algebra.TensorProduct.map (AlgHom.id A B) Algebra.TensorProduct.includeRight,
    (Algebra.TensorProduct.map (Algebra.TensorProduct.lmul' A) (AlgHom.id A B)).comp
      (Algebra.TensorProduct.assoc A A A B B B).symm.toAlgHom,
    Algebra.TensorProduct.map (AlgHom.id A B) (Algebra.TensorProduct.lmul' A),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b₁ b₂; simp
  · intro b₁ b₂; simp
  · intro b₁ b₂ b₃; simp
  · intro b₁ b₂ b₃; simp
  · apply Algebra.TensorProduct.ext'
    intro b₁ b₂; simp
  · apply Algebra.TensorProduct.ext'
    intro b₁ b₂; simp
  · intro b; simp
