import OMAStatements.S_mo_198958
import Mathlib.RingTheory.TensorProduct.Maps

open OMA.S_mo_198958
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_198958.main := by
  intro A B _ _ _
  let ε : B ⊗[A] B →ₐ[A] B := Algebra.TensorProduct.lmul' A
  let Δ : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B) :=
    Algebra.TensorProduct.map (AlgHom.id A B) Algebra.TensorProduct.includeRight
  let μL : B ⊗[A] (B ⊗[A] B) →ₐ[A] B ⊗[A] B :=
    (Algebra.TensorProduct.map ε (AlgHom.id A B)).comp
      (Algebra.TensorProduct.assoc A A A B B B).symm.toAlgHom
  let μR : B ⊗[A] (B ⊗[A] B) →ₐ[A] B ⊗[A] B :=
    Algebra.TensorProduct.map (AlgHom.id A B) ε
  refine ⟨ε, Δ, μL, μR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b₁ b₂
    rfl
  · intro b₁ b₂
    rfl
  · intro b₁ b₂ b₃
    rfl
  · intro b₁ b₂ b₃
    rfl
  · apply Algebra.TensorProduct.ext'
    intro b₁ b₂
    change (b₁ * 1) ⊗ₜ[A] b₂ = b₁ ⊗ₜ[A] b₂
    rw [mul_one]
  · apply Algebra.TensorProduct.ext'
    intro b₁ b₂
    change b₁ ⊗ₜ[A] (1 * b₂) = b₁ ⊗ₜ[A] b₂
    rw [one_mul]
  · intro b
    rw [map_sub]
    change b * 1 - 1 * b = 0
    simp
