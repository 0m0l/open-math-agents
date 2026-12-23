import OMAStatements.S_mo_198958
import Mathlib.RingTheory.TensorProduct.Maps

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_198958.main := by
  intro A B _ _ _
  let ε : B ⊗[A] B →ₐ[A] B := Algebra.TensorProduct.lmul' A
  let incL : B →ₐ[A] B ⊗[A] (B ⊗[A] B) := Algebra.TensorProduct.includeLeft
  let incR : B →ₐ[A] B ⊗[A] (B ⊗[A] B) :=
    (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B ⊗[A] B)).comp
      (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B))
  let Δ : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B) :=
    Algebra.TensorProduct.productMap incL incR
  let μL : B ⊗[A] (B ⊗[A] B) →ₐ[A] B ⊗[A] B :=
    Algebra.TensorProduct.productMap
      (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B) (B := B))
      (AlgHom.id A (B ⊗[A] B))
  let μR : B ⊗[A] (B ⊗[A] B) →ₐ[A] B ⊗[A] B :=
    Algebra.TensorProduct.productMap
      (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B) (B := B))
      ((Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B)).comp ε)
  refine ⟨ε, Δ, μL, μR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b₁ b₂
    simp [ε]
  · intro b₁ b₂
    simp [Δ, incL, incR]
  · intro b₁ b₂ b₃
    simp [μL]
  · intro b₁ b₂ b₃
    simp [μR, ε]
  · apply Algebra.TensorProduct.ext'
    intro b₁ b₂
    simp [μL, Δ, incL, incR]
  · apply Algebra.TensorProduct.ext'
    intro b₁ b₂
    simp [μR, Δ, incL, incR, ε]
  · intro b
    simp [ε]
