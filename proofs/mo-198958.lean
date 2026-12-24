import OMAStatements.S_mo_198958
import Mathlib.RingTheory.TensorProduct.Maps

open scoped TensorProduct
open Algebra.TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_198958.main := by
  intro A B _ _ _
  let ε : B ⊗[A] B →ₐ[A] B :=
    lift (AlgHom.id A B) (AlgHom.id A B) (fun _ _ => Commute.all ..)
  let Δ : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B) :=
    Algebra.TensorProduct.map (AlgHom.id A B) includeRight
  let μL : B ⊗[A] (B ⊗[A] B) →ₐ[A] B ⊗[A] B :=
    lift includeLeft (AlgHom.id A (B ⊗[A] B)) (fun _ _ => Commute.all ..)
  let μR : B ⊗[A] (B ⊗[A] B) →ₐ[A] B ⊗[A] B :=
    Algebra.TensorProduct.map (AlgHom.id A B) ε
  have hL (x y z : B) : μL (x ⊗ₜ[A] (y ⊗ₜ[A] z)) = (x * y) ⊗ₜ[A] z := by
    simp [μL, tmul_mul_tmul]
  refine ⟨ε, Δ, μL, μR, fun _ _ => rfl, fun _ _ => rfl, hL, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · apply AlgHom.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [Δ, hL]
    | add x y hx hy => simp only [map_add, hx, hy]
  · apply AlgHom.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [Δ, μR, ε]
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro b
    simp [ε]
