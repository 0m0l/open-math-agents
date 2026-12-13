import OMAStatements.S_mo_295051
import Mathlib

open OMA.S_mo_295051
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_295051.main := by
  let r : ℂ →ₗ[ℤ] ℝ := Complex.reAddGroupHom.toIntLinearMap
  let f := TensorProduct.lift (LinearMap.mul ℤ ℝ) ∘ₗ TensorProduct.map r r
  have hf (a b : ℂ) : f (a ⊗ₜ b) = a.re * b.re := rfl
  have hr (n : ℤ) : (lattice 1 n).re = 0 := by simp [lattice, Complex.mul_re]
  have h₁ (x : ℤ ⊗[ℤ] ℂ) : f (TensorProduct.map (lattice 1) LinearMap.id x) = 0 := by
    induction x using TensorProduct.induction_on <;> simp_all [hf, hr]
  have h₂ (x : ℂ ⊗[ℤ] ℤ) : f (TensorProduct.map LinearMap.id (lattice 1) x) = 0 := by
    induction x using TensorProduct.induction_on <;> simp_all [hf, hr]
  rintro ⟨⟨x, y⟩, h⟩
  have hh := congrArg f h
  erw [LinearMap.coprod_apply, LinearMap.neg_apply] at hh
  simp [h₁, h₂, hf] at hh
