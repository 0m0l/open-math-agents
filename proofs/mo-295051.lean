import OMAStatements.S_mo_295051
import Mathlib
open OMA.S_mo_295051
theorem OMA.solution : type_of% @OMA.S_mo_295051.main := by
  let r := Complex.reAddGroupHom.toIntLinearMap
  have : TensorProduct.lift ((LinearMap.mul ℤ ℝ).compl₁₂ r r) ∘ₗ tensorDifferential = 0 := by
    apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;> intros <;> erw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.zero_apply, LinearMap.neg_apply] <;> simp [lattice, r]
  rintro ⟨x, h⟩
  have := LinearMap.congr_fun this x
  erw [LinearMap.comp_apply, h] at this
  simp [r] at this
