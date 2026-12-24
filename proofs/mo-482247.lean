import OMAStatements.S_mo_482247
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.Ring

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_482247.main := by
  intro k V _ _ _ _ n hn B hB
  let a := Module.finBasisOfFinrankEq k V hn
  let D := (LinearMap.BilinForm.toMatrix a B).det
  have hD : D ≠ 0 := by
    unfold D
    rwa [← Matrix.nondegenerate_iff_det_ne_zero,
      LinearMap.BilinForm.nondegenerate_toMatrix_iff]
  let ev : (V [⋀^Fin n]→ₗ[k] k) ≃ₗ[k] k :=
    { toFun := fun f => f a
      invFun := fun x => x • a.det
      left_inv := fun f => (f.eq_smul_basis_det a).symm
      right_inv := fun x => by simp [Module.Basis.det_self]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let scale : k ≃ₗ[k] k :=
    { toFun := fun x => x / D
      invFun := fun x => x * D
      left_inv := fun x => div_mul_cancel₀ x hD
      right_inv := fun x => mul_div_cancel_right₀ x hD
      map_add' := fun x y => add_div x y D
      map_smul' := fun x y => mul_div_assoc x y D }
  refine ⟨((TensorProduct.congr ev ev).trans (TensorProduct.lid k k)).trans scale, ?_⟩
  intro b f g
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul]
  change f a * g a / D = _
  have he (w : V [⋀^Fin n]→ₗ[k] k) : w b = w a * a.det b :=
    congrArg (fun u : V [⋀^Fin n]→ₗ[k] k => u b) (w.eq_smul_basis_det a)
  have hg : (LinearMap.BilinForm.toMatrix b B).det = a.det b * D * a.det b := by
    rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix a b B,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    rfl
  rw [he f, he g, hg]
  have h := (a.isUnit_det b).ne_zero
  apply (div_eq_div_iff hD (mul_ne_zero (mul_ne_zero h hD) h)).mpr
  ring
