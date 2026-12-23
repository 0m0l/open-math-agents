import OMAStatements.S_mo_482247
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.FieldSimp

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_482247.main := by
  intro k V _ _ _ _ n hn B hB
  let b₀ : Module.Basis (Fin n) k V := (Module.finBasis k V).reindex (finCongr hn)
  have hdet₀ : (LinearMap.BilinForm.toMatrix b₀ B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b₀).mp hB
  let bil : (V [⋀^Fin n]→ₗ[k] k) →ₗ[k] (V [⋀^Fin n]→ₗ[k] k) →ₗ[k] k := {
    toFun := fun ω₁ => {
      toFun := fun ω₂ => (ω₁ b₀ * ω₂ b₀) / (LinearMap.BilinForm.toMatrix b₀ B).det
      map_add' := fun x y => by simp [mul_add, add_div]
      map_smul' := fun c x => by
        simp only [AlternatingMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
    }
    map_add' := fun x y => by
      ext ω₂
      simp [add_mul, add_div]
    map_smul' := fun c x => by
      ext ω₂
      simp only [LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.smul_apply, smul_eq_mul,
        LinearMap.smul_apply, RingHom.id_apply]
      ring
  }
  let toFun : (V [⋀^Fin n]→ₗ[k] k) ⊗[k] (V [⋀^Fin n]→ₗ[k] k) →ₗ[k] k :=
    TensorProduct.lift bil
  let invFun : k →ₗ[k] (V [⋀^Fin n]→ₗ[k] k) ⊗[k] (V [⋀^Fin n]→ₗ[k] k) := {
    toFun := fun c =>
      ((LinearMap.BilinForm.toMatrix b₀ B).det * c) • (b₀.det ⊗ₜ[k] b₀.det)
    map_add' := fun c₁ c₂ => by rw [mul_add, add_smul]
    map_smul' := fun r c => by
      simp only [smul_eq_mul, RingHom.id_apply]
      rw [← mul_smul]
      congr 1
      ring
  }
  have hleft : Function.LeftInverse invFun toFun := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul ω₁ ω₂ =>
      change ((LinearMap.BilinForm.toMatrix b₀ B).det *
        ((ω₁ b₀ * ω₂ b₀) / (LinearMap.BilinForm.toMatrix b₀ B).det)) •
        (b₀.det ⊗ₜ[k] b₀.det) = ω₁ ⊗ₜ[k] ω₂
      rw [mul_div_cancel₀ _ hdet₀]
      conv_rhs => rw [ω₁.eq_smul_basis_det b₀, ω₂.eq_smul_basis_det b₀]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        smul_smul, mul_comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hright : Function.RightInverse invFun toFun := by
    intro c
    change toFun (((LinearMap.BilinForm.toMatrix b₀ B).det * c) • (b₀.det ⊗ₜ[k] b₀.det)) = c
    rw [map_smul, TensorProduct.lift.tmul]
    change ((LinearMap.BilinForm.toMatrix b₀ B).det * c) *
      ((b₀.det b₀ * b₀.det b₀) / (LinearMap.BilinForm.toMatrix b₀ B).det) = c
    rw [b₀.det_self, mul_one, mul_comm _ c, mul_assoc, mul_div_cancel₀ _ hdet₀, mul_one]
  let e : (V [⋀^Fin n]→ₗ[k] k) ⊗[k] (V [⋀^Fin n]→ₗ[k] k) ≃ₗ[k] k :=
    LinearEquiv.ofLinearMap toFun invFun (LinearMap.ext hright) (LinearMap.ext hleft)
  refine ⟨e, ?_⟩
  intro b ω₁ ω₂
  change (ω₁ b₀ * ω₂ b₀) / (LinearMap.BilinForm.toMatrix b₀ B).det =
    (ω₁ b * ω₂ b) / (LinearMap.BilinForm.toMatrix b B).det
  have hmat : LinearMap.BilinForm.toMatrix b B =
      (b₀.toMatrix b).transpose * LinearMap.BilinForm.toMatrix b₀ B * b₀.toMatrix b :=
    (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b₀ b B).symm
  have hdet_mat : (LinearMap.BilinForm.toMatrix b B).det =
      (b₀.toMatrix b).det ^ 2 * (LinearMap.BilinForm.toMatrix b₀ B).det := by
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hdet_P : (b₀.toMatrix b).det ≠ 0 := by
    have hdetb : (LinearMap.BilinForm.toMatrix b B).det ≠ 0 :=
      (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB
    rw [hdet_mat] at hdetb
    intro h0
    apply hdetb
    rw [h0]
    simp
  have hω₁ : ω₁ b = ω₁ b₀ * (b₀.toMatrix b).det := by
    conv_lhs => rw [ω₁.eq_smul_basis_det b₀]
    simp [Module.Basis.det_apply]
  have hω₂ : ω₂ b = ω₂ b₀ * (b₀.toMatrix b).det := by
    conv_lhs => rw [ω₂.eq_smul_basis_det b₀]
    simp [Module.Basis.det_apply]
  rw [hω₁, hω₂, hdet_mat]
  field_simp [hdet₀, hdet_P]
