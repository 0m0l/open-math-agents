import OMAStatements.S_mo_149880
import Mathlib

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_149880.main := by
  intro Z V _ _ _ _ c K h
  let i : V →ₗ[ℚ] TensorProduct ℤ ℚ V :=
    (TensorProduct.mk ℤ ℚ V 1).toAddMonoidHom.toRatLinearMap
  have hi : Function.Surjective i := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero i⟩
    | tmul a v =>
      refine ⟨a • v, ?_⟩
      rw [map_smul]
      change a • ((1 : ℚ) ⊗ₜ[ℤ] v) = _
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u + v, map_add i u v⟩
  letI := Module.Finite.of_surjective i hi
  let f := (QuotientAddGroup.kerLift c).toIntLinearMap
  have hf : Function.Injective (f.baseChange ℚ) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) f
      (QuotientAddGroup.kerLift_injective c)
  letI := Module.Finite.of_injective (f.baseChange ℚ) hf
  let g := (QuotientAddGroup.lift c.ker (QuotientAddGroup.mk' K)
    (by rw [QuotientAddGroup.ker_mk']; exact h)).toIntLinearMap
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective K y
    exact ⟨QuotientAddGroup.mk' c.ker z, rfl⟩
  have hs := LinearMap.baseChange_surjective ℚ hg
  exact ⟨Module.Finite.of_surjective _ hs,
    (LinearMap.finrank_le_finrank_of_surjective hs).trans
      ((LinearMap.finrank_le_finrank_of_injective hf).trans
        (LinearMap.finrank_le_finrank_of_surjective hi))⟩
