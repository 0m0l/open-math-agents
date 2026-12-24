import OMAStatements.S_mo_470315
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_470315.main := by
  intro G k M _ _ _ _
  let eM : G → (M ≃+ M) := fun g =>
    { toFun := fun m => g • m
      invFun := fun m => g⁻¹ • m
      left_inv := fun m => inv_smul_smul g m
      right_inv := fun m => smul_inv_smul g m
      map_add' := fun a b => smul_add g a b }
  let φ : G →* (AddMonoidAlgebra k M ≃ₐ[k] AddMonoidAlgebra k M) :=
    { toFun := fun g => AddMonoidAlgebra.domCongr k k (eM g)
      map_one' := by
        ext m
        simp [eM]
      map_mul' := fun g h => by
        ext m
        simp [eM, mul_smul] }
  refine ⟨φ, fun g m r => ?_⟩
  simp [φ, eM]
