import OMAStatements.S_mo_498857

open OMA.S_mo_498857

namespace OMA.P_mo_498857
open scoped TensorProduct

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

theorem keyL (x y : H ⊗[k] H) :
    ((LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H).rTensor H)
      (leg13 k H x * leg23 k H y) = ((HopfAlgebra.antipode k).rTensor H x) * y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [add_mul, map_add, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [mul_add, map_add, hy, hy']
    | tmul c d => simp [leg13, leg23]

theorem keyR (x y : H ⊗[k] H) :
    ((LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H).rTensor H)
      (leg13 k H x * leg23 k H y) = x * ((HopfAlgebra.antipode k).rTensor H y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [add_mul, map_add, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [mul_add, map_add, hy, hy']
    | tmul c d => simp [leg13, leg23]

theorem unitL (x : k ⊗[k] H) :
    ((Algebra.linearMap k H).rTensor H) x = (1 : H) ⊗ₜ[k] (TensorProduct.lid k H x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [map_add, hx, hx', TensorProduct.tmul_add]
  | tmul c h => simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem counitPart (R : H ⊗[k] H)
    (h2 : TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H R) = 1) :
    (((Algebra.linearMap k H) ∘ₗ Coalgebra.counit).rTensor H) R = 1 := by
  rw [LinearMap.rTensor_comp_apply, unitL, h2, Algebra.TensorProduct.one_def]

end OMA.P_mo_498857

open OMA.P_mo_498857 in
theorem OMA.solution : type_of% @OMA.S_mo_498857.main := by
  intro k H _ _ _ R h1 h2
  have hc := counitPart R h2
  have eL := congrArg
    ((LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H).rTensor H) h1
  have eR := congrArg
    ((LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H).rTensor H) h1
  rw [keyL] at eL
  rw [keyR] at eR
  rw [← LinearMap.rTensor_comp_apply, LinearMap.comp_assoc,
    HopfAlgebra.mul_antipode_rTensor_comul, hc] at eL
  rw [← LinearMap.rTensor_comp_apply, LinearMap.comp_assoc,
    HopfAlgebra.mul_antipode_lTensor_comul, hc] at eR
  exact ⟨⟨R, (HopfAlgebra.antipode k).rTensor H R, eR.symm, eL.symm⟩, rfl⟩
