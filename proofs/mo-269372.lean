import OMAStatements.S_mo_269372
import Mathlib

open TensorProduct WithConv OMA.S_mo_269372

theorem OMA.aux_conv_mo_269372 (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    (f g : Module.Dual k H) (x : H) :
    (toConv f * toConv g) x = g (regularComponent k H f x) := by
  rw [LinearMap.convMul_apply]
  simp only [regularComponent, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  induction (Coalgebra.comul (R := k) x) using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

theorem OMA.solution : type_of% @OMA.S_mo_269372.main := by
  intro k H _ _ _ _ f
  constructor
  · unfold dualCoaction
    rw [LinearEquiv.symm_apply_eq]
    constructor
    · intro h x
      rw [h]
      rfl
    · intro h
      ext x
      rw [h x]
      rfl
  · constructor
    · intro h g
      ext x
      rw [OMA.aux_conv_mo_269372, h x, map_smul, smul_eq_mul, ofConv_smul,
        LinearMap.smul_apply, smul_eq_mul, mul_comm]
    · intro h x
      rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
      intro g
      have h1 := OMA.aux_conv_mo_269372 k H f g x
      rw [h g, ofConv_smul, LinearMap.smul_apply, smul_eq_mul] at h1
      rw [map_sub, map_smul, smul_eq_mul, ← h1]
      change g 1 * f x - f x * g 1 = 0
      ring
