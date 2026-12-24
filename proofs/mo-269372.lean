import OMAStatements.S_mo_269372
import Mathlib

open TensorProduct WithConv OMA.S_mo_269372

theorem OMA.solution : type_of% @OMA.S_mo_269372.main := by
  intro k H _ _ _ _ f
  have key : ∀ (g : Module.Dual k H) (t : H ⊗[k] H),
      LinearMap.mul' k k (TensorProduct.map f g t) =
        g ((TensorProduct.lid k H) (TensorProduct.map f LinearMap.id t)) := by
    intro g t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp [ha, hb]
  have key2 : ∀ (g : Module.Dual k H) (x : H),
      (toConv f * toConv g) x = g (regularComponent k H f x) := by
    intro g x
    exact key g (Coalgebra.comul x)
  constructor
  · unfold dualCoaction
    rw [LinearEquiv.symm_apply_eq]
    constructor
    · intro h x
      rw [h]; simp
    · intro h
      ext x
      rw [h x]; simp
  · constructor
    · intro h g
      ext x
      rw [key2, h x]
      simp [mul_comm]
    · intro h x
      rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
      intro g
      have h1 := key2 g x
      rw [h g] at h1
      rw [map_sub, ← h1]
      simp [mul_comm]
