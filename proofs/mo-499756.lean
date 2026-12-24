import OMAStatements.S_mo_499756
import Mathlib.LinearAlgebra.TensorProduct.Tower

open TensorProduct.AlgebraTensorModule

theorem OMA.solution : type_of% @OMA.S_mo_499756.main := by
  intro A B K L E
  intros
  refine ⟨(cancelBaseChange A B L L E).trans (cancelBaseChange A K L L E).symm, ?_⟩
  intro l b x
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, cancelBaseChange_tmul,
    cancelBaseChange_tmul, one_smul, Algebra.smul_def, mul_comm]
