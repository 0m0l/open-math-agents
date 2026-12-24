import OMAStatements.S_mo_499756
import Mathlib

open scoped TensorProduct

/-- Both sides are canonically `L ⊗[A] E` by cancelling the intermediate base change; compose the two cancellation equivalences. -/
theorem OMA.solution : type_of% @OMA.S_mo_499756.main := by
  intro A B K L E _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨(TensorProduct.AlgebraTensorModule.cancelBaseChange A B L L E).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A K L L E).symm, ?_⟩
  intro l b x
  simp [Algebra.smul_def, mul_comm]
