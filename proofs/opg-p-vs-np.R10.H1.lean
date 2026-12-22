import OMAReductions.R_opg_p_vs_np_R10
import Mathlib

theorem OMA.solution : OMA.R_opg_p_vs_np_R10.H1 := by
  intro L ⟨c⟩
  let boolNotEquiv : Bool ≃ Bool :=
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  refine ⟨{ c with
    outputAlphabet := c.outputAlphabet.trans boolNotEquiv
    outputsFun := ?_ }⟩
  intro x
  have h := c.outputsFun x
  simpa [boolNotEquiv, Computability.encodeBool, Equiv.trans_apply] using h
