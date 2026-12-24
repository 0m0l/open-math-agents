import OMAReductions.R_opg_p_vs_bpp_R1_H2_R1
import Mathlib

open Computability Turing

theorem OMA.solution : OMA.R_opg_p_vs_bpp_R1_H2_R1.H3 := by
  rintro D ⟨c⟩
  exact ⟨{
    tm := c.tm
    inputAlphabet := c.inputAlphabet
    outputAlphabet := c.outputAlphabet.trans
      { toFun := Bool.not
        invFun := Bool.not
        left_inv := Bool.not_not
        right_inv := Bool.not_not }
    time := c.time
    outputsFun := fun w => by
      have h := c.outputsFun w
      simpa [encodingBoolBool, encodeBool, Equiv.trans_apply] using h
  }⟩
