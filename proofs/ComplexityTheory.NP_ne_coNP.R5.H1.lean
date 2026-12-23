import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R5

open ComplexityTheory BitstringEncoding Turing

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R5.H1 := by
  intro R hR
  rcases hR with ⟨h⟩
  let notEquiv : Bool ≃ Bool := {
    toFun := fun b => !b
    invFun := fun b => !b
    left_inv := by intro b; cases b <;> rfl
    right_inv := by intro b; cases b <;> rfl
  }
  refine ⟨{
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet.trans notEquiv
    time := h.time
    outputsFun := ?_
  }⟩
  intro q
  simpa [ComplexityTheory.IsPolyTime, ComplexityTheory.IsPolyTimeWithEncoding,
    BitstringEncoding.toEncoding, notEquiv] using h.outputsFun q
