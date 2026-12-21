import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R12

-- Reused by lts-wiki: OMA.R_ComplexityTheory_NP_ne_coNP_R12.H1 states the same proposition as OMA.R_ComplexityTheory_NP_ne_coNP_R5.H1,
-- solved in proofs/ComplexityTheory.NP_ne_coNP.R5.H1.lean (LTS c7000cd). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7000cd944e48f2bb072a84fc2c552358ceb6804/proofs/ComplexityTheory.NP_ne_coNP.R5.H1.lean (via LTS Wiki)

open ComplexityTheory BitstringEncoding Turing

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R12.H1 := by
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
