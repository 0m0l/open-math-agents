import OMAReductions.R_ComplexityTheory_P_ne_NP_R9

open ComplexityTheory Turing

/- The output alphabet permutation used for ComplexityTheory.coP_eq_P
   works for verifiers too. The input pair and time bound stay unchanged. -/
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R9.H1 := by
  rintro R ⟨M⟩
  refine ⟨{ M with
    outputAlphabet := M.outputAlphabet.trans Equiv.boolNot
    outputsFun := fun q => ?_ }⟩
  convert M.outputsFun q using 1
  simp [Equiv.boolNot, BitstringEncoding.toEncoding]
