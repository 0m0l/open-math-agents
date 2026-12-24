import OMAReductions.R_ComplexityTheory_P_ne_NP_R15

-- Step ComplexityTheory.P_ne_NP.R15.H3: P is closed under complement (coP = P)
-- Credit: @TunaTuskW

open ComplexityTheory BitstringEncoding

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R15.H3 := by
  intro L ⟨M⟩
  let negEquiv : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet.trans negEquiv
    time := M.time
    outputsFun := fun x => ?_
  }⟩
  have h := M.outputsFun x
  have hout :
      List.map (M.outputAlphabet.trans negEquiv).invFun
          ((toEncoding (α := Bool)).encode (Lᶜ x)) =
      List.map M.outputAlphabet.invFun
          ((toEncoding (α := Bool)).encode (L x)) := by
    change List.map (fun b => M.outputAlphabet.symm (!b)) [!L x] =
      List.map M.outputAlphabet.symm [L x]
    simp
  simpa only [hout] using h
