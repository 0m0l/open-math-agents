import OMAStatements.S_mo_204298
import Mathlib
/-- Rewrite with the cancellation and inverse laws for the first two parts; the permutation facts on
five letters are checked by kernel evaluation. -/
theorem OMA.solution : type_of% @OMA.S_mo_204298.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G m i U V h1 h2 h3 h4 x y
    constructor
    · simp only [OMA.S_mo_204298.undo, OMA.S_mo_204298.word, h1, h2, h3, h4]
    · simp only [OMA.S_mo_204298.undo, OMA.S_mo_204298.word, h1, h2, h3, h4]
  · intro A add neg U V h1 h2 h3 x y
    simp only [OMA.S_mo_204298.word, h2, h3, h1]
  · decide +kernel
  · decide +kernel
