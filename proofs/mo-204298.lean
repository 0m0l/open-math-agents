import OMAStatements.S_mo_204298
import Mathlib

open OMA.S_mo_204298 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_204298.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G m i U V h1 h2 h3 h4 x y
    simp only [undo, word]
    constructor
    · rw [h2, h3, h1, h4]
    · rw [h3, h2, h4, h1]
  · intro A add neg U V h1 h2 h3 x y
    simp only [word]
    rw [h2, h1, h3]
  · decide
  · decide
