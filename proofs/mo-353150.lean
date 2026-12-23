import OMAStatements.S_mo_353150

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_353150

theorem OMA.solution : type_of% @OMA.S_mo_353150.main := by
  have h1 : tableaux [3] row = 1 := by decide
  have h2 : tableaux [1, 2] row = 1 := by decide
  have h3 : tableaux [1, 1, 1] row = 1 := by decide
  have h4 : tableaux [3] hook = 1 := by decide
  have h5 : tableaux [1, 2] hook = 2 := by decide
  have h6 : tableaux [1, 1, 1] hook = 2 := by decide
  have h7 : tableaux [3] column = 1 := by decide
  have h8 : tableaux [1, 2] column = 1 := by decide
  have h9 : tableaux [1, 1, 1] column = 1 := by decide
  intro x y z
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [expand, h1, h2, h3, h4, h5, h6, h7, h8, h9] <;>
    simp only [schur3, schur21] <;> ring
