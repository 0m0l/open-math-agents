import OMAStatements.S_mo_230978

/-!
Source: https://mathoverflow.net/questions/230978
Credit: @Kay0k1

Four-point obstruction for the rank-two apartment model: any distance containing arbitrarily large l1 squares fails every uniform four-point hyperbolicity bound. Applies to product-tree flats, not a classification of higher rank groups.
-/

open OMA.S_mo_230978

theorem OMA.solution : type_of% @OMA.S_mo_230978.main := by
  rintro X d h ⟨δ, hd, hb⟩
  obtain ⟨a,b,c,e,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h (δ+1) (by linarith)
  specialize hb a b c e
  rw [h₁,h₂,h₃,h₄,h₅,h₆,max_self] at hb
  linarith
