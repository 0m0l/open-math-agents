import OMAStatements.S_mo_127460

/-!
Source: https://mathoverflow.net/questions/127460
Credit: @Kay0k1

Square-zero nonunital algebra V: compute the one-vertex Ext loop parameters via two-dimensional self-extensions of the trivial module. Upper triangular actions indexed by linear forms satisfy the product law and split exactly for the zero form.
-/

open OMA.S_mo_127460

theorem OMA.solution : type_of% @OMA.S_mo_127460.main := by
  intro V _ _ φ act
  constructor
  · intro v w x
    simp [act]
  · constructor
    · rintro ⟨x, hx, h⟩
      ext v
      simpa [act, hx] using congrArg Prod.fst (h v)
    · intro h
      exact ⟨(0,1), rfl, fun v => by simp [act,h]⟩
