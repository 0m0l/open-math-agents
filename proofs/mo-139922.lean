import OMAStatements.S_mo_139922
-- Order type via type_nat_lt and rfl; covering relation via Prod.Lex.toLex_covBy_toLex_iff.
theorem OMA.solution : type_of% @OMA.S_mo_139922.main :=
  ⟨by rw [sq, ← Ordinal.type_nat_lt]; rfl, fun _ _ _ _ => Prod.Lex.toLex_covBy_toLex_iff.trans (by simp; omega)⟩
