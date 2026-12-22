import OMAStatements.S_mo_405424

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405424.main) := by
  apply (_ : (LinearEquiv.skewProd 1 1 (Algebra.linearMap _ _)).toAddEquiv ≠ .neg _) ∘ (·.unique _ _) ∘ (Nat.card_eq_two_iff' 0).1 <;> intro e <;> cases congr($e 1)
