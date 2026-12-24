import OMAStatements.S_mo_484469

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484469.main) := by
  intro h
  exact h ⟨fun n => if n = 0 then 0 else Order.succ 1, fun _ => 0, fun _ => True⟩
    0 1 zero_lt_one (Order.lt_succ 1) (fun _ => false) rfl trivial
