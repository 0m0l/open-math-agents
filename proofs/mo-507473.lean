import OMAStatements.S_mo_507473

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507473.main) := by
  intro h
  -- Instantiate at k = 1, n = 1. The first conjunct is (k = 1 → ...); apply rfl,
  -- take the left component (n = 1 → False), apply rfl: contradiction.
  have h11 := h 1 1 (by decide) (by decide)
  have step1 := h11.1 rfl
  exact step1.1 rfl
