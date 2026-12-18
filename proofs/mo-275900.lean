import OMAStatements.S_mo_275900

-- U = {-1} in R^1, f = proj 0, A = 1, b = 0, K = top: max over U is f(-1) = -1, but 0 lies in the
-- conic hull with f 0 = 0 > -1, so -1 is not the maximum of problem (1).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275900.main) := fun h =>
  absurd (((h 1 1 {-1} (.proj 0) 1 0 ⊤ (ne_of_apply_ne (· 1) (by simp)) one_ne_zero _).2
    ⟨⟨_, ⟨rfl, trivial⟩, rfl⟩, by simp⟩).2 ⟨0, ⟨zero_mem _, trivial⟩, rfl⟩) (by norm_num)
