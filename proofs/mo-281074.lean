import OMAStatements.S_mo_281074

-- Problem: mo-281074 (statement written in this run, statements/mo-281074.lean)
-- Credit: @julianibarz

theorem OMA.solution : type_of% @OMA.S_mo_281074.main := by
  refine ⟨1, by norm_num, ?_⟩
  rw [Nat.primeCounting_one]
  have hcard : 1 ≤ OMA.S_mo_281074.rhoStar 1 := by
    unfold OMA.S_mo_281074.rhoStar
    apply le_csSup
    · refine ⟨(Finset.Icc 1 1 : Finset ℕ).card, ?_⟩
      rintro k ⟨S, hS, _, rfl⟩
      exact Finset.card_le_card hS
    · refine ⟨{1}, by simp, ?_, by simp⟩
      intro n hn
      refine ⟨0, ?_⟩
      intro s hs hmod
      have hs' : s = 1 := Finset.mem_singleton.mp hs
      subst s
      change 1 % n = 0 % n at hmod
      simp [Nat.mod_eq_of_lt (show 1 < n from hn)] at hmod
  exact hcard
