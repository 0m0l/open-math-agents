import OMAStatements.S_mo_439500
/- Source: https://mathoverflow.net/questions/439500
Credit: @Kay0k1
PSP for countable unions of closed sets in the real line, using the condensation-point theorem. A low descriptive complexity case in ZFC, not a large cardinal bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439500.main := by
  intro F hc hu
  have ex : ∃ n, ¬ (F n).Countable := by
    by_contra! h
    exact hu (Set.countable_iUnion h)
  obtain ⟨n, hn⟩ := ex
  obtain ⟨P, hp, hne, hsub⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable (hc n) hn
  exact ⟨P, hp, hne, hsub.trans (Set.subset_iUnion F n)⟩
