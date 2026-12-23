import OMAReductions.R_Erdos1003_erdos_1003_R2

/-! A nonempty set of naturals that is bounded above has a largest element; amplifying that
element gives a larger member, a contradiction. So the solution set is unbounded, hence infinite. -/

open scoped Nat

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R2.H3 := by
  intro hseed hamp
  apply Set.infinite_of_not_bddAbove
  intro hbdd
  obtain ⟨n, hn⟩ := hseed
  have hmem := Nat.sSup_mem ⟨n, hn⟩ hbdd
  obtain ⟨m, hm, hmS⟩ := hamp _ hmem
  have hle := le_csSup hbdd hmS
  omega
