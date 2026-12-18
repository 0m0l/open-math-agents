import OMAStatements.S_arxiv_1801_04214

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_04214.main) := by
  intro h
  have hsq : Squarefree (2 : ℤ) := by
    rw [← Int.squarefree_natAbs]; exact Nat.prime_two.squarefree
  have key := (h 3 2 2 0 1 Nat.prime_three le_rfl hsq).2 ⟨0, 0, by norm_num, by norm_num⟩
  rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff] at key
  simp [Zsqrtd.norm] at key
