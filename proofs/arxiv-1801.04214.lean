import OMAStatements.S_arxiv_1801_04214

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_04214.main) := by
  intro h
  have := (h 3 2 1 0 1 Nat.prime_three le_rfl (by simp)).2 ⟨0, 0, by simp, by simp⟩
  rw [Zsqrtd.isUnit_iff_norm_isUnit] at this
  simp [Zsqrtd.norm_def] at this
  have := Int.isUnit_iff.mp this
  omega
