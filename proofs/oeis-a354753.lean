import OMAStatements.S_oeis_a354753

open OMA.S_oeis_a354753

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a354753.main) := by
  intro h
  have h2 : (2 : ℕ) ∈ {n : ℕ | 0 < n} := by simp
  have h3 : (3 : ℕ) ∈ {n : ℕ | 0 < n} := by simp
  have he : term 2 = term 3 := by decide
  have hc : (2 : ℕ) = 3 := h.2.1 h2 h3 he
  exact (by decide : (2 : ℕ) ≠ 3) hc
