import OMAStatements.S_oeis_a342401

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a342401.main) := by
  intro h
  have hmem : (0 : ℕ) ∈ {k : ℕ | OMA.S_oeis_a342401.han k ∧ k ≠ 3 ∧ k ≠ 10} := by
    refine ⟨fun m _ hm => by omega, by decide, by decide⟩
  rw [← h] at hmem
  exact absurd hmem.1 (by omega)
