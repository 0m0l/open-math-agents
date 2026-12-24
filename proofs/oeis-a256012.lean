import OMAStatements.S_oeis_a256012

-- Based on AlphaProof Nexus and PRs #25436 (@ceejcake) and #48682 (@nikkkitp).
-- The linear constraints on the two summands form a Presburger problem.

theorem OMA.solution : type_of% @OMA.S_oeis_a256012.main := by
  intro n hn
  have ns (k : ℕ) (h : 4 ∣ k ∨ 9 ∣ k) : ¬ Squarefree k := by
    intro s
    rcases h with h|h
    · exact absurd (Nat.isUnit_iff.mp (s 2 h)) (by decide)
    · exact absurd (Nat.isUnit_iff.mp (s 3 h)) (by decide)
  obtain ⟨x,hx,hy,hne,h1,h2⟩ : ∃ x, 0 < x ∧ x < n ∧ x ≠ n-x ∧
      (4 ∣ x ∨ 9 ∣ x) ∧ (4 ∣ n-x ∨ 9 ∣ n-x) := by
    by_cases h : n = 27
    · exact ⟨9, by omega⟩
    by_cases k : 4 ∣ n
    · exact ⟨4, by omega⟩
    exact ⟨9*(n%4), by omega⟩
  exact Finset.card_pos.2 ⟨{x,n-x}, by
    simp [Finset.insert_subset_iff,Finset.sum_pair hne,ns x h1,ns _ h2]; omega⟩
