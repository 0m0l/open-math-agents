import OMAReductions.R_oeis_a391938_R1

-- Step oeis-a391938.R1.H2: hypothesis H2 of reduction oeis-a391938.R1
-- Credit: @circular-reference-101
-- H2 := ∀ k : ℕ, 1 ≤ k → k ≠ 5 → (NoPP k ∧ k < A373842 k → IsTerm k)

theorem OMA.solution : OMA.R_oeis_a391938_R1.H2 := by
  intro k _ _ h
  exact ⟨h.1, h.2.le⟩
