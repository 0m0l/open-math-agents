import OMAReductions.R_oeis_a235934_R1

-- Step oeis-a235934.R1.H1: hypothesis H1 of reduction oeis-a235934.R1
-- Credit: @sdphadke
-- H1 := (∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p ∈ S) → S.Infinite

theorem OMA.solution : OMA.R_oeis_a235934_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hp, hpS⟩ := h (a + 1)
  exact ⟨p, hpS, by omega⟩
