import OMAReductions.R_oeis_a232398_R1_H2_R1

-- Step oeis-a232398.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a232398.R1.H2.R1
-- Credit: @<handle>
-- H1 := ∀ n : ℕ, 50000 < n → n ≤ 50150 → ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m)

theorem OMA.solution : OMA.R_oeis_a232398_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a232398_R1_H2_R1.H1_holds
