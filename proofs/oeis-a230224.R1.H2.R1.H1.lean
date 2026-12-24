import OMAReductions.R_oeis_a230224_R1_H2_R1

-- Step oeis-a230224.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a230224.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 3000 < n → n ≤ 3150 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n

theorem OMA.solution : OMA.R_oeis_a230224_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a230224_R1_H2_R1.H1_holds
