import OMAReductions.R_oeis_a257230_R2_H2_R1

-- Step oeis-a257230.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a257230.R2.H2.R1
-- Credit: @survexman
-- H1 := ∀ k : ℕ, 1000 < k → k ≤ 1150 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

theorem OMA.solution : OMA.R_oeis_a257230_R2_H2_R1.H1 := by
  exact OMA.R_oeis_a257230_R2_H2_R1.H1_holds

