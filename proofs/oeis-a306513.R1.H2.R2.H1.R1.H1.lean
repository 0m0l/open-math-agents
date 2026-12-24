import OMAReductions.R_oeis_a306513_R1_H2_R2_H1_R1

-- Step oeis-a306513.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a306513.R1.H2.R2.H1.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 500 → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

theorem OMA.solution : OMA.R_oeis_a306513_R1_H2_R2_H1_R1.H1 :=
  OMA.R_oeis_a306513_R1_H2_R2_H1_R1.H1_holds
