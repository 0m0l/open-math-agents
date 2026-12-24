import OMAReductions.R_oeis_a248568_R1_H2_R1

-- Step oeis-a248568.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a248568.R1.H2.R1
-- Credit: @meishijin10086
-- H1 := ∀ p : ℕ, p.Prime → p ≤ 500 → ¬ (2 * p - 1).Prime → ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p

theorem OMA.solution : OMA.R_oeis_a248568_R1_H2_R1.H1 :=
  OMA.R_oeis_a248568_R1_H2_R1.H1_holds
