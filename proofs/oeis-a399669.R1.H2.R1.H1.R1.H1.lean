import OMAReductions.R_oeis_a399669_R1_H2_R1_H1_R1

-- Step oeis-a399669.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a399669.R1.H2.R1.H1.R1
-- Credit: @Survex
-- H1 := ∀ n : ℕ, 8000 < n → n ≤ 8150 → n%3 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < p ∧ 5 < q ∧ p+q = 2*n+2
-- The reduction file proves this range table itself (theorem H1_holds).

theorem OMA.solution : OMA.R_oeis_a399669_R1_H2_R1_H1_R1.H1 :=
  OMA.R_oeis_a399669_R1_H2_R1_H1_R1.H1_holds
