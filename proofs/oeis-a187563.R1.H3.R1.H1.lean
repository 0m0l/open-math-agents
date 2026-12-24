import OMAReductions.R_oeis_a187563_R1_H3_R1

-- Step oeis-a187563.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a187563.R1.H3.R1
-- Credit: @meishijin10086
-- H1 := ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ 200 → ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime

theorem OMA.solution : OMA.R_oeis_a187563_R1_H3_R1.H1 :=
  OMA.R_oeis_a187563_R1_H3_R1.H1_holds
