import OMAReductions.R_oeis_a260928_R1_H2_R1

-- Step oeis-a260928.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a260928.R1.H2.R1
-- Credit: @<handle>
-- H1 := ∀ p : ℕ, p.Prime → 1000 < p → p ≤ 1600 → ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1

theorem OMA.solution : OMA.R_oeis_a260928_R1_H2_R1.H1 :=
  OMA.R_oeis_a260928_R1_H2_R1.H1_holds
