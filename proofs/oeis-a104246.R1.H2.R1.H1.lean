import OMAReductions.R_oeis_a104246_R1_H2_R1

-- Step oeis-a104246.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a104246.R1.H2.R1
-- Credit: @TKainZero
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 450 → 1 ≤ n → ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n
-- The finite check (an explicit five-tetrahedral-number witness for each 301 ≤ n ≤ 450) is H1_holds in the parent reduction.

theorem OMA.solution : OMA.R_oeis_a104246_R1_H2_R1.H1 :=
  OMA.R_oeis_a104246_R1_H2_R1.H1_holds
