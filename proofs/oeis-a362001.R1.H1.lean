import OMAReductions.R_oeis_a362001_R1

-- Step oeis-a362001.R1.H1: hypothesis H1 of reduction oeis-a362001.R1
-- Credit: @koolkao
-- H1 := ∀ k ∈ Finset.Icc 328 350, (Nat.digits 10 (k ^ 2)).Sublist (Nat.digits 10 (2 ^ k))
-- Proof: the 23 cases are decided by the kernel (the sublist relation on lists of naturals is decidable).

theorem OMA.solution : OMA.R_oeis_a362001_R1.H1 := by
  unfold OMA.R_oeis_a362001_R1.H1
  decide +kernel
