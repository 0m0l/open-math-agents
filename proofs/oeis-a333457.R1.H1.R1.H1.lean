import OMAReductions.R_oeis_a333457_R1_H1_R1

-- Step oeis-a333457.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a333457.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, n ≤ 6 → ∃ r b : ℕ,     n ≤ ((Icc (100 * (b + 1)) (10 ^ b)).filter fun p => p.Prime ∧ (Nat.digits 10 p).sum = 10 ^ r).card

theorem OMA.solution : OMA.R_oeis_a333457_R1_H1_R1.H1 :=
  OMA.R_oeis_a333457_R1_H1_R1.H1_holds
