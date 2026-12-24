import OMAReductions.R_oeis_a154258_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a154258.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a154258.R1.H2.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 470 < n → n ≤ 620 → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n

theorem OMA.solution : OMA.R_oeis_a154258_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a154258_R1_H2_R1_H2_R1_H2_R1.H1_holds
