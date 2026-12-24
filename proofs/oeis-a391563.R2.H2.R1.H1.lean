import OMAReductions.R_oeis_a391563_R2_H2_R1

-- Step oeis-a391563.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a391563.R2.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 11 < n → n ≤ 170 → Odd n → ¬ (n - 2).Prime →     ∃ p r : ℕ, p.Prime ∧ r.Prime ∧       p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem OMA.solution : OMA.R_oeis_a391563_R2_H2_R1.H1 := by
  exact OMA.R_oeis_a391563_R2_H2_R1.H1_holds

