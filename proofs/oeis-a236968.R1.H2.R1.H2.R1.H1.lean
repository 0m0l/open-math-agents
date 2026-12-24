import OMAReductions.R_oeis_a236968_R1_H2_R1_H2_R1

-- Step oeis-a236968.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a236968.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 1501 < n → n ≤ 1651 →     ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime

theorem OMA.solution : OMA.R_oeis_a236968_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a236968_R1_H2_R1_H2_R1.H1_holds

