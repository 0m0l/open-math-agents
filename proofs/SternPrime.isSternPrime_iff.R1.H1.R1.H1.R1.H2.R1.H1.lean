import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R1_H1_R1_H2_R1

-- Step SternPrime.isSternPrime_iff.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction SternPrime.isSternPrime_iff.R1.H1.R1.H1.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ q : ℕ, 2047 < q → q ≤ 2647 → q.Prime → q % 3 = 2 → ∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ q = p + 18 * b ^ 2

theorem OMA.solution : OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H1_R1_H2_R1.H1 := by
  exact OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H1_R1_H2_R1.H1_holds

