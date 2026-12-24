import OMAReductions.R_oeis_a047363_R1_H2_R1

-- Step oeis-a047363.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a047363.R1.H2.R1
-- Credit: @Stewasev
-- H1 := ∀ m : ℕ, 0 < m → (m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5) →     ∀ D : ℕ, ∃ M a : ℕ, 0 < M ∧       (∀ p : ℕ, p.Prime → p ∣ M → (a : ZMod p) ≠ 0 ∧         (a : ZMod p)^3 ≠ ↑(6*m) ∧ (a : ZMod p)^3 + ↑(6*m) ≠ 0) ∧       ∀ n : ℕ, n ≡ a [MOD M] → 6*m < n → ∀ r : ℕ, r.Prime → r ≤ D →         ∀ b : ℕ, n ≠ b^r ∧ n^3 - 6*m ≠ b^r ∧ n^3 + 6*m ≠ b^r

theorem OMA.solution : OMA.R_oeis_a047363_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a047363_R1_H2_R1.avoid_progression

