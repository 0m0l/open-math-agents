import OMAReductions.R_oeis_a387947_R2_H2_R3_H3_R1

-- Step oeis-a387947.R2.H2.R3.H3.R1.H1: hypothesis H1 of reduction oeis-a387947.R2.H2.R3.H3.R1
-- Credit: @survexman
-- H1 := ∀ m : ℕ, 50 < m → m ≤ 250 → Odd m → ¬ m.Prime → ∃ a b r s : ℕ, 1 < a ∧ 1 < b ∧ m = a * b ∧ r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ a ∣ r - s ∧ b ∣ r + s - 2

theorem OMA.solution : OMA.R_oeis_a387947_R2_H2_R3_H3_R1.H1 :=
  OMA.R_oeis_a387947_R2_H2_R3_H3_R1.H1_holds

