import OMAReductions.R_oeis_a387947_R3_H1_R1

-- Step oeis-a387947.R3.H1.R1.H1: hypothesis H1 of reduction oeis-a387947.R3.H1.R1
-- Credit: @survexman
-- H1 := ∀ m : ℕ, 25 < m → m ≤ 350 → Odd m → (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) → ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a)

theorem OMA.solution : OMA.R_oeis_a387947_R3_H1_R1.H1 :=
  OMA.R_oeis_a387947_R3_H1_R1.H1_holds

