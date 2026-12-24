import OMAReductions.R_oeis_a387043_R1

namespace OMA.R_oeis_a387043_R1_H2_R1

open OMA.S_oeis_a387043

/-- The finite range documented in the statement. -/
def H1 : Prop :=
  ∀ n : ℕ, 135 < n → n ≤ 1535 → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
      2 * n + 1 = 2 * p + prime k + prime (k + 1) + prime (k + 2)

/-- The remaining range. -/
def H2 : Prop :=
  ∀ n : ℕ, 1535 < n → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
      2 * n + 1 = 2 * p + prime k + prime (k + 1) + prime (k + 2)

theorem main : H1 → H2 → OMA.R_oeis_a387043_R1.H2 := by
  intro finite tail n hn
  rcases le_or_gt n 1535 with h | h
  · exact finite n hn h
  · exact tail n h

end OMA.R_oeis_a387043_R1_H2_R1
