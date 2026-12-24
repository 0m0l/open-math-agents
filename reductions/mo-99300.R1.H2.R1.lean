import OMAReductions.R_mo_99300_R1

namespace OMA.R_mo_99300_R1_H2_R1

/-- Intermediate constant range (`1 / 500 ≤ c < 1 / 290`). -/
def H1 : Prop :=
  ∀ c : ℝ, (1 : ℝ) / 500 ≤ c → c < (1 : ℝ) / 290 → ∃ p q : ℤ, q ≠ 0 ∧
    |Real.pi - (p : ℝ) / (q : ℝ)| < c / (q : ℝ) ^ 2

/-- Small constant range (`0 < c < 1 / 500`). -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c < (1 : ℝ) / 500 → ∃ p q : ℤ, q ≠ 0 ∧
    |Real.pi - (p : ℝ) / (q : ℝ)| < c / (q : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_mo_99300_R1.H2 := by
  intro h1 h2 c hc hlt
  by_cases h500 : (1 : ℝ) / 500 ≤ c
  · exact h1 c h500 hlt
  · exact h2 c hc (lt_of_not_ge h500)

end OMA.R_mo_99300_R1_H2_R1
