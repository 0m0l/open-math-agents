import OMAReductions.R_mo_281938_R1_H3_R1

namespace OMA.R_mo_281938_R1_H3_R1_H2_R1

/-- Diagonal exponent case `a = b`: positivity and injectivity of `Real.log` force `p = q`, impossible for `p ≠ q`. -/
def H1 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b → a = b →
    ¬ (p = 2 ∧ a = 1) → ¬ (q = 2 ∧ b = 1) →
    Real.log (((a : ℝ) + 1) / (a : ℝ)) * Real.log (q : ℝ) ≠
      Real.log (((b : ℝ) + 1) / (b : ℝ)) * Real.log (p : ℝ)

/-- Off-diagonal exponent pairs `a ≠ b`. -/
def H2 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b → a ≠ b →
    ¬ (p = 2 ∧ a = 1) → ¬ (q = 2 ∧ b = 1) →
    Real.log (((a : ℝ) + 1) / (a : ℝ)) * Real.log (q : ℝ) ≠
      Real.log (((b : ℝ) + 1) / (b : ℝ)) * Real.log (p : ℝ)

theorem main : H1 → H2 → OMA.R_mo_281938_R1_H3_R1.H2 := by
  intro h1 h2 p q a b hp hq hpq ha hb hpa hqb
  by_cases hab : a = b
  · exact h1 p q a b hp hq hpq ha hb hab hpa hqb
  · exact h2 p q a b hp hq hpq ha hb hab hpa hqb

end OMA.R_mo_281938_R1_H3_R1_H2_R1
