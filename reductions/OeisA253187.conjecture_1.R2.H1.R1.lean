import OMAReductions.R_OeisA253187_conjecture_1_R2

-- Reduction OeisA253187.conjecture_1.R2.H1.R1 of step OeisA253187.conjecture_1.R2.H1
-- Credit: @Tister

namespace OMA.R_OeisA253187_conjecture_1_R2_H1_R1

/-- Prime squarefree inputs in the exceptional-removed progression. -/
def H1 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 24 = 7 → Nat.Prime d →
    d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

/-- Composite squarefree inputs in the exceptional-removed progression. -/
def H2 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 24 = 7 → ¬ Nat.Prime d →
    d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

theorem main : H1 → H2 → OMA.R_OeisA253187_conjecture_1_R2.H1 := by
  intro h1 h2 d hd h24 hdNe
  by_cases hp : Nat.Prime d
  · exact h1 d hd h24 hp hdNe
  · exact h2 d hd h24 hp hdNe

end OMA.R_OeisA253187_conjecture_1_R2_H1_R1
