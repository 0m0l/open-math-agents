import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2

-- Reduction Erdos677.erdos_677.R1.H4.R2.H2.R1 of step Erdos677.erdos_677.R1.H4.R2.H2
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Reference: https://github.com/Ethan-prog-netizen/erdos-677-tier1-v3
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677 (2-adic gap condition, `k ≥ 5`): split by length `k`

This reduction splits `Erdos677.erdos_677.R1.H4.R2.H2` into the three small fixed lengths
`k = 5`, `k = 6`, `k = 7` and the uniform tail `k ≥ 8`, preserving all 2-adic hit hypotheses.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R1

/-- Length `k = 5` case of the 2-adic gap separation statement. -/
def H1 : Prop :=
  ∀ n m e : ℕ, n + 5 ≤ m →
    let q := 2 ^ e
    let B := 2 ^ (e + 1)
    let hits := fun (s d : ℕ) => s / d < (s + 5) / d
    5 < B → hits n q → hits m q → ¬ hits n B → ¬ hits m B →
    (n + 5) / B + 2 ≤ m / B →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧ (hits n (p ^ a) ↔ ¬ hits m (p ^ a))

/-- Length `k = 6` case of the 2-adic gap separation statement. -/
def H2 : Prop :=
  ∀ n m e : ℕ, n + 6 ≤ m →
    let q := 2 ^ e
    let B := 2 ^ (e + 1)
    let hits := fun (s d : ℕ) => s / d < (s + 6) / d
    6 < B → hits n q → hits m q → ¬ hits n B → ¬ hits m B →
    (n + 6) / B + 2 ≤ m / B →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧ (hits n (p ^ a) ↔ ¬ hits m (p ^ a))

/-- Length `k = 7` case of the 2-adic gap separation statement. -/
def H3 : Prop :=
  ∀ n m e : ℕ, n + 7 ≤ m →
    let q := 2 ^ e
    let B := 2 ^ (e + 1)
    let hits := fun (s d : ℕ) => s / d < (s + 7) / d
    7 < B → hits n q → hits m q → ¬ hits n B → ¬ hits m B →
    (n + 7) / B + 2 ≤ m / B →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧ (hits n (p ^ a) ↔ ¬ hits m (p ^ a))

/-- Uniform tail `k ≥ 8` of the 2-adic gap separation statement. -/
def H4 : Prop :=
  ∀ n m k e : ℕ, 8 ≤ k → n + k ≤ m →
    let q := 2 ^ e
    let B := 2 ^ (e + 1)
    let hits := fun (s d : ℕ) => s / d < (s + k) / d
    k < B → hits n q → hits m q → ¬ hits n B → ¬ hits m B →
    (n + k) / B + 2 ≤ m / B →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧ (hits n (p ^ a) ↔ ¬ hits m (p ^ a))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R1_H4_R2.H2 := by
  intro h1 h2 h3 h4 n m k e hk hmn q B hits hB hnq hmq hnB hmB hgap
  by_cases h5 : k = 5
  · subst h5; exact h1 n m e hmn hB hnq hmq hnB hmB hgap
  · by_cases h6 : k = 6
    · subst h6; exact h2 n m e hmn hB hnq hmq hnB hmB hgap
    · by_cases h7 : k = 7
      · subst h7; exact h3 n m e hmn hB hnq hmq hnB hmB hgap
      · exact h4 n m k e (by omega) hmn hB hnq hmq hnB hmB hgap

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R1
