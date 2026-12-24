import OMAReductions.R_mse_2410720_R2

namespace OMA.R_mse_2410720_R2_H2_R1

/-- Residue class `n % 3 = 0` of `mse-2410720.R2.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 0 → 1000 < n → Even n →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = a + b ∧ 2 ∣ a ^ 2 + b ^ 2 ∧
      ((a ^ 2 + b ^ 2) / 2).Prime

/-- Residue class `n % 3 = 1` of `mse-2410720.R2.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → 1000 < n → Even n →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = a + b ∧ 2 ∣ a ^ 2 + b ^ 2 ∧
      ((a ^ 2 + b ^ 2) / 2).Prime

/-- Residue class `n % 3 = 2` of `mse-2410720.R2.H2`. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 3 = 2 → 1000 < n → Even n →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = a + b ∧ 2 ∣ a ^ 2 + b ^ 2 ∧
      ((a ^ 2 + b ^ 2) / 2).Prime

theorem main : H1 → H2 → H3 → OMA.R_mse_2410720_R2.H2 := by
  intro h1 h2 h3 n
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · exact h1 n hm
  · exact h2 n hm
  · exact h3 n hm

end OMA.R_mse_2410720_R2_H2_R1
