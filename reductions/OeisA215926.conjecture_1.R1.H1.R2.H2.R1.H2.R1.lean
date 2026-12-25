import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1

/-!
Split tail 1 < b at b = 300.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → b ≤ 300 → (∀ p e : ℕ, p.Prime → b ≠ p ^ e) → ¬ 3 ∣ b → 1 + σ 1 (b ^ 2) = 2 * b ^ 2 → (∀ p : ℕ, p.Prime → p ∣ b ^ 2 → p ∣ 1 + σ 1 (b ^ 2 / p ^ (b ^ 2).factorization p)) → False

def H2 : Prop :=
  ∀ b : ℕ, Odd b → 300 < b → (∀ p e : ℕ, p.Prime → b ≠ p ^ e) → ¬ 3 ∣ b → 1 + σ 1 (b ^ 2) = 2 * b ^ 2 → (∀ p : ℕ, p.Prime → p ∣ b ^ 2 → p ∣ 1 + σ 1 (b ^ 2 / p ^ (b ^ 2).factorization p)) → False

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 b ho hb hpp h3 hsig hall
  by_cases hle : b ≤ 300
  · exact h1 b ho hb hle hpp h3 hsig hall
  · exact h2 b ho (by omega) hpp h3 hsig hall

end OMA.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1_H2_R1
