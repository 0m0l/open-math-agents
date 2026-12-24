import OMAReductions.R_oeis_a249112_R2_H2_R1_H4_R1
import Mathlib

/-!
Split tail 17650 < n at n = 17950.
-/

namespace OMA.R_oeis_a249112_R2_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 17650 < n → n ≤ 17950 → 1 ≤ n → ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 17950 < n → 1 ≤ n → ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a249112_R2_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hn h1n
  by_cases hle : n ≤ 17950
  · exact h1 n hn hle h1n
  · exact h2 n (by omega) h1n

end OMA.R_oeis_a249112_R2_H2_R1_H4_R1_H2_R1
