import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H1_R1

/-!
Split tail 1 ≤ k at k = 10.
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 10 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (k : ℝ) * (primeGap n : ℝ) ≤ ((k : ℝ) + 1) * Real.log (Nat.nth Nat.Prime n : ℝ) ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 10 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (k : ℝ) * (primeGap n : ℝ) ≤ ((k : ℝ) + 1) * Real.log (Nat.nth Nat.Prime n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H1_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 10
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H1_R1_H2_R1
