import OMAReductions.R_oeis_a328033_R1

/-!
Split tail 2 < k at k = 20.
-/

namespace OMA.R_oeis_a328033_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 2 < k → k ≤ 20 → ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ¬ 2 ∣ m ∧ ∀ p a : ℕ, p.Prime → 0 < a → p ^ a ∣ m → p ∣ k ^ m + (k - 1) ∧ p ^ a ∣ (k - 1) ^ (p - 1) - 1

def H2 : Prop :=
  ∀ k : ℕ, 20 < k → ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ¬ 2 ∣ m ∧ ∀ p a : ℕ, p.Prime → 0 < a → p ^ a ∣ m → p ∣ k ^ m + (k - 1) ∧ p ^ a ∣ (k - 1) ^ (p - 1) - 1

theorem main : H1 → H2 → OMA.R_oeis_a328033_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 20
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a328033_R1_H2_R1
