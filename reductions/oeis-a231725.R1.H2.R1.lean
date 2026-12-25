import OMAReductions.R_oeis_a231725_R1

/-!
Split tail 3 < n at n = 303.
-/

namespace OMA.R_oeis_a231725_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 303 → 73 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n + k + 2 ^ k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → 73 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n + k + 2 ^ k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a231725_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a231725_R1_H2_R1
