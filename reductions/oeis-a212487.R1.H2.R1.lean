import OMAReductions.R_oeis_a212487_R1

/-!
Split tail 6 < n at n = 306.
-/

namespace OMA.R_oeis_a212487_R1_H2_R1

open OMA.S_oeis_a212487

def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 306 → (0 < n →
    ∃ k : ℕ, 0 < k ∧ Nat.Prime ((5 ^ n + k) * 5 ^ n - 1) ∧
    Nat.Prime ((5 ^ n + k) * 5 ^ n + 1))

def H2 : Prop :=
  ∀ n : ℕ, 306 < n → (0 < n →
    ∃ k : ℕ, 0 < k ∧ Nat.Prime ((5 ^ n + k) * 5 ^ n - 1) ∧
    Nat.Prime ((5 ^ n + k) * 5 ^ n + 1))

theorem main : H1 → H2 → OMA.R_oeis_a212487_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 306
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a212487_R1_H2_R1
