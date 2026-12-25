import OMAReductions.R_oeis_a237531_R1

/-!
Split tail 5 < n at n = 305.
-/

namespace OMA.R_oeis_a237531_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 305 → 1005 < n →
    ∃ k : ℕ, 0 < k ∧ 2 * k < n ∧ Nat.Prime (Nat.totient (k * (n - k)) - 1) ∧
        Nat.Prime (Nat.totient (k * (n - k)) + 1)

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → 1005 < n →
    ∃ k : ℕ, 0 < k ∧ 2 * k < n ∧ Nat.Prime (Nat.totient (k * (n - k)) - 1) ∧
        Nat.Prime (Nat.totient (k * (n - k)) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a237531_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 305
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a237531_R1_H2_R1
