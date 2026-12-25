import OMAReductions.R_oeis_a219864_R2

/-!
Split tail 7 < n at n = 307.
-/

namespace OMA.R_oeis_a219864_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 7 < n → n ≤ 307 → Odd n →
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ Nat.Prime (2 * p * q + 1)

def H2 : Prop :=
  ∀ n : ℕ, 307 < n → Odd n →
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ Nat.Prime (2 * p * q + 1)

theorem main : H1 → H2 → OMA.R_oeis_a219864_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 307
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a219864_R2_H2_R1
