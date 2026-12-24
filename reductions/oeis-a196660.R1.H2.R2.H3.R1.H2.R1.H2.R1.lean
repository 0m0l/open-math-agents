import OMAReductions.R_oeis_a196660_R1_H2_R2_H3_R1_H2_R1
import Mathlib

/-!
Split tail 1301 < n at n = 1601.
-/

namespace OMA.R_oeis_a196660_R1_H2_R2_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1301 < n → n ≤ 1601 → Nat.Prime (n - 1) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n

def H2 : Prop :=
  ∀ n : ℕ, 1601 < n → Nat.Prime (n - 1) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hn hp
  by_cases hle : n ≤ 1601
  · exact h1 n hn hle hp
  · exact h2 n (by omega) hp

end OMA.R_oeis_a196660_R1_H2_R2_H3_R1_H2_R1_H2_R1
