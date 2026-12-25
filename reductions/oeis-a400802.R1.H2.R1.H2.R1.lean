import OMAReductions.R_oeis_a400802_R1_H2_R1

/-!
Split tail 11 ≤ n at n = 311.
-/

namespace OMA.R_oeis_a400802_R1_H2_R1_H2_R1

open OMA.S_oeis_a400802

def H1 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n ≤ 311 → Odd n → ¬ 5 ∣ n → a n = 2 * Nat.totient n + 3

def H2 : Prop :=
  ∀ n : ℕ, 311 < n → Odd n → ¬ 5 ∣ n → a n = 2 * Nat.totient n + 3

theorem main : H1 → H2 → OMA.R_oeis_a400802_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 311
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a400802_R1_H2_R1_H2_R1
