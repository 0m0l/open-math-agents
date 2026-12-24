import OMAReductions.R_oeis_a308411_R1

/-!
Split tail 225 < n at n = 500.
-/

namespace OMA.R_oeis_a308411_R1_H2_R1

open OMA.S_oeis_a308411

def H1 : Prop :=
  ∀ n : ℕ, 225 < n → n ≤ 500 → ∃ i j k : ℕ, 0 < k ∧ (n : ℤ) = 2 ^ i * 3 ^ j + s k

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → ∃ i j k : ℕ, 0 < k ∧ (n : ℤ) = 2 ^ i * 3 ^ j + s k

theorem main : H1 → H2 → OMA.R_oeis_a308411_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 500
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a308411_R1_H2_R1
