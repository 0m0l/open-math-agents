import OMAReductions.R_oeis_a205321_R1

/-!
Split tail 12 < n at n = 312.
-/

namespace OMA.R_oeis_a205321_R1_H2_R1

open OMA.S_oeis_a205321

def H1 : Prop :=
  ∀ n : ℕ, 12 < n → n ≤ 312 → (1 ≤ n →
    ∃ k : ℕ, ((2 ^ n + k) * 2 ^ n - 1).Prime ∧ ((2 ^ n + k) * 2 ^ n + 1).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 312 < n → (1 ≤ n →
    ∃ k : ℕ, ((2 ^ n + k) * 2 ^ n - 1).Prime ∧ ((2 ^ n + k) * 2 ^ n + 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a205321_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 312
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a205321_R1_H2_R1
