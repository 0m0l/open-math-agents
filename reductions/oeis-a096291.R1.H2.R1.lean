import OMAReductions.R_oeis_a096291_R1

/-!
Split tail 0 < n at n = 300.
-/

namespace OMA.R_oeis_a096291_R1_H2_R1

open OMA.S_oeis_a096291

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → a n = a (n + 1) →
    ∃ m : ℕ, n < m ∧ 0 < m ∧ a m = a (m + 1)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → a n = a (n + 1) →
    ∃ m : ℕ, n < m ∧ 0 < m ∧ a m = a (m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a096291_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a096291_R1_H2_R1
