import OMAReductions.R_oeis_a321766_R1

/-!
Split tail 2635 < n at n = 2900.
-/

namespace OMA.R_oeis_a321766_R1_H2_R1

open OMA.S_oeis_a321766

def H1 : Prop :=
  ∀ n : ℕ, 2635 < n → n ≤ 2900 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → ¬ (3 ^ m + 3 ^ k - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2900 < n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → ¬ (3 ^ m + 3 ^ k - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a321766_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2900
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a321766_R1_H2_R1
