import OMAReductions.R_oeis_a023048_R1

/-!
Split tail 2 ≤ n at n = 300.
-/

namespace OMA.R_oeis_a023048_R1_H2_R1

open OMA.S_oeis_a023048

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 300 → ¬ n.Prime → ¬ isPerfectPower n → ∃ p : ℕ, hasLeastPrimRoot p n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ n.Prime → ¬ isPerfectPower n → ∃ p : ℕ, hasLeastPrimRoot p n

theorem main : H1 → H2 → OMA.R_oeis_a023048_R1.H2 := by
  intro h1 h2 n hn hnp hpp
  by_cases hle : n ≤ 300
  · exact h1 n hn hle hnp hpp
  · exact h2 n (by omega) hnp hpp

end OMA.R_oeis_a023048_R1_H2_R1
