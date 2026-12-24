import OMAReductions.R_oeis_a260121_R1

/-!
Split tail 6 < n at n = 50.
-/

namespace OMA.R_oeis_a260121_R1_H2_R1

open OMA.S_oeis_a260121

def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 50 → ∃ k j : ℕ, 0 < k ∧ 0 < j ∧ pr (k * n) ^ 2 = pr (j * n) + 2

def H2 : Prop :=
  ∀ n : ℕ, 50 < n → ∃ k j : ℕ, 0 < k ∧ 0 < j ∧ pr (k * n) ^ 2 = pr (j * n) + 2

theorem main : H1 → H2 → OMA.R_oeis_a260121_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 50
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a260121_R1_H2_R1
