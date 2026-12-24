import OMAReductions.R_oeis_a002146_R1

/-!
Split tail 1 ≤ n at n = 50.
-/

namespace OMA.R_oeis_a002146_R1_H2_R1

open OMA.S_oeis_a002146

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 50 → ∃ r : ℕ, r.Prime ∧ r % 8 = 3 ∧ HasClassNumber r (2 * n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 50 < n → ∃ r : ℕ, r.Prime ∧ r % 8 = 3 ∧ HasClassNumber r (2 * n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a002146_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 50
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a002146_R1_H2_R1
