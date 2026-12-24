import OMAReductions.R_oeis_a349945_R2_H1_R1_H1_R1

/-!
Split tail 1000 ≤ n at n = 1300.
-/

namespace OMA.R_oeis_a349945_R2_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a349945

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1000 ≤ n → n ≤ 1300 → ∃ x y z w : ℕ, P n x y z w

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1300 < n → ∃ x y z w : ℕ, P n x y z w

theorem main : H1 → H2 → OMA.R_oeis_a349945_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 n ho hn
  by_cases hle : n ≤ 1300
  · exact h1 n ho hn hle
  · exact h2 n ho (by omega)

end OMA.R_oeis_a349945_R2_H1_R1_H1_R1_H2_R1
