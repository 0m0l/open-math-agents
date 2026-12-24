import OMAReductions.R_oeis_a068696_R1
import Mathlib

/-!
Split tail 25 < n at n = 325.
-/

namespace OMA.R_oeis_a068696_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 25 < n → n ≤ 325 → (OMA.S_oeis_a068696.a n = 0 ↔ n = 2)

def H2 : Prop :=
  ∀ n : ℕ, 325 < n → (OMA.S_oeis_a068696.a n = 0 ↔ n = 2)

theorem main : H1 → H2 → OMA.R_oeis_a068696_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 325
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a068696_R1_H2_R1
