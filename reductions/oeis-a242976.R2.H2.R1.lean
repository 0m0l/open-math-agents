import OMAReductions.R_oeis_a242976_R2
import Mathlib

/-!
Split tail 2 < n at n = 302.
-/

namespace OMA.R_oeis_a242976_R2_H2_R1

open OMA.S_oeis_a242976

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 302 → Odd n → 0 < a n

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → Odd n → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a242976_R2.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 302
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a242976_R2_H2_R1
