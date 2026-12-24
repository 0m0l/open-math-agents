import OMAReductions.R_oeis_a211165_R2
import Mathlib

/-!
Split tail 5 < n at n = 305.
-/

namespace OMA.R_oeis_a211165_R2_H2_R1

open OMA.S_oeis_a211165

def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 305 → Odd n → 0 < a n

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → Odd n → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a211165_R2.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 305
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a211165_R2_H2_R1
