import OMAReductions.R_oeis_a350694_R1
import Mathlib

/-!
Split tail 10000 < n at n = 10300.
-/

namespace OMA.R_oeis_a350694_R1_H2_R1

open OMA.S_oeis_a350694

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10300 → Even n → IsTerm n

def H2 : Prop :=
  ∀ n : ℕ, 10300 < n → Even n → IsTerm n

theorem main : H1 → H2 → OMA.R_oeis_a350694_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 10300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a350694_R1_H2_R1
