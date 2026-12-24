import OMAReductions.R_oeis_a274605_R2
import Mathlib

/-!
Split tail 23268 < k at k = 23568.
-/

namespace OMA.R_oeis_a274605_R2_H2_R1

open OMA.S_oeis_a274605

def H1 : Prop :=
  ∀ k : ℕ, 23268 < k → k ≤ 23568 → Even k → ¬ IsTerm k

def H2 : Prop :=
  ∀ k : ℕ, 23568 < k → Even k → ¬ IsTerm k

theorem main : H1 → H2 → OMA.R_oeis_a274605_R2.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 23568
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a274605_R2_H2_R1
