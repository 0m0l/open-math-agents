import OMAReductions.R_oeis_a354532_R1_H3_R1_H2_R1
import Mathlib

/-!
Split tail 288 < k at k = 588.
-/

namespace OMA.R_oeis_a354532_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a354532

def H1 : Prop :=
  ∀ k : ℕ, 288 < k → k ≤ 588 → Odd k → ¬ 3 ∣ k → ¬ 5 ∣ k → A354532 k → k.Prime

def H2 : Prop :=
  ∀ k : ℕ, 588 < k → Odd k → ¬ 3 ∣ k → ¬ 5 ∣ k → A354532 k → k.Prime

theorem main : H1 → H2 → OMA.R_oeis_a354532_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 588
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a354532_R1_H3_R1_H2_R1_H2_R1
