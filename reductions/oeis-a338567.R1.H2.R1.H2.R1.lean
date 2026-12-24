import OMAReductions.R_oeis_a338567_R1_H2_R1

/-!
Split tail at 18361375334787046999.
-/

namespace OMA.R_oeis_a338567_R1_H2_R1_H2_R1

open OMA.S_oeis_a338567

def H1 : Prop :=
  ∀ p : ℕ, 18361375334787046697 < p → p ≤ 18361375334787046999 → p.Prime → p % 4 = 3 → 2 * (nextPrime p - p) < Nat.sqrt p

def H2 : Prop :=
  ∀ p : ℕ, 18361375334787046999 < p → p.Prime → p % 4 = 3 → 2 * (nextPrime p - p) < Nat.sqrt p

theorem main : H1 → H2 → OMA.R_oeis_a338567_R1_H2_R1.H2 := by
  intro h1 h2 p hp hpr hm
  by_cases hle : p ≤ 18361375334787046999
  · exact h1 p hp hle hpr hm
  · exact h2 p (by omega) hpr hm

end OMA.R_oeis_a338567_R1_H2_R1_H2_R1
