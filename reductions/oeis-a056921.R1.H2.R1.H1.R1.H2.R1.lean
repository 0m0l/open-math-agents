import OMAReductions.R_oeis_a056921_R1_H2_R1_H1_R1

/-!
Split tail 999 < p at p = 1300.
-/

namespace OMA.R_oeis_a056921_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a056921
open OMA.R_oeis_a056921_R1_H2_R1 (shift cast_zero)

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 999 < p → p ≤ 1300 → p % 4 = 3 → ¬ p^2 ∣ a (p^2 - 1)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1300 < p → p % 4 = 3 → ¬ p^2 ∣ a (p^2 - 1)

theorem main : H1 → H2 → OMA.R_oeis_a056921_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p hp hp1 hm
  by_cases hle : p ≤ 1300
  · exact h1 p hp hp1 hle hm
  · exact h2 p hp (by omega) hm

end OMA.R_oeis_a056921_R1_H2_R1_H1_R1_H2_R1
