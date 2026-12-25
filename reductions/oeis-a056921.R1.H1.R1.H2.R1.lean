import OMAReductions.R_oeis_a056921_R1_H1_R1

/-!
Split tail 768 ≤ p at p = 1068.
-/

namespace OMA.R_oeis_a056921_R1_H1_R1_H2_R1

open OMA.S_oeis_a056921

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 768 ≤ p → p ≤ 1068 → p % 4 = 1 → ¬ p ∣ a (p - 1)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1068 < p → p % 4 = 1 → ¬ p ∣ a (p - 1)

theorem main : H1 → H2 → OMA.R_oeis_a056921_R1_H1_R1.H2 := by
  intro h1 h2 p hp hp1 hm
  by_cases hle : p ≤ 1068
  · exact h1 p hp hp1 hle hm
  · exact h2 p hp (by omega) hm

end OMA.R_oeis_a056921_R1_H1_R1_H2_R1
