import OMAReductions.R_oeis_a003001_R1_H2_R1

-- Reduction oeis-a003001.R1.H2.R1.H1.R1 of step oeis-a003001.R1.H2.R1.H1
-- Credit: @AaronChapman
-- Split by exponent box: soft finite (a≤40,b≤30,d≤20) vs exterior.

namespace OMA.R_oeis_a003001_R1_H2_R1_H1_R1

open OMA.S_oeis_a003001 (p10)

/-- Soft finite exponent box covering every sharp persistence-10 example. -/
def H1 : Prop :=
  ∀ a b d : ℕ, a ≤ 40 → b ≤ 30 → d ≤ 20 → p10^[10] (2 ^ a * 3 ^ b * 7 ^ d) < 10

/-- Exterior exponents. -/
def H2 : Prop :=
  ∀ a b d : ℕ, a ≥ 41 ∨ b ≥ 31 ∨ d ≥ 21 → p10^[10] (2 ^ a * 3 ^ b * 7 ^ d) < 10

theorem main : H1 → H2 → OMA.R_oeis_a003001_R1_H2_R1.H1 := by
  intro hs hx a b d
  by_cases h : a ≤ 40 ∧ b ≤ 30 ∧ d ≤ 20
  · exact hs a b d h.1 h.2.1 h.2.2
  · exact hx a b d (by omega)

end OMA.R_oeis_a003001_R1_H2_R1_H1_R1

-- retrigger check-proof
