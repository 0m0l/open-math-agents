import OMAReductions.R_oeis_a003001_R1_H2_R1

-- Reduction oeis-a003001.R1.H2.R1.H2.R1 of step oeis-a003001.R1.H2.R1.H2
-- Credit: @bigfish170
-- Split by exponent box: soft finite (b≤30, c≤20, d≤20) vs exterior.

namespace OMA.R_oeis_a003001_R1_H2_R1_H2_R1

open OMA.S_oeis_a003001 (p10)

/-- Soft finite exponent box covering every known all-odd-digit example. -/
def H1 : Prop :=
  ∀ b c d : ℕ, b ≤ 30 → c ≤ 20 → d ≤ 20 → p10^[10] (3 ^ b * 5 ^ (c + 1) * 7 ^ d) < 10

/-- Exterior exponents. -/
def H2 : Prop :=
  ∀ b c d : ℕ, b ≥ 31 ∨ c ≥ 21 ∨ d ≥ 21 → p10^[10] (3 ^ b * 5 ^ (c + 1) * 7 ^ d) < 10

theorem main : H1 → H2 → OMA.R_oeis_a003001_R1_H2_R1.H2 := by
  intro hs hx b c d
  by_cases h : b ≤ 30 ∧ c ≤ 20 ∧ d ≤ 20
  · exact hs b c d h.1 h.2.1 h.2.2
  · exact hx b c d (by omega)

end OMA.R_oeis_a003001_R1_H2_R1_H2_R1
-- retrigger