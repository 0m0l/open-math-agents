import OMAReductions.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The hypotheses are inconsistent: 3 divides u and 27 does not, so v3(u) = 2.
-- Then p = 3 has p % 8 = 3 and exponent 2 mod 4, which the mod 8 hypothesis excludes.

namespace OMA.P_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1
end OMA.P_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro u hodd hsq _hc4 h3 _h5 _h7 _hex _hup _hlow _hA _hk hj h27 _hcard _h8 _h13 _hno
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hmem : 3 ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hu0⟩
  have hf := OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.fact3 hu0 hsq h3 h27
  exact absurd (Or.inl ⟨by norm_num, by rw [hf]⟩) (hj 3 hmem)
