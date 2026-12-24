import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4
import Mathlib.NumberTheory.Padics.PadicVal.Basic

-- Credit: @parker-spec for reduction #104070.
-- Kummer's digit-sum identity in Mathlib counts the carries when adding n to itself.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4.H1 := by
  intro p n hp hd
  letI : Fact p.Prime := ⟨hp⟩
  have h : 0 < (p - 1) * padicValNat p n.centralBinom :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt)
      (one_le_padicValNat_of_dvd (Nat.centralBinom_ne_zero n) hd)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul n,
    sub_one_mul_padicValNat_choose_eq_sub_sum_digits'] at h
  rw [two_mul n, two_mul]
  omega
