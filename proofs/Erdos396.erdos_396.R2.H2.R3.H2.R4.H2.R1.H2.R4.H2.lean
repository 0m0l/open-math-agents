import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R4
import Mathlib

namespace E396CarryAux

theorem X : ∀ p q j : ℕ, p.Prime → 1 ≤ j → 2 * (q / p ^ j) < (2 * q) / p ^ j → p ^ j ≤ 2 * (q % p ^ j) := by
  intro p q j hp _ h
  have hm : 0 < p ^ j := pos_of_ne_zero (pow_ne_zero j hp.ne_zero)
  generalize p ^ j = m at *
  by_contra hlt
  push_neg at hlt
  have e := Nat.div_add_mod q m
  have h1 : (2 * q) / m < 2 * (q / m) + 1 := by
    rw [Nat.div_lt_iff_lt_mul hm]
    nlinarith
  omega

end E396CarryAux

open E396CarryAux in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R4.H2 := by
  exact X
