import OMAReductions.R_oeis_a108518_R1_H2_R1
import Mathlib

open Nat

theorem OMA.solution : OMA.R_oeis_a108518_R1_H2_R1.H1 := by
  intro n m _ hm hgt _ hsieve
  set P := (10 ^ n)! + m
  have hP_ge2 : 2 ≤ P := by
    have := hm.two_le
    dsimp [P]; omega
  by_contra hnp
  set q := P.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ P := Nat.minFac_dvd P
  have hqsq : q ^ 2 ≤ P := Nat.minFac_sq_le_self (by omega) hnp
  by_cases hq_le : q ≤ 10 ^ n
  · have hq_fac : q ∣ (10 ^ n)! := Nat.dvd_factorial hq.pos hq_le
    have hq_m : q ∣ m := (Nat.dvd_add_right hq_fac).mp hqd
    have hqm_eq : q = m := (hm.eq_one_or_self_of_dvd q hq_m).resolve_left hq.ne_one
    omega
  · exact hsieve q hq (by omega) hqsq hqd
