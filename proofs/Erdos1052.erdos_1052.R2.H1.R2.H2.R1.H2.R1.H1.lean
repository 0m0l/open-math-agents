import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H2.R1.H1: lifting the exponent for 1 + q ^ e (shorter proof).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro p q e hp hp2 h
  have := Fact.mk hp
  have hs := Nat.ordProj_mul_ordCompl_eq_self e p
  set k := e.factorization p
  set m := e / p ^ k
  have hm : p ∣ q ^ m + 1 := by
    rw [← hs, ← ZMod.natCast_eq_zero_iff] at h
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast at h ⊢
    rwa [pow_mul, ZMod.pow_card_pow, add_comm] at h
  have := padicValNat.pow_add_pow (hp.odd_of_ne_two hp2) hm
    (fun d => hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right d).1 hm))) ((hp.odd_of_ne_two hp2).pow (n := k))
  rw [one_pow, ← pow_mul, mul_comm m, hs, padicValNat.prime_pow] at this
  simp only [Nat.factorization_def _ hp, add_comm 1]
  exact this
