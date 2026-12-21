import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1
import Mathlib

/- Classical multiplicative order argument (Fermat's little theorem).
The order divides twice each exponent giving -1. Reducing the least such
exponent modulo the order shows that the order is strictly larger, so
it must be exactly twice that exponent. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1.H1 := by
  intro p a d hp hodd ha hd hmin
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp h)
  have neg (j : ℕ) : p ∣ 1 + 2 ^ j ↔ (2 : ZMod p) ^ j = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
      Nat.cast_ofNat, add_comm, eq_neg_iff_add_eq_zero]
  have twice (j : ℕ) (h : p ∣ 1 + 2 ^ j) : orderOf (2 : ZMod p) ∣ 2 * j := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, (neg j).mp h]
    simp
  have ferm := ZMod.orderOf_dvd_card_sub_one hn
  have pos := Nat.pos_of_dvd_of_pos ferm (Nat.sub_pos_of_lt hp.one_lt)
  have large : d < orderOf (2 : ZMod p) := by
    by_contra! le
    apply hmin (d % orderOf (2 : ZMod p)) (lt_of_lt_of_le (Nat.mod_lt _ pos) le)
    rw [neg, pow_mod_orderOf, ← neg]
    exact hd
  have eq : orderOf (2 : ZMod p) = 2 * d := by
    obtain ⟨k, hk⟩ := twice d hd
    have dp : 0 < d := Nat.pos_of_ne_zero fun e => hn (by
      have h := (neg d).mp hd
      rw [e, pow_zero, eq_neg_iff_add_eq_zero, one_add_one_eq_two] at h
      exact h)
    have k1 : k = 1 := by
      by_cases h : k < 2
      · have kn : k ≠ 0 := by
          intro e
          rw [e, mul_zero] at hk
          omega
        omega
      · have := Nat.mul_le_mul_left (orderOf (2 : ZMod p)) (le_of_not_gt h)
        omega
    simpa [k1] using hk.symm
  have da := twice a ha
  rw [eq] at da ferm
  exact Nat.dvd_gcd (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) da)
    ((dvd_mul_left d 2).trans ferm)
