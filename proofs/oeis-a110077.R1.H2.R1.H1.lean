import OMAReductions.R_oeis_a110077_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a110077_R1_H2_R1.H1 := by
  intro a b hab ha1 hsieve
  have h5_pos : 1 ≤ 5 ^ b := Nat.one_le_pow b 5 (by decide)
  have h2_ge2 : 2 ≤ 2 ^ a := by
    have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha1
    simpa using this
  have hmul_ge4 : 4 ≤ 2 ^ a * 5 ^ b := by
    by_cases ha2 : 2 ≤ a
    · have h4 : 4 ≤ 2 ^ a := by
        have : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha2
        simpa using this
      exact le_trans h4 (le_mul_of_one_le_right (by omega) h5_pos)
    · have hb34 : 1 ≤ b := by omega
      have h5 : 5 ≤ 5 ^ b := by
        have : 5 ^ 1 ≤ 5 ^ b := Nat.pow_le_pow_right (by decide : 0 < 5) hb34
        simpa using this
      nlinarith
  set P := 2 ^ a * 5 ^ b - 1
  have hP_add : P + 1 = 2 ^ a * 5 ^ b := Nat.sub_add_cancel (by omega)
  by_contra hnp
  set q := P.minFac
  have hq : q.Prime := Nat.minFac_prime (by dsimp [P]; omega)
  have hqd : q ∣ P := Nat.minFac_dvd P
  have hqsq : q ^ 2 ≤ P := Nat.minFac_sq_le_self (by dsimp [P]; omega) hnp
  by_cases hq3 : 3 ≤ q
  · exact hsieve q hq hq3 hqsq hqd
  · have hq2 : q = 2 := by have := hq.two_le; omega
    rw [hq2] at hqd
    have h2_pow : 2 ∣ 2 ^ a * 5 ^ b :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) (5 ^ b)
    have h2_1 : 2 ∣ 1 := (Nat.dvd_add_right hqd).mp (by rwa [hP_add])
    omega
