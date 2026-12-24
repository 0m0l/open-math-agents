import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H2_R1

-- Credit: @NathanNT
open Finset OMA.R_Erdos1052_erdos_1052_R4

-- Bound all three terms of the excess over the product separately.
private theorem excess {D A B : ℕ} (hA : 6 * D < A) (hB : 6 * D < B) :
    2 * D * (1 + A + B) < (1 + A) * (1 + B) := by
  have ha : 0 < A := by omega
  have hb : 0 < B := by omega
  have e₁ := Nat.mul_lt_mul_of_pos_left hB ha
  have e₂ := Nat.mul_lt_mul_of_pos_right hA hb
  have e₃ := hA.trans_le (Nat.le_mul_of_pos_right A hb)
  nlinarith only [e₁, e₂, e₃, ha, hb]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H2_R1.H1 := by
  intro D
  refine ⟨6 * D + 1, ?_⟩
  intro a b m ha hb hm hc hn S
  let A := 2 ^ a
  let B := 3 ^ b
  have hA : 6 * D < A := lt_trans (show 6 * D < a by omega) Nat.lt_two_pow_self
  have hB : 6 * D < B := (lt_trans (show 6 * D < b by omega) Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) b)
  have hc₂ : Nat.Coprime 2 m := hc.symm.of_dvd_left (by decide : 2 ∣ 6)
  have hc₃ : Nat.Coprime 3 m := hc.symm.of_dvd_left (by decide : 3 ∣ 6)
  have hcm : Nat.Coprime (2 ^ a * 3 ^ b) m :=
    Nat.coprime_mul_iff_left.mpr ⟨hc₂.pow_left a, hc₃.pow_left b⟩
  have hab : Nat.Coprime (2 ^ a) (3 ^ b) :=
    ((show Nat.Coprime 2 3 by decide).pow_left a).pow_right b
  have bal : (1 + A) * (1 + B) * S = 2 * (A * B * m) := by
    have e := usig_of_perfect hn
    rw [usig_mul_of_coprime hcm, usig_mul_of_coprime hab,
      usig_prime_pow Nat.prime_two (show a ≠ 0 by omega),
      usig_prime_pow Nat.prime_three (show b ≠ 0 by omega), usig_eq_prod hm.ne'] at e
    simpa only [A, B, S, add_comm] using e
  have gap : (1 + A) * (1 + B) * (2 * m - S) = 2 * m * (1 + A + B) := by
    rw [Nat.mul_sub_left_distrib, bal,
      show (1 + A) * (1 + B) * (2 * m) = 2 * m * (1 + A + B) + 2 * (A * B * m)
        by ring, Nat.add_sub_cancel]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le ((1 + A) * (1 + B)))
  rw [mul_left_comm _ D, gap]
  exact (show D * (2 * m * (1 + A + B)) = 2 * D * (1 + A + B) * m by ring).trans_lt
    (Nat.mul_lt_mul_of_pos_right (excess hA hB) hm)
