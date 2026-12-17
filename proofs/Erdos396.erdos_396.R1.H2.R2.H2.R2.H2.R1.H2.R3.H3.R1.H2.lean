import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R3_H3_R1

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R3_H3_R1.H2 := by
  intro D k B M hD hB
  let d := D * (k + 1)
  have hd : 2 * d ≤ B := by simpa only [d, Nat.mul_assoc] using hB
  have hd0 : 0 < d := Nat.mul_pos hD (Nat.succ_pos k)
  refine ⟨(4*d)^2*M + 4*d + 1, ?_⟩
  intro T hT
  have hf : 2*d*(T/B) ≤ T := by
    exact (Nat.mul_le_mul_right (T/B) hd).trans (Nat.mul_div_le T B)
  have hs : 4*d*Nat.sqrt (M*T) < T := by
    have hh : (4*d*Nat.sqrt (M*T))^2 < T^2 := by
      rw [mul_pow]
      calc
        _ ≤ (4*d)^2 * (M*T) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
        _ = (4*d)^2 * M * T := by rw [Nat.mul_assoc]
        _ < T^2 := by
          rw [sq T]
          exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    exact lt_of_not_ge (fun he => (not_le_of_gt hh) (Nat.pow_le_pow_left he 2))
  rw [← Nat.mul_assoc D]
  change d * (T / B + Nat.sqrt (M * T) + 1) < T
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_assoc] at hf hs
  omega
