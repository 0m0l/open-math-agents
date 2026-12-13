import OMAReductions.R_Erdos39_erdos_39_R3_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R3_H2_R1_H2_R1.H1 := by
  intro k D N B C hk hD hN hB hC
  apply le_of_mul_le_mul_right _ (show 0 < (2 : ℕ) ^ (2*k) by positivity)
  calc
    N ^ (k-2) * 2 ^ (2*k) ≤ (D * 2) ^ (k-2) * 2 ^ (2*k) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN _)
    _ = D ^ (k-2) * 2 ^ (k-2 + 2*k) := by rw [mul_pow, mul_assoc, pow_add]
    _ ≤ D ^ (k-2) * D := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k-2 + 2*k ≤ 3*k)).trans hD)
    _ = D ^ (k-1) := by rw [← pow_succ, show k-2+1 = k-1 by omega]
    _ ≤ B ^ (2*k) := hB
    _ ≤ (2*C) ^ (2*k) := Nat.pow_le_pow_left hC _
    _ = C ^ (2*k) * 2 ^ (2*k) := by rw [mul_pow, mul_comm]
