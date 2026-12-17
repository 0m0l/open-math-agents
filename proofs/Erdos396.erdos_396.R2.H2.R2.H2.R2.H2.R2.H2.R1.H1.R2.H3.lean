import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H3 := by
  intro k D M B T hD hB hM hT
  have h1 : 8 * D * (k + 1) * (T / B) ≤ T :=
    le_trans (Nat.mul_le_mul_right _ hB) (Nat.mul_div_le T B)
  have hs : Nat.sqrt (M * T) * Nat.sqrt (M * T) ≤ M * T := Nat.sqrt_le (M * T)
  have h2 : 8 * D * (k + 1) * Nat.sqrt (M * T) ≤ T := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc 8 * D * (k + 1) * Nat.sqrt (M * T) * (8 * D * (k + 1) * Nat.sqrt (M * T))
        = 64 * D ^ 2 * (k + 1) ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
      _ ≤ 64 * D ^ 2 * (k + 1) ^ 2 * (M * T) := Nat.mul_le_mul_left _ hs
      _ = (64 * D ^ 2 * (k + 1) ^ 2 * M) * T := by ring
      _ ≤ T * T := Nat.mul_le_mul_right _ hM
  have h4 : 4 * (D * (2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1))) =
      8 * D * (k + 1) * (T / B) + 8 * D * (k + 1) * Nat.sqrt (M * T) + 8 * D * (k + 1) := by ring
  omega
