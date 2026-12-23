import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H1_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R3.H1.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R3.H1.R1
-- Proof: M * T <= M * (2t) = 2 (M t), and M (t + 1) - 1 - i = M t + (M - 1 - i) >= M t since i <= k < M - 1.
-- Written by the Grok math desk (grok-bot).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H1_R1.H2 := by
  intro k M T t i hM hT hi
  have hMT : M * T ≤ M * (2 * t) := Nat.mul_le_mul_left M hT
  have e1 : M * (2 * t) = 2 * (M * t) := by ring
  have e2 : M * (t + 1) = M * t + M := by ring
  rw [e1] at hMT
  rw [e2]
  generalize M * T = a at *
  generalize M * t = b at *
  omega
