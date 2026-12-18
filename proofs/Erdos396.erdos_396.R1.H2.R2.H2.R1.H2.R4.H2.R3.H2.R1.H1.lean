import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R3_H2_R1.H1 := by
  intro m p hp hd hm
  obtain ⟨q, rfl⟩ := hd
  have hq : q ≠ 0 := by rintro rfl; simp at hm
  have := hp.ne_zero
  rw [Nat.mul_div_cancel_left _ hp.pos, Nat.factorization_mul hp.ne_zero hq]
  simp [hp.factorization]
  omega
