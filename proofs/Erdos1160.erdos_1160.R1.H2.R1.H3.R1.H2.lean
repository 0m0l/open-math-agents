import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1.H2 := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul (2 ^ k)
  have e : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
  rw [e] at h
  simpa using h
