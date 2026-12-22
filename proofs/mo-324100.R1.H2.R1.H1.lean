import OMAReductions.R_mo_324100_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_324100_R1_H2_R1.H1 := by
  intro k hk1 hk3
  interval_cases k
  · exact ⟨1, 1, by decide, by decide, by decide +kernel⟩
  · exact ⟨4, 2, by decide, by decide, by decide +kernel⟩
  · exact ⟨36, 3, by decide, by decide, by decide +kernel⟩
