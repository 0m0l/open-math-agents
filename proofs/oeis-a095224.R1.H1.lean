import OMAReductions.R_oeis_a095224_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a095224_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨1, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨10, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨15, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨20, by decide +kernel, by decide +kernel, by decide +kernel⟩
