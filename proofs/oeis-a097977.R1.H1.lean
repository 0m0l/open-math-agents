import OMAReductions.R_oeis_a097977_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a097977_R1.H1 := by
  intro n h1 h6
  interval_cases n
  · exact ⟨2, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨67, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨1151, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨9277, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨1616609, by norm_num, by decide +kernel, by decide +kernel⟩
