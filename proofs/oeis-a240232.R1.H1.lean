import OMAReductions.R_oeis_a240232_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a240232_R1.H1 := by
  intro p hp hpp
  interval_cases p
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
