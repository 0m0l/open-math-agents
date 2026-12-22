import OMAReductions.R_oeis_a240232_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a240232_R1.H1 := by
  intro p hp hpp
  interval_cases p
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨54, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num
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
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨66, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨78, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
  · exact absurd hpp (by norm_num)
