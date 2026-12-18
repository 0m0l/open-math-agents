import OMAReductions.R_oeis_a205321_R1

/-!
# Step `oeis-a205321.R1.H1`

Explicit twin-prime witnesses `k = 0, 11, 1, 11, 4, 11, 13, 116, 34, 14, 241, 44` for
`n = 1, ..., 12`.
-/

theorem OMA.solution : OMA.R_oeis_a205321_R1.H1 := by
  intro n hhi hpos
  interval_cases n
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact ⟨116, by norm_num, by norm_num⟩
  · exact ⟨34, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by norm_num⟩
  · exact ⟨44, by norm_num, by norm_num⟩
