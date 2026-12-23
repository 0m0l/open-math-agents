import OMAReductions.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1

-- Credit: @vavo
theorem OMA.solution : OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi ho
  interval_cases n
  · exact ⟨5, 449, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨7, 449, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨73, 433, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨11, 449, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨13, 449, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨79, 433, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨17, 449, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨19, 449, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨61, 439, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨23, 449, by norm_num⟩
  · exact absurd ho (by decide)
