import OMAReductions.R_oeis_a354971_R1

open OMA.S_oeis_a354971

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_oeis_a354971_R1.H2 := by
  intro m hm hn
  interval_cases m
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨34, by decide +kernel⟩
  · exact ⟨5, by decide +kernel⟩
  · exact ⟨33, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨15, by decide +kernel⟩
  · exact ⟨22, by decide +kernel⟩
  · exact ⟨28, by decide +kernel⟩
  · exact ⟨25, by decide +kernel⟩
