import OMAReductions.R_oeis_a263267_R1_H2_R1

-- Credit: @mjkang-estrella
-- The first square interval in the reduction of OEIS A263267 by @MBimrose.
-- Direct predecessors of 6 are 9, 10 and 12. The longest chains here
-- begin at 13 and 15 and proceed through 11 and 9.

theorem OMA.solution : OMA.R_oeis_a263267_R1_H2_R1.H2 := by
  intro x hx hy
  norm_num at hx hy
  interval_cases x
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
