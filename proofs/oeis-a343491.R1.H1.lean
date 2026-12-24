import OMAReductions.R_oeis_a343491_R1

-- The tetrahedral indices are in nondecreasing order; zero is allowed.
theorem OMA.solution : OMA.R_oeis_a343491_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨0, 0, 1, by decide +kernel⟩
  · exact ⟨0, 0, 1, by decide +kernel⟩
  · exact ⟨0, 1, 1, by decide +kernel⟩
  · exact ⟨1, 1, 2, by decide +kernel⟩
  · exact ⟨0, 2, 4, by decide +kernel⟩
  · exact ⟨0, 0, 8, by decide +kernel⟩
  · exact ⟨4, 4, 15, by decide +kernel⟩
  · exact ⟨6, 19, 27, by decide +kernel⟩
  · exact ⟨18, 30, 58, by decide +kernel⟩
  · exact ⟨15, 82, 116, by decide +kernel⟩
  · exact ⟨76, 98, 272, by decide +kernel⟩
  · exact ⟨69, 93, 619, by decide +kernel⟩
  · exact ⟨564, 694, 1330, by decide +kernel⟩
  · exact ⟨388, 594, 3334, by decide +kernel⟩
  · exact ⟨783, 2702, 7951, by decide +kernel⟩
  · exact ⟨548, 6599, 19624, by decide +kernel⟩
  · exact ⟨320, 1510, 50070, by decide +kernel⟩
