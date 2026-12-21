import OMAReductions.R_oeis_a133144_R1

-- Credit: @manolosake
-- A witness counts the additional steps after the first application.
-- Each case computes the registered reverse-and-power map in the kernel.

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a133144_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨1, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inr (Or.inl (by decide +kernel))⟩
  · exact ⟨3, Or.inl (by decide +kernel)⟩
  · exact ⟨5, Or.inl (by decide +kernel)⟩
  · exact ⟨2, Or.inl (by decide +kernel)⟩
  · exact ⟨1, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨6, Or.inl (by decide +kernel)⟩
  · exact ⟨2, Or.inl (by decide +kernel)⟩
  · exact ⟨1, Or.inr (Or.inl (by decide +kernel))⟩
  · exact ⟨2, Or.inl (by decide +kernel)⟩
  · exact ⟨5, Or.inl (by decide +kernel)⟩
  · exact ⟨2, Or.inl (by decide +kernel)⟩
  · exact ⟨6, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨1, Or.inl (by decide +kernel)⟩
  · exact ⟨1, Or.inl (by decide +kernel)⟩
  · exact ⟨3, Or.inl (by decide +kernel)⟩
  · exact ⟨2, Or.inl (by decide +kernel)⟩
  · exact ⟨2, Or.inl (by decide +kernel)⟩
  · exact ⟨2, Or.inl (by decide +kernel)⟩
  · exact ⟨1, Or.inl (by decide +kernel)⟩
  · exact ⟨4, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨1, Or.inl (by decide +kernel)⟩
  · exact ⟨4, Or.inl (by decide +kernel)⟩
  · exact ⟨1, Or.inl (by decide +kernel)⟩
  · exact ⟨1, Or.inr (Or.inl (by decide +kernel))⟩
  · exact ⟨5, Or.inl (by decide +kernel)⟩
  · exact ⟨4, Or.inl (by decide +kernel)⟩
  · exact ⟨3, Or.inl (by decide +kernel)⟩
  · exact ⟨1, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨2, Or.inl (by decide +kernel)⟩
  · exact ⟨6, Or.inl (by decide +kernel)⟩
  · exact ⟨1, Or.inl (by decide +kernel)⟩
  · exact ⟨3, Or.inl (by decide +kernel)⟩
  · exact ⟨3, Or.inl (by decide +kernel)⟩
  · exact ⟨4, Or.inl (by decide +kernel)⟩
  · exact ⟨3, Or.inl (by decide +kernel)⟩
  · exact ⟨4, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨3, Or.inl (by decide +kernel)⟩
  · exact ⟨3, Or.inl (by decide +kernel)⟩
  · exact ⟨4, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inr (Or.inr (by decide +kernel))⟩
  · exact ⟨2, Or.inl (by decide +kernel)⟩
  · exact ⟨5, Or.inl (by decide +kernel)⟩
  · exact ⟨3, Or.inl (by decide +kernel)⟩
  · exact ⟨2, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨3, Or.inl (by decide +kernel)⟩
  · exact ⟨4, Or.inl (by decide +kernel)⟩
  · exact ⟨2, Or.inl (by decide +kernel)⟩
  · exact ⟨4, Or.inl (by decide +kernel)⟩
  · exact ⟨4, Or.inl (by decide +kernel)⟩
  · exact ⟨2, Or.inl (by decide +kernel)⟩
  · exact ⟨3, Or.inl (by decide +kernel)⟩
  · exact ⟨4, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨0, Or.inl (by decide +kernel)⟩
  · exact ⟨2, Or.inl (by decide +kernel)⟩
  · exact ⟨8, Or.inl (by decide +kernel)⟩
  · exact ⟨3, Or.inl (by decide +kernel)⟩
  · exact ⟨5, Or.inl (by decide +kernel)⟩
  · exact ⟨1, Or.inl (by decide +kernel)⟩
  · exact ⟨1, Or.inl (by decide +kernel)⟩
  · exact ⟨4, Or.inl (by decide +kernel)⟩
  · exact ⟨2, Or.inl (by decide +kernel)⟩
