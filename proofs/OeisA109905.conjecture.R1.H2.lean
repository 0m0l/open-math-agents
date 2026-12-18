import OMAReductions.R_OeisA109905_conjecture_R1

theorem OMA.solution : OMA.R_OeisA109905_conjecture_R1.H2 := by
  intro n hn hnone
  have hempty :
      ((Finset.Icc 1 (n / 2)).image (fun k => k * (n - k) + 1)).filter Nat.Prime = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨himage, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp himage
    exact hnone k hk hprime
  refine ⟨by omega, ?_, ?_⟩
  · simp [OeisA109905.a, hempty]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
