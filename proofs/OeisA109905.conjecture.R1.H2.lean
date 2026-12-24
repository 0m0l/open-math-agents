import OMAReductions.R_OeisA109905_conjecture_R1

/-!
# Zero terms of OEIS A109905

If none of the candidates at an index greater than 54 is prime, the supremum
defining the sequence is zero and the index lies outside the four known examples.
-/

theorem OMA.solution : OMA.R_OeisA109905_conjecture_R1.H2 := by
  intro n hn hno
  refine ⟨by omega, ?_, ?_⟩
  · unfold OeisA109905.a
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro p hp
    obtain ⟨himage, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp himage
    exact (hno k hk hprime).elim
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
