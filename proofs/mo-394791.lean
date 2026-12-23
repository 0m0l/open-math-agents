import OMAStatements.S_mo_394791

open OMA.S_mo_394791

theorem OMA.solution : type_of% @OMA.S_mo_394791.main := by
  intro V _ _ B L hsym hint heven a
  have memtr : ∀ l ∈ L, a + l ∈ translated L a := by
    intro l hl
    simpa [translated] using hl
  have decomp : ∀ x ∈ translated L a, ∃ l ∈ L, x = a + l := by
    intro x hx
    exact ⟨x - a, hx, by abel⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h x hx y hy
    obtain ⟨l, hl, rfl⟩ := decomp x hx
    obtain ⟨z1, hz1⟩ := h y hy
    obtain ⟨z2, hz2⟩ := hint l hl y hy
    refine ⟨z1 + z2, ?_⟩
    simp only [map_add, LinearMap.add_apply]
    rw [hz1, hz2]
    push_cast
    ring
  · intro h y hy
    exact h a (by simp [translated]) y hy
  · intro h x hx
    obtain ⟨l, hl, rfl⟩ := decomp x hx
    obtain ⟨z1, hz1⟩ := h l hl
    obtain ⟨z2, hz2⟩ := heven l hl
    refine ⟨z1 + z2, ?_⟩
    simp only [map_add, LinearMap.add_apply]
    rw [hsym l a, hz1, hz2]
    push_cast
    ring
  · intro h y hy
    obtain ⟨z, hz⟩ := h (a + y) (memtr y hy)
    obtain ⟨w, hw⟩ := heven y hy
    refine ⟨z - w, ?_⟩
    simp only [map_add, LinearMap.add_apply] at hz
    rw [hsym y a, hw] at hz
    push_cast
    linarith
  · intro b
    constructor
    · intro h
      have hb : b ∈ translated L b := by simp [translated]
      rw [← h] at hb
      simpa [translated] using hb
    · intro h
      ext x
      simp only [translated, Set.mem_setOf_eq]
      constructor
      · intro hx
        have := L.sub_mem hx h
        convert this using 1
        abel
      · intro hx
        have := L.add_mem hx h
        convert this using 1
        abel
  · intro T hT
    ext y
    simp only [Set.mem_image, translated, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← map_sub]
      exact (hT _).2 hx
    · intro hy
      refine ⟨T.symm y, ?_, by simp⟩
      rw [← hT, map_sub]
      simpa using hy
