import OMAStatements.S_mo_380342

theorem OMA.solution : type_of% @OMA.S_mo_380342.main := by
  intro L r hr hL
  have hset : {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x - L| < r} = Set.Ioo 0 r ∪ Set.Ioo (L - r) L := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_union, min_lt_iff]
    constructor
    · rintro ⟨⟨h0, hL'⟩, h | h⟩
      · left
        exact ⟨h0, by rwa [abs_of_pos h0] at h⟩
      · right
        rw [abs_of_neg (by linarith)] at h
        exact ⟨by linarith, hL'⟩
    · rintro (⟨h0, h⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h0, by linarith⟩, Or.inl (by rwa [abs_of_pos h0])⟩
      · refine ⟨⟨by linarith, h2⟩, Or.inr ?_⟩
        rw [abs_of_neg (by linarith)]
        linarith
  rw [hset, MeasureTheory.measure_union _ measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  · congr 1
    ring
  · rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_Ioo] at h1 h2
    linarith
