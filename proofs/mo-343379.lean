import OMAStatements.S_mo_343379

theorem OMA.solution : type_of% @OMA.S_mo_343379.main := by
  intro n f
  rw [← Finite.injective_iff_bijective]
  constructor
  · intro h a b hab
    have hc := h (f b)
    rw [Finset.card_le_one] at hc
    exact hc a (by simp [hab]) b (by simp)
  · intro hf y
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hf (ha.trans hb.symm)
