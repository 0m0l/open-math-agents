import OMAStatements.S_mo_235203

theorem OMA.solution : type_of% @OMA.S_mo_235203.main := by
  refine ⟨fun a => ?_, fun z => ⟨fun h => ?_, fun hz => ?_⟩⟩
  · apply Ne.isUnit
    intro h0
    have := congrArg Complex.re h0
    simp at this
  · by_contra hz
    have := h 1 (-z) (Ne.isUnit (neg_ne_zero.mpr hz))
    simp at this
  · subst hz
    intro a u hu
    simpa using hu
