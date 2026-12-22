import OMAStatements.S_mo_514710

theorem OMA.solution : type_of% @OMA.S_mo_514710.main := by
  constructor
  · intro p
    exact ⟨{u : Unit // p}, propext (by simp)⟩
  · intro h
    obtain ⟨I, hI⟩ := h ({true} : Set Bool)
    have key (b : Bool) : b = true ↔ Nonempty I := by
      rw [← Set.mem_singleton_iff, hI]
      simp
    exact Bool.false_ne_true ((key false).mpr ((key true).mp rfl))
