import OMAReductions.R_Erdos972_erdos_972_R2

-- Step Erdos972.erdos_972.R2.H3: the first projection is injective on the graph of the floor map, so its image is an infinite subset of primeSet.

theorem OMA.solution : OMA.R_Erdos972_erdos_972_R2.H3 := by
  intro h α hα hirr
  obtain ⟨T, hT, hT2⟩ := h α hα hirr
  have hinj : Set.InjOn Prod.fst T := by
    intro x hx y hy hxy
    have e1 := (hT2 x hx).2
    have e2 := (hT2 y hy).2
    refine Prod.ext hxy ?_
    rw [e1, e2, hxy]
  refine (hT.image hinj).mono ?_
  rintro p ⟨x, hx, rfl⟩
  exact (hT2 x hx).1
