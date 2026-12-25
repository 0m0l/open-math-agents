import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R3

-- Credit: @openai1226
-- Reserve branch zero. Every edge can be routed between the two corresponding
-- positive-index branches, and a vertex in branch zero witnesses properness.
theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R3.H1 := by
  rintro V _ G ⟨C, conn, disj, link⟩
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat V
  let e : V → ℕ := fun v => Nat.succ (f v)
  have inj : Function.Injective e := Nat.succ_injective.comp hf
  obtain ⟨w, hw⟩ := (conn 0).nonempty.some
  refine ⟨fun v => C (e v), ⟨fun v => conn (e v), ?_, ?_⟩, Or.inl ⟨w, ?_⟩⟩
  · intro u v h
    exact disj (inj.ne h)
  · intro u v h
    exact link (e u) (e v) (inj.ne h.ne)
  · intro v hv
    exact Set.disjoint_left.mp (disj (show 0 ≠ e v from Nat.zero_ne_add_one _)) hw hv
