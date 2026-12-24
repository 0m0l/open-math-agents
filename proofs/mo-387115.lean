import OMAStatements.S_mo_387115

theorem OMA.solution : type_of% @OMA.S_mo_387115.main := by
  intro A B C D T _ _ _ p q hp hq f
  have hsplit : ∀ a b, f (a,b) = f (a,0) + f (0,b) := by
    intro a b
    rw [← map_add]; simp
  obtain ⟨c, hc⟩ := hp.2 (f.comp (AddMonoidHom.inl A B))
  obtain ⟨d, hd⟩ := hq.2 (f.comp (AddMonoidHom.inr A B))
  refine ⟨(c, d), ?_, ?_⟩
  · intro a b
    rw [hsplit a b, hc, hd]
    simp
  · rintro ⟨c', d'⟩ h
    have h1 : p c' = p c := by
      rw [hc]; ext a
      have := h a 0
      simp at this
      simp [this]
    have h2 : q d' = q d := by
      rw [hd]; ext b
      have := h 0 b
      simp at this
      simp [this]
    rw [hp.1 h1, hq.1 h2]
