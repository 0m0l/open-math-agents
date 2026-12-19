import OMAStatements.S_mo_173520

theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by
  intro a b hab ha hb
  have h := frobeniusNumber_pair hab ha hb
  rw [frobeniusNumber_iff] at h
  obtain ⟨h1, h2⟩ := h
  simp only [AddSubmonoid.mem_closure_pair, smul_eq_mul] at h1 h2
  refine ⟨fun ⟨i, j, hij⟩ => h1 ⟨i, j, hij.symm⟩, fun k hk => ?_⟩
  obtain ⟨i, j, hij⟩ := h2 k hk
  exact ⟨i, j, hij.symm⟩
