import OMAStatements.S_mo_435668

theorem OMA.solution : type_of% @OMA.S_mo_435668.main := by
  intro h κ _ hκ
  have hsmall : Cardinal.mk Empty < (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
    rw [Cardinal.mk_empty]
    exact lt_of_le_of_lt zero_le hκ
  obtain ⟨G, hG, _⟩ := h (Fin 0) (fun A _ => A.toFinite.countable)
    Empty hsmall (fun _ => ∅) (fun i => i.elim)
  obtain ⟨x, _⟩ := hG.1
  exact Fin.elim0 x
