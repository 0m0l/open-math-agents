import OMAStatements.S_mo_390216

theorem OMA.solution : type_of% @OMA.S_mo_390216.main := by
  intro a b ha hb ha0 hb0 hlt
  exact ⟨fun p => a p.1 + (b p.1 - a p.1) * p.2, by fun_prop, by simp [ha0, hb0], fun t =>
    ⟨by simp, by ring,
      ((Equiv.mulLeft₀ _ (sub_pos.2 (hlt t)).ne').trans (Equiv.addLeft (a t))).bijective⟩⟩
