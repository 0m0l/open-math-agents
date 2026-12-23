import OMAStatements.S_mo_312838

theorem OMA.solution : type_of% @OMA.S_mo_312838.main := by
  intro B _ _ h
  have : NoMinOrder {x : B // x ≠ ⊥} := ⟨fun ⟨x, i⟩ => let ⟨y, j, k⟩ := h x i; ⟨⟨y, j.ne'⟩, k⟩⟩
  have ⟨f, s, _⟩ := Nat.exists_strictAnti' (⟨⊤, top_ne_bot⟩ : {x : B // x ≠ ⊥})
  have t : StrictAnti fun n => (f n).1 \ ⨅ n, (f n).1 := fun _ _ l => sdiff_lt_sdiff_right (s l) (iInf_le _ _)
  exact ⟨_, t, fun n => (t n.lt_add_one).ne_bot, fun c i => (le_sdiff.1 (i 0)).2.eq_bot_of_le (le_iInf fun n => (le_sdiff.1 (i n)).1)⟩
