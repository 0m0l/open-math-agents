import OMAReductions.R_Erdos1154_erdos_1154_parts_i_R1

-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_i_R1.H1 := by
  rintro h a ⟨h0, h1⟩
  rcases h0.eq_or_lt with rfl | h0
  · exact ⟨⊥, ((Set.countable_range ((↑) : ℤ → ℝ)).mono fun y hy => Subring.mem_bot.1 hy).dimH_zero⟩
  rcases h1.eq_or_lt with rfl | h1
  · exact ⟨⊤, by simp [Real.dimH_univ]⟩
  obtain ⟨R, hR⟩ := h a.toReal (ENNReal.toReal_pos h0.ne' h1.ne_top) (ENNReal.toReal_lt_of_lt_ofReal (by simpa))
  exact ⟨R, hR.trans (ENNReal.ofReal_toReal h1.ne_top)⟩
