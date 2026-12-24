import OMAStatements.S_mo_212540

theorem OMA.solution : type_of% @OMA.S_mo_212540.main := by
  intro w c hw hz hp
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨t, ht0, htε, hwt⟩ := hz ε hε
    have hmem : t ∈ {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)} := by
      refine ⟨ht0, ?_⟩
      rw [hwt]
      obtain ⟨s, hs, hws⟩ := hp t ht0
      have hbdd : BddAbove (w '' Set.Icc (0 : ℝ) t) :=
        (isCompact_Icc.image hw).bddAbove
      have := le_csSup hbdd ⟨s, hs, rfl⟩
      simpa using lt_of_lt_of_le hws this
    have := csInf_le ⟨0, fun x hx => hx.1.le⟩ hmem
    linarith
  · apply Real.sInf_nonneg
    intro x hx
    exact hx.1.le
