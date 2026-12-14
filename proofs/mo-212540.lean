import OMAStatements.S_mo_212540

theorem OMA.solution : type_of% @OMA.S_mo_212540.main := by
  intro w c hw hz hp
  have mem : ∀ t, 0 < t → w t = 0 →
      t ∈ {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)} := by
    intro t ht hwt
    refine ⟨ht, ?_⟩
    rw [hwt, abs_zero, mul_zero]
    obtain ⟨s, hs, hws⟩ := hp t ht
    have hbdd : BddAbove (w '' Set.Icc (0 : ℝ) t) := (isCompact_Icc.image hw).bddAbove
    exact lt_of_lt_of_le hws (le_csSup hbdd ⟨s, hs, rfl⟩)
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨t, ht0, -, hwt⟩ := hz 1 one_pos
    exact ⟨t, mem t ht0 hwt⟩
  · intro t ht
    exact ht.1.le
  · intro ε hε
    obtain ⟨t, ht0, htε, hwt⟩ := hz ε hε
    exact ⟨t, mem t ht0 hwt, htε⟩
