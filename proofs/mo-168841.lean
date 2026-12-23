import OMAStatements.S_mo_168841

open OMA.S_mo_168841

theorem OMA.solution : type_of% @OMA.S_mo_168841.main := by
  intro H inst
  refine ⟨fun a b => ⟨compl_sup_distrib a b, compl_compl_inf_distrib a b,
    compl_compl_compl a⟩, ⟨by rw [compl_bot, compl_top], by rw [compl_top, compl_bot]⟩, ?_, ?_⟩
  · intro a b ha hb
    unfold regSup
    refine ⟨by rw [compl_compl_inf_distrib, ha, hb], compl_compl_compl a,
      compl_compl_compl ((a ⊔ b)ᶜ), le_sup_left.trans le_compl_compl,
      le_sup_right.trans le_compl_compl, ?_, ?_, inf_compl_eq_bot⟩
    · intro c hc hac hbc
      exact (compl_anti (compl_anti (sup_le hac hbc))).trans hc.le
    · rw [compl_sup_distrib, inf_compl_eq_bot, compl_bot]
  · intro a b c ha _ _
    unfold regSup
    rw [← inf_sup_left, compl_compl_inf_distrib, ha]
