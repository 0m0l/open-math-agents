import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H1_R1

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H1_R1.H1 := by
  classical
  intro V _ G h
  obtain ⟨e⟩ := h
  have hV : Fintype.card V = 5 := by simpa using Fintype.card_congr e.toEquiv
  have hTop : G = ⊤ := by
    ext u v
    rw [← e.map_rel_iff, SimpleGraph.top_adj, SimpleGraph.top_adj]
    exact e.toEquiv.injective.ne_iff
  subst G
  refine ⟨?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hV]
    decide
  · intro S hS hProper
    have hPos : 0 < S.ncard := (Set.ncard_pos (s := S)).mpr hS
    have hLt : S.ncard < 5 := by simpa [Nat.card_eq_fintype_card, hV] using Set.ncard_lt_card hProper
    have he : (((⊤ : SimpleGraph V).induce S).edgeSet.ncard) ≤ S.ncard.choose 2 := by
      rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset]
      simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
        ((⊤ : SimpleGraph V).induce S).card_edgeFinset_le_card_choose_two
    generalize ((⊤ : SimpleGraph V).induce S).edgeSet.ncard = m at he ⊢
    interval_cases S.ncard <;> norm_num [Nat.choose] at he ⊢ <;> omega
