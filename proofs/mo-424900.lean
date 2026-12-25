import OMAStatements.S_mo_424900
/-- Direct unfolding: both inclusions say `∀ a ∈ A, ∀ b ∈ B, r a b`; the rest follows. -/
theorem OMA.solution : type_of% @OMA.S_mo_424900.main := by
  intro α β r
  simp only [OMA.S_mo_424900.perpR, OMA.S_mo_424900.perpL]
  refine ⟨fun A B => ⟨fun h a ha b hb => h hb a ha, fun h b hb a ha => h ha b hb⟩,
    fun A a ha b hb => hb a ha, fun B b hb a ha => ha b hb,
    fun A A' hAA' b hb a ha => hb a (hAA' ha), fun A => ?_⟩
  ext b
  simp only [Set.mem_setOf_eq]
  exact ⟨fun h a ha => h a (fun b' hb' => hb' a ha), fun h a ha => ha b h⟩
