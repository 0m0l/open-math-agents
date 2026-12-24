import OMAStatements.S_mo_486397

open OMA.S_mo_486397

theorem OMA.solution : type_of% @OMA.S_mo_486397.main := by
  intro G _ n
  let S := (⊤ : Subgroup G).lowerCentralSeries n
  refine ⟨inferInstance, Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_succ n), rfl, ?_⟩
  apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
  refine ⟨n, ?_⟩
  rw [← Subgroup.map_top_of_surjective (QuotientGroup.mk' S) (QuotientGroup.mk'_surjective S),
    ← Subgroup.map_lowerCentralSeries, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
