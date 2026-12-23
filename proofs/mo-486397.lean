import OMAStatements.S_mo_486397

theorem OMA.solution : type_of% @OMA.S_mo_486397.main := by
  intro G _ n
  refine ⟨inferInstance, Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_succ n),
    Subgroup.lowerCentralSeries_succ ⊤ n, ?_⟩
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨n, ?_⟩
  let q := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries n)
  have htop : (⊤ : Subgroup G).map q = ⊤ :=
    Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective _)
  rw [← htop, ← Subgroup.map_lowerCentralSeries]
  rw [eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  exact (QuotientGroup.eq_one_iff x).mpr hx
