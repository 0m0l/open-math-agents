import OMAStatements.S_mo_116176


open OMA.S_mo_116176

theorem OMA.solution : type_of% @OMA.S_mo_116176.main := by
  intro G _ _ _
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h ⊤ Subgroup.normal_top
    by_contra hcyc
    obtain ⟨M, hM, hxM⟩ := (eq_top_or_exists_le_coatom (Subgroup.zpowers x)).resolve_left
      fun htop => hcyc ⟨x, fun y => Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top y)⟩
    have := Subgroup.normalizer_eq_top_iff.mp (hM.2 _
      (Group.normalizerCondition_of_isNilpotent M (lt_top_iff_ne_top.mpr hM.1)))
    exact hM.1 (top_le_iff.mp (hx ▸ Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.2 (hxM (Subgroup.mem_zpowers x)))))
  · intro hcyc N hN
    obtain ⟨g, hg⟩ := (inferInstance : IsCyclic N).exists_generator
    refine ⟨(g : G), le_antisymm (fun y hy => ?_)
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 g.2))⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨y, hy⟩)
    rw [← show (g : G) ^ k = y by simpa using congrArg Subtype.val hk]
    exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton _)) k
