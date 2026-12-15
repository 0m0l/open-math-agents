import OMAStatements.S_mo_447034
open Cardinal

-- Term-mode proof: a nonzero p meets some ground cover; conversely a strengthening q of the complement lies below the cover S union T.
theorem OMA.solution : type_of% @OMA.S_mo_447034.main := fun _ _ _ _ _ hi hk => ⟨fun hb a ha p hp =>
  let ⟨Y, hY⟩ := not_forall.1 (disjoint_iSup_iff.not.1 (hb a ha ▸ disjoint_top.not.2 hp))
  ⟨_, mt disjoint_iff.2 hY, inf_le_left, Y.2.le.trans' (mk_le_mk_of_subset fun k ⟨i, h⟩ => by_contra fun hn => h ((iSup_disjoint_iff.2 fun l => (ha i).2 (ne_of_mem_of_not_mem l.2 hn)).mono_left (inf_le_right.trans (iInf_le _ i))))⟩,
  fun hc a ha => compl_eq_bot.1 (by_contra fun h =>
    let ⟨q, hq, hqp, hs⟩ := hc a ha _ h
    let ⟨T, hT⟩ := le_mk_iff_exists_set.1 hk
    hq ((le_compl_iff_disjoint_right.1 hqp).eq_bot_of_le (le_iSup_of_le ⟨_ ∪ T, ((mk_union_le _ T).trans (add_le_of_le hi hs hT.le)).antisymm (hT ▸ mk_le_mk_of_subset Set.subset_union_right)⟩ (le_iInf fun i => by
      nth_rw 1 [← inf_top_eq q, ← (ha i).1, inf_iSup_eq]
      refine iSup_le fun k => ?_
      by_cases h : Disjoint q (a i k)
      exacts [h.eq_bot ▸ bot_le, le_iSup_of_le ⟨k, .inl ⟨i, h⟩⟩ inf_le_right]))))⟩
