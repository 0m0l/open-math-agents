import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R2_H2_R1.H2 := by
  classical
  intro L r S hblock
  let C := S.powerset.filter fun T => (∏ p ∈ T, p) ≡ 1 [MOD L]
  have hC : C.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    rw [Finset.prod_empty]
  obtain ⟨T, ht, hmax⟩ := Finset.exists_max_image C Finset.card hC
  obtain ⟨hs, hm⟩ := Finset.mem_filter.mp ht
  have hT := Finset.mem_powerset.mp hs
  refine ⟨T, hT, ?_, hm⟩
  by_contra! h
  obtain ⟨B, hb, hne, hmod⟩ := hblock (S \ T) Finset.sdiff_subset h
  have hd : Disjoint T B := Finset.disjoint_left.mpr fun _ ht' hb' =>
    (Finset.mem_sdiff.mp (hb hb')).2 ht'
  have hu : T ∪ B ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset hT (hb.trans Finset.sdiff_subset)), ?_⟩
    rw [Finset.prod_union hd]
    simpa only [one_mul] using hm.mul hmod
  have hle := hmax _ hu
  rw [Finset.card_union_of_disjoint hd] at hle
  exact (Nat.not_lt_of_le hle) (Nat.lt_add_of_pos_right (Finset.card_pos.mpr hne))
