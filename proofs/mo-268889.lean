import OMAStatements.S_mo_268889

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_268889.main := by
  constructor
  · intro S hS
    exact hS.measure_zero volume
  · intro Y hY
    have hinterval : ∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ Y := by
      intro a b hab hsub
      have hle := Cardinal.mk_le_mk_of_subset hsub
      rw [Cardinal.mk_Ioo_real hab] at hle
      exact (not_le_of_gt hY) hle
    refine ⟨hinterval, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro x hx
    obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hx)
    exact hinterval a b (ha.trans hb) hsub
