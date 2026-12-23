import OMAStatements.S_mo_332915
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.ReImTopology

theorem OMA.solution : type_of% @OMA.S_mo_332915.main := by
  have hd : IsTotallyDisconnected cantorSet :=
    totallyDisconnectedSpace_subtype_iff.mp
      cantorSetHomeomorphNatToBool.symm.totallyDisconnectedSpace
  have hr : interior cantorSet = ∅ := by
    by_contra h
    obtain ⟨a, b, hab, hs⟩ :=
      isOpen_interior.exists_Ioo_subset (Set.nonempty_iff_ne_empty.mpr h)
    have hsub := hd _ (hs.trans interior_subset) isPreconnected_Ioo
    obtain ⟨x, hax, hxb⟩ := exists_between hab
    obtain ⟨y, hxy, hyb⟩ := exists_between hxb
    exact hxy.ne (hsub ⟨hax, hxb⟩ ⟨hax.trans hxy, hyb⟩)
  have hc : interior (Complex.ofReal '' cantorSet) = ∅ := by
    have hs : Complex.ofReal '' cantorSet ⊆ Complex.re ⁻¹' cantorSet := by
      rintro _ ⟨x, hx, rfl⟩
      simpa using hx
    apply Set.eq_empty_of_subset_empty
    simpa only [Complex.interior_preimage_re, hr, Set.preimage_empty] using interior_mono hs
  exact ⟨⟨isClosed_cantorSet, hr⟩,
    ⟨isClosed_cantorSet.isOpen_compl, interior_eq_empty_iff_dense_compl.mp hr⟩,
    ⟨(isCompact_cantorSet.image Complex.continuous_ofReal).isClosed.isOpen_compl,
      interior_eq_empty_iff_dense_compl.mp hc⟩⟩
