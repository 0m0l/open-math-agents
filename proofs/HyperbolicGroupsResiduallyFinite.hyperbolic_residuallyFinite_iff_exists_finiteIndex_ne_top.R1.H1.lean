import OMAReductions.R_HyperbolicGroupsResiduallyFinite_hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top_R1

-- Step HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top.R1.H1: hypothesis H1 of reduction HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top.R1

/-!
A non-trivial group has an element `g ≠ 1`. If the group is residually finite, some finite-index
normal subgroup misses `g`, so it is a proper subgroup of finite index.
-/

theorem OMA.solution :
    OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top_R1.H1 :=
  fun hall G _ _ _ => by
  have := hall G
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hg
  exact ⟨H.toSubgroup, fun h => hH (FiniteIndexNormalSubgroup.mem_toSubgroup_iff.1 (h ▸ Subgroup.mem_top g)),
    H.isFiniteIndex'⟩
