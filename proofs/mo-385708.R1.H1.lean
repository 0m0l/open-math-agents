import OMAReductions.R_mo_385708_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_385708

private theorem fg_of_le_unit_image {K G : Type*} [Field K] [NumberField K] [Group G]
    (f : (NumberField.RingOfIntegers K)ˣ →* G) (S : Subgroup G)
    (hS : S ≤ f.range) : S.FG := by
  classical
  let P := S.comap f
  have hfg : P.toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  have hP : P.FG := (Subgroup.fg_iff_add_fg P).2 (by
    simpa only [AddSubgroup.toIntSubmodule_toAddSubgroup] using
      (Submodule.fg_iff_addSubgroup_fg _).1 hfg)
  obtain ⟨s, hs⟩ := hP
  refine ⟨s.image f, ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, hs]
  exact Subgroup.map_comap_eq_self hS

theorem OMA.solution : OMA.R_mo_385708_R1.H1 := by
  intro n I _ x₀
  dsimp only
  rintro ⟨K, k, hK, e, he⟩
  letI := k
  letI := hK
  exact fg_of_le_unit_image _ _ he
