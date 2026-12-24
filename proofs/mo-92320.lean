import OMAStatements.S_mo_92320

open OMA.S_mo_92320

private lemma separatesPoints_cofiniteSubalgebra (X : Type*) [TopologicalSpace X] :
    (cofiniteSubalgebra X).SeparatesPoints := by
  intro u v huv
  have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
  obtain ⟨F, hF⟩ : ∃ F : Finset X, u.1 F ≠ v.1 F := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨hfun, hu0, hv1, hrange⟩ :=
    exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := u.1 F))
      (isClosed_singleton (x := v.1 F))
      (Set.disjoint_singleton.mpr hF)
  let g : BoundedContinuousFunction { x : X // x ∉ F } ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => hfun (stoneCechUnit x), hfun.continuous.comp continuous_stoneCechUnit⟩
      1
      (fun x y => by
        change dist (hfun (stoneCechUnit x)) (hfun (stoneCechUnit y)) ≤ 1
        rw [Real.dist_eq, abs_le]
        have hx := hrange (stoneCechUnit x)
        have hy := hrange (stoneCechUnit y)
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
  refine ⟨inducedFun F g, ⟨inducedFun F g, Algebra.subset_adjoin ⟨F, g, rfl⟩, rfl⟩, ?_⟩
  have hcomp : IsCompact (closure (Set.range g)) := g.isBounded_range.isCompact_closure
  let _ : CompactSpace (closure (Set.range g)) := isCompact_iff_compactSpace.mp hcomp
  let g' : { x : X // x ∉ F } → closure (Set.range g) :=
    fun x => ⟨g x, subset_closure (Set.mem_range_self x)⟩
  have hg' : Continuous g' := g.continuous.subtype_mk _
  have heq : (fun z : StoneCech { x : X // x ∉ F } => (stoneCechExtend hg' z).1) = hfun := by
    apply stoneCech_hom_ext (continuous_subtype_val.comp (continuous_stoneCechExtend hg'))
      hfun.continuous
    ext x
    change (stoneCechExtend hg' (stoneCechUnit x)).1 = hfun (stoneCechUnit x)
    have h1 : stoneCechExtend hg' (stoneCechUnit x) = g' x :=
      congrFun (stoneCechExtend_extends hg') x
    rw [h1]
    rfl
  have hfu : inducedFun F g u = 0 := by
    change (stoneCechExtend hg' (u.1 F)).1 = 0
    rw [congrFun heq (u.1 F)]
    exact hu0 rfl
  have hfv : inducedFun F g v = 1 := by
    change (stoneCechExtend hg' (v.1 F)).1 = 1
    rw [congrFun heq (v.1 F)]
    exact hv1 rfl
  rw [hfu, hfv]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_92320.main := by
  intro X _ _
  exact ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (cofiniteSubalgebra X) (separatesPoints_cofiniteSubalgebra X)
