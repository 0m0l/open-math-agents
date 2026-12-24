import OMAStatements.S_mo_228315

open OMA.S_mo_228315
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_228315.main := by
  classical
  intro k _ X Y _ _ πX πY _ _ hX hY f U
  dsimp only
  letI : X.IsSeparated := hX.separated
  letI : Y.IsSeparated := hY.separated
  let g := f.toPartialMap
  intro hw _ hf x hx
  let r := g.hom ∣_ U
  let F := pullback r x
  let a : F ⟶ _ := pullback.fst r x
  let b : F ⟶ _ := pullback.snd r x
  let j := (g.hom ⁻¹ᵁ U).ι
  let i : F ⟶ Y := a ≫ j ≫ g.domain.ι
  haveI : IsFinite r := hf
  haveI : IsFinite b := by dsimp [b]; infer_instance
  haveI : IsClosedImmersion x := isClosedImmersion_of_comp_eq_id (U.ι ≫ πX) x hx
  haveI : IsClosedImmersion a := by dsimp [a]; infer_instance
  have hi : Function.Injective i :=
    g.domain.ι.isOpenEmbedding.injective.comp
      (j.isOpenEmbedding.injective.comp a.isClosedEmbedding.injective)
  have hbase : i ≫ πY = b := calc
    i ≫ πY = a ≫ j ≫ g.domain.ι ≫ πY := by simp only [i, Category.assoc]
    _ = a ≫ j ≫ g.hom ≫ πX := by rw [← hw]
    _ = a ≫ r ≫ U.ι ≫ πX := by rw [morphismRestrict_ι_assoc]
    _ = b ≫ x ≫ U.ι ≫ πX := pullback.condition_assoc (U.ι ≫ πX)
    _ = b := by rw [hx, Category.comp_id]
  haveI : IsProper (i ≫ πY) := by rw [hbase]; infer_instance
  haveI : IsProper i := IsProper.of_comp i πY
  haveI : IsArtinianScheme F :=
    { toIsLocallyArtinian := IsLocallyArtinian.of_locallyQuasiFinite b
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace b }
  let q : F → ClosedPoint Y := fun p =>
    ⟨i p, by simpa only [Set.image_singleton] using i.isClosedMap {p} isClosed_singleton⟩
  have hq : Function.Injective q := by
    intro p p' h
    apply hi
    exact congrArg (fun y : ClosedPoint Y => y.val) h
  let w : F → ℤ := fun p => localLength F p
  let c := Function.extend q w (fun _ => 0)
  have hz (y : ClosedPoint Y) (hy : y ∉ Set.range q) : c y = 0 :=
    Function.extend_apply' _ _ _ hy
  have hs : (Function.support c).Finite :=
    (Set.finite_range q).subset (fun y hy => by
      by_contra hn
      exact hy (hz y hn))
  refine ⟨Finsupp.ofSupportFinite c hs, ?_, ?_⟩
  · intro p
    refine ⟨q p, rfl, ?_⟩
    change c (q p) = w p
    exact hq.extend_apply w (fun _ => 0) p
  · intro y hy
    exact hz y (fun ⟨p, hp⟩ => hy ⟨p, congrArg (fun z : ClosedPoint Y => z.val) hp⟩)
