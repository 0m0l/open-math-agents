import OMAStatements.S_mo_492224

open CategoryTheory CategoryTheory.Limits Topology

namespace OMA.S_mo_492224

private abbrev Cantor := ℕ → Bool

private abbrev Stage := {K : Set Cantor // K.Countable ∧ IsCompact K}

private def singletonStage (x : Cantor) : Stage :=
  ⟨{x}, Set.countable_singleton x, isCompact_singleton⟩

private theorem filteredStages : IsFiltered Stage where
  nonempty := ⟨singletonStage (fun _ => false)⟩
  cocone_objs K L := by
    let U : Stage := ⟨K.val ∪ L.val, K.property.1.union L.property.1,
      K.property.2.union L.property.2⟩
    exact ⟨U, homOfLE (show K.val ⊆ U.val from Set.subset_union_left),
      homOfLE (show L.val ⊆ U.val from Set.subset_union_right), trivial⟩
  cocone_maps _ _ f g := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

private def stageSpace (K : Stage) : Profinite :=
  let _ : CompactSpace K.val := isCompact_iff_compactSpace.mp K.property.2
  Profinite.of K.val

private def stageDiagram : Stage ⥤ Profinite where
  obj := stageSpace
  map {K L} h :=
    let _ : CompactSpace K.val := isCompact_iff_compactSpace.mp K.property.2
    let _ : CompactSpace L.val := isCompact_iff_compactSpace.mp L.property.2
    CompHausLike.ofHom _
      { toFun := fun x => ⟨x.val, leOfHom h x.property⟩
        continuous_toFun := continuous_subtype_val.subtype_mk _ }
  map_id K := by ext x; rfl
  map_comp f g := by ext x; rfl

private abbrev topDiagram : Stage ⥤ TopCat := stageDiagram ⋙ Profinite.toTopCat

private def cantorCocone : Cocone topDiagram where
  pt := TopCat.of Cantor
  ι :=
    { app := fun _ => TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      naturality := by intros; ext x; rfl }

private def glue (s : Cocone topDiagram) (x : Cantor) : s.pt :=
  s.ι.app (singletonStage x) ⟨x, Set.mem_singleton x⟩

private theorem glue_apply (s : Cocone topDiagram) (K : Stage) (x : K.val) :
    glue s x.val = s.ι.app K x := by
  let h : singletonStage x.val ⟶ K :=
    homOfLE (show {x.val} ⊆ K.val from Set.singleton_subset_iff.mpr x.property)
  have w := s.w h
  exact (congrArg (fun f : topDiagram.obj (singletonStage x.val) ⟶ s.pt =>
    f ⟨x.val, Set.mem_singleton x.val⟩) w).symm

private theorem glue_continuous (s : Cocone topDiagram) : Continuous (glue s) := by
  have coherent : IsCoherentWith {K : Set Cantor | K.Countable ∧ IsCompact K} :=
    IsCoherentWith.of_seq fun {_ _} h =>
      ⟨(Set.countable_range _).insert _, h.isCompact_insert_range⟩
  refine coherent.continuous_iff.mpr (fun K hK => ?_)
  rw [continuousOn_iff_continuous_domRestrict]
  let j : Stage := ⟨K, hK⟩
  exact (s.ι.app j).hom.continuous.congr (fun x => (glue_apply s j x).symm)

private def cantorIsColimit : IsColimit cantorCocone where
  desc s := TopCat.ofHom ⟨glue s, glue_continuous s⟩
  fac s K := by
    ext x
    exact glue_apply s K x
  uniq s m hm := by
    ext x
    exact congrArg (fun f : topDiagram.obj (singletonStage x) ⟶ s.pt =>
      f ⟨x, Set.mem_singleton x⟩) (hm (singletonStage x))

private theorem cantor_not_countable : ¬ Countable Cantor := by
  intro hc
  obtain ⟨f, hf⟩ := exists_surjective_nat Cantor
  obtain ⟨n, hn⟩ := hf (fun i => !(f i i))
  have h := congrFun hn n
  cases hfn : f n n <;> simp [hfn] at h

end OMA.S_mo_492224

open OMA.S_mo_492224

theorem OMA.solution : type_of% @OMA.S_mo_492224.main := by
  let e := cantorIsColimit.coconePointUniqueUpToIso (colimit.isColimit topDiagram)
  refine ⟨Stage, inferInstance, filteredStages, stageDiagram, Profinite.of Cantor, e.hom, ?_⟩
  rintro ⟨j, g, hg⟩
  change cantorCocone.pt ⟶ topDiagram.obj j at g
  have hι : colimit.ι topDiagram j ≫ e.inv = cantorCocone.ι.app j :=
    IsColimit.comp_coconePointUniqueUpToIso_inv cantorIsColimit (colimit.isColimit topDiagram) j
  have h : g ≫ cantorCocone.ι.app j = 𝟙 cantorCocone.pt := by
    calc
      g ≫ cantorCocone.ι.app j = g ≫ (colimit.ι topDiagram j ≫ e.inv) :=
        congrArg (fun k => g ≫ k) hι.symm
      _ = (g ≫ colimit.ι topDiagram j) ≫ e.inv := (Category.assoc _ _ _).symm
      _ = e.hom ≫ e.inv := congrArg (fun k : cantorCocone.pt ⟶ colimit topDiagram => k ≫ e.inv) hg
      _ = 𝟙 cantorCocone.pt := e.hom_inv_id
  apply cantor_not_countable
  have eq : j.val = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : (g x).val = x := congrArg (fun f : cantorCocone.pt ⟶ cantorCocone.pt => f x) h
    exact hx ▸ (g x).property
  exact Set.countable_univ_iff.mp (eq ▸ j.property.1)
