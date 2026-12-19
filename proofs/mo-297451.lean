import OMAStatements.S_mo_297451

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open OMA.S_mo_297451 (G)

theorem OMA.solution : type_of% @OMA.S_mo_297451.main := by
  classical
  let point : G := SingleObj.star (ZMod 2)
  let _ : IsFiltered G :=
    { nonempty := ⟨point⟩
      cocone_objs := fun X Y => ⟨point, 0, 0, trivial⟩
      cocone_maps := by
        intro X Y f g
        exact ⟨point, 0, by simp⟩ }

  let P : Gᵒᵖ ⥤ Type := (Functor.const Gᵒᵖ).obj PUnit
  let toP (X : Gᵒᵖ ⥤ Type) : X ⟶ P :=
    { app := fun _ => ↾fun _ => PUnit.unit
      naturality := by
        intro X Y f
        ext x
        exact @Subsingleton.elim PUnit inferInstance _ _ }
  have toP_unique {X : Gᵒᵖ ⥤ Type} (f g : X ⟶ P) : f = g := by
    ext c x
    exact @Subsingleton.elim PUnit inferInstance _ _
  let sectionAt (j : G) : P ⟶ yoneda.obj j :=
    { app := fun _ => ↾fun _ => (0 : ZMod 2)
      naturality := by
        intro X Y f
        ext x
        change (0 : ZMod 2) = 0 * f.unop
        rw [zero_mul] }
  let sectionP := sectionAt point
  have section_comp (X : G) (u : point ⟶ X) :
      sectionP ≫ yoneda.map u = sectionAt X := by
    ext c x
    change (0 : c.unop ⟶ point) ≫ u = 0
    simp
  have section_retract : sectionP ≫ toP (yoneda.obj point) = 𝟙 P :=
    toP_unique _ _
  have section_zero (j : G) :
      toP (yoneda.obj j) ≫ sectionP = yoneda.map (0 : j ⟶ point) := by
    ext c x
    change (0 : c.unop ⟶ point) = x ≫ (0 : j ⟶ point)
    simp
  let c : Cocone (𝟭 G ⋙ yoneda) :=
    { pt := P
      ι :=
        { app := fun j => toP (yoneda.obj j)
          naturality := fun _ _ _ => toP_unique _ _ } }
  have c_colimit : IsColimit c :=
    { desc := fun t => sectionP ≫ t.ι.app point
      fac := by
        intro t j
        change toP (yoneda.obj j) ≫ sectionP ≫ t.ι.app point = t.ι.app j
        rw [← Category.assoc, section_zero]
        exact t.w (0 : j ⟶ point)
      uniq := by
        intro t m hm
        have h := congrArg (fun k => sectionP ≫ k) (hm point)
        change sectionP ≫ (toP (yoneda.obj point) ≫ m) =
          sectionP ≫ t.ι.app point at h
        simpa [← Category.assoc, section_retract] using h }
  have indP : IsIndObject P :=
    IsIndObject.mk (IndObjectPresentation.ofCocone c c_colimit)

  have fromP_unique {X : Gᵒᵖ ⥤ Type} (hX : IsIndObject X) (f g : P ⟶ X) : f = g := by
    let _ : IsFiltered (CostructuredArrow yoneda X) := (isIndObject_iff X).mp hX |>.1
    let a : CostructuredArrow yoneda X :=
      CostructuredArrow.mk (toP (yoneda.obj point) ≫ f)
    let b : CostructuredArrow yoneda X :=
      CostructuredArrow.mk (toP (yoneda.obj point) ≫ g)
    let u := IsFiltered.leftToMax a b
    let v := IsFiltered.rightToMax a b
    have hu := CostructuredArrow.w u
    have hv := CostructuredArrow.w v
    have h := calc
      sectionP ≫ (toP (yoneda.obj point) ≫ f) =
          sectionP ≫ (yoneda.map u.left ≫ (IsFiltered.max a b).hom) :=
        congrArg (fun k => sectionP ≫ k) hu.symm
      _ = sectionP ≫ (yoneda.map v.left ≫ (IsFiltered.max a b).hom) := by
        rw [← Category.assoc, ← Category.assoc, section_comp, section_comp]
      _ = sectionP ≫ (toP (yoneda.obj point) ≫ g) :=
        congrArg (fun k => sectionP ≫ k) hv
    simpa [← Category.assoc, section_retract] using h
  have fromP_exists {X : Gᵒᵖ ⥤ Type} (hX : IsIndObject X) : Nonempty (P ⟶ X) := by
    let _ : IsFiltered (CostructuredArrow yoneda X) := (isIndObject_iff X).mp hX |>.1
    let a : CostructuredArrow yoneda X := Classical.choice IsFiltered.nonempty
    have ha : a.left = point := Subsingleton.elim _ _
    exact ⟨sectionP ≫ yoneda.map (eqToHom ha.symm) ≫ a.hom⟩

  let sub : ObjectProperty.FullSubcategory (IsIndObject (C := G)) := ⟨P, indP⟩
  let z : Ind G := (Ind.equivalence G).inverse.obj sub
  have z_rep : (Ind.inclusion G).obj z ≅ P :=
    (ObjectProperty.ι (IsIndObject (C := G))).mapIso
      ((Ind.equivalence G).counitIso.app sub)
  have zero : IsZero z := by
    let ff := Ind.inclusion.fullyFaithful (C := G)
    refine ⟨?_, ?_⟩
    · intro X
      let a := (fromP_exists (Ind.isIndObject_inclusion_obj X)).some
      refine ⟨⟨⟨ff.preimage (z_rep.hom ≫ a)⟩, ?_⟩⟩
      intro f
      change f = ff.preimage (z_rep.hom ≫ a)
      apply ff.map_injective
      rw [ff.map_preimage]
      apply (cancel_epi z_rep.inv).mp
      rw [Iso.inv_hom_id_assoc]
      exact fromP_unique (Ind.isIndObject_inclusion_obj X) _ _
    · intro X
      refine ⟨⟨⟨ff.preimage (toP ((Ind.inclusion G).obj X) ≫ z_rep.inv)⟩, ?_⟩⟩
      intro f
      change f = ff.preimage (toP ((Ind.inclusion G).obj X) ≫ z_rep.inv)
      apply ff.map_injective
      rw [ff.map_preimage]
      apply (cancel_mono z_rep.hom).mp
      rw [Category.assoc, z_rep.inv_hom_id, Category.comp_id]
      exact toP_unique _ _

  let F : Ind G ⥤ Ind G := (Functor.const (Ind G)).obj z
  refine ⟨F, F, ?_, ?_, ?_⟩
  · refine ⟨Adjunction.mk ?_ ?_ ?_ ?_⟩
    · exact
        { app := fun X => zero.from_ X
          naturality := fun _ _ _ => zero.eq_of_tgt _ _ }
    · exact
        { app := fun X => zero.to_ X
          naturality := fun _ _ _ => zero.eq_of_src _ _ }
    · intro X
      exact zero.eq_of_src _ _
    · intro X
      exact zero.eq_of_src _ _
  · intro lam
    refine ⟨?_⟩
    intro T η _
    refine ⟨⟨?_⟩⟩
    refine @IsInitial.ofUnique _ _ _ ?_
    intro E
    let h : T ⋙ F ⟶ E.right :=
      { app := fun X => zero.to_ (E.right.obj X)
        naturality := fun _ _ _ => zero.eq_of_src _ _ }
    refine ⟨⟨StructuredArrow.homMk h (by
      ext X
      exact zero.eq_of_src _ _)⟩, ?_⟩
    intro f
    ext X
    exact zero.eq_of_src _ _
  · rintro ⟨H, unit, lifting⟩
    let e : H ⟶ H := SingleObj.natTrans (0 : H.obj point ⟶ H.obj point)
      (fun a => by simp)
    have h : unit ≫ whiskerRight e Ind.yoneda =
        unit ≫ whiskerRight (𝟙 H) Ind.yoneda := by
      ext X
      exact zero.eq_of_src _ _
    have he := (lifting H).1 h
    have absurd := NatTrans.congr_app he point
    change (0 : ZMod 2) = 1 at absurd
    exact zero_ne_one absurd
