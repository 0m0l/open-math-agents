import OMAStatements.S_mo_203597

open AlgebraicGeometry CategoryTheory Limits Opposite OMA.S_mo_203597
open scoped TensorProduct MonObj

namespace OMA.P_mo_203597

universe u

noncomputable def constantPointsIso {C' C S : Scheme.{u}} (π : C' ⟶ C)
    (b : C ⟶ S) (G : Grp (Over S)) :
    weilFunctor π (constantGroup (π ≫ b) G).X ≅ constantPoints π b G :=
  Functor.isoWhiskerLeft (Over.pullback π).op
    ((Over.mapPullbackAdj (π ≫ b)).compYonedaIso.app G.X)

theorem equivalentDefinitions {C' C : Scheme.{u}} (π : C' ⟶ C)
    (G' : Grp (Over C')) (W : Over C) :
    Nonempty (yoneda.obj W ≅ weilFunctor π G'.X) ↔
      ∃ h : GrpObj W,
        Nonempty (sectionSheaf (Grp.mk W (grp := h)) ≅ directImage π (sectionSheaf G')) := by
  let F := directImage π (sectionSheaf G')
  constructor
  · rintro ⟨e⟩
    let r : (F.obj ⋙ forget GrpCat).RepresentableBy W :=
      Functor.representableByEquiv.symm e
    let h := GrpObj.ofRepresentableBy W F.obj r
    exact ⟨h, ⟨(fullyFaithfulSheafToPresheaf (bigZariski C) GrpCat).preimageIso
      (yonedaGrpObjIsoOfRepresentableBy W F.obj r)⟩⟩
  · rintro ⟨h, ⟨e⟩⟩
    exact ⟨Functor.isoWhiskerRight ((sheafToPresheaf (bigZariski C) GrpCat).mapIso e)
      (forget GrpCat)⟩

end OMA.P_mo_203597

theorem OMA.solution : type_of% @OMA.S_mo_203597.main := by
  refine ⟨fun π G' W => OMA.P_mo_203597.equivalentDefinitions π G' W, ?_, ?_⟩
  · intro C' C S π b G
    exact ⟨OMA.P_mo_203597.constantPointsIso π b G⟩
  · intro C' C S π b G A B D _ _ _ _ _ i j f g h
    let l := Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : D →+* D ⊗[A] B))
    let r := Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight.toRingHom : B →+* D ⊗[A] B))
    have hTop : IsPullback l r g f := by
      refine (IsPullback.of_hasPullback g f).of_iso' (pullbackSpecIso A D B).symm
        (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
      · simp [l, g, f]
      · simp [r, g, f]
    have hTotal : IsPullback l (r ≫ j) (g ≫ i) π := hTop.paste_vert h.flip
    let T : Over C := Over.mk (g ≫ i)
    let U := (Over.map (π ≫ b)).obj ((Over.pullback π).obj T)
    let e : Over.mk (l ≫ g ≫ i ≫ b) ≅ U :=
      Over.isoMk hTotal.isoPullback (by
        change hTotal.isoPullback.hom ≫ pullback.snd (g ≫ i) π ≫ π ≫ b =
          l ≫ g ≫ i ≫ b
        rw [← Category.assoc (pullback.snd (g ≫ i) π) π b, ← pullback.condition]
        simp [← Category.assoc, hTotal.isoPullback_hom_fst])
    let adj := Over.mapPullbackAdj (π ≫ b)
    let eAdj : (U ⟶ G.X) ≃* ((Over.pullback π).obj T ⟶ (constantGroup (π ≫ b) G).X) :=
      { toEquiv := adj.homEquiv _ _
        map_mul' := by
          intro x y
          simp only [Equiv.toFun_as_coe, Adjunction.homEquiv_unit, Functor.map_mul,
            MonObj.comp_mul]
          with_unfolding_all rfl }
    let eChart : (U ⟶ G.X) ≃* (Over.mk (l ≫ g ≫ i ≫ b) ⟶ G.X) :=
      { toEquiv := e.symm.homCongr (Iso.refl G.X)
        map_mul' := by
          intro x y
          simp [Iso.homCongr, MonObj.comp_mul] }
    exact ⟨eAdj.symm.trans eChart⟩
