import OMAStatements.S_mo_332236

namespace OMA_mo_332236

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

private abbrev ZRing : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ)
private abbrev ZPolyRing : CommRingCat.{u} := CommRingCat.of (Polynomial (ULift.{u} ℤ))

private def downIntHom : ULift.{u} ℤ →+* ℤ where
  toFun := ULift.down
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma uLiftInt_ringHom_ext {R : Type u} [CommRing R] (f g : ULift.{u} ℤ →+* R) : f = g := by
  ext ⟨n⟩
  have h1 : (ULift.up n : ULift.{u} ℤ) = (n : ULift.{u} ℤ) := rfl
  rw [h1, map_intCast, map_intCast]

private def baseS : Scheme.{u} := Spec ZRing

private def gaScheme : Over baseS.{u} :=
  Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : ULift.{u} ℤ →+* Polynomial (ULift.{u} ℤ))))

private def HFun : (Over baseS.{u})ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Multiplicative Γ(T.unop.left, ⊤))
  map f := GrpCat.ofHom
    { toFun := fun x => Multiplicative.ofAdd (f.unop.left.appTop.hom (Multiplicative.toAdd x))
      map_one' := by
        change Multiplicative.ofAdd (f.unop.left.appTop.hom 0) = Multiplicative.ofAdd 0
        rw [map_zero]
      map_mul' := fun x y => by
        change Multiplicative.ofAdd
            (f.unop.left.appTop.hom (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
          Multiplicative.ofAdd (f.unop.left.appTop.hom (Multiplicative.toAdd x) +
            f.unop.left.appTop.hom (Multiplicative.toAdd y))
        rw [map_add] }
  map_id T := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Multiplicative.toAdd.injective
    change (Scheme.Hom.appTop (𝟙 T.unop.left)).hom (Multiplicative.toAdd x) = Multiplicative.toAdd x
    simp
    rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Multiplicative.toAdd.injective
    change (Scheme.Hom.appTop (g.unop.left ≫ f.unop.left)).hom (Multiplicative.toAdd x) =
      g.unop.left.appTop.hom (f.unop.left.appTop.hom (Multiplicative.toAdd x))
    simp [Scheme.Hom.appTop]
    rfl

private def KFun : (Over baseS.{u})ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Multiplicative (AddSubgroup.zmultiples (1 : Γ(T.unop.left, ⊤))))
  map f := GrpCat.ofHom
    { toFun := fun x => Multiplicative.ofAdd
        ⟨f.unop.left.appTop.hom (Multiplicative.toAdd x).1, by
          rcases (Multiplicative.toAdd x).2 with ⟨n, hn⟩
          refine ⟨n, ?_⟩
          rw [← hn, map_zsmul, map_one]⟩
      map_one' := by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        change f.unop.left.appTop.hom 0 = 0
        rw [map_zero]
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        change f.unop.left.appTop.hom ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1) =
          f.unop.left.appTop.hom (Multiplicative.toAdd x).1 +
            f.unop.left.appTop.hom (Multiplicative.toAdd y).1
        rw [map_add] }
  map_id T := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change (Scheme.Hom.appTop (𝟙 T.unop.left)).hom (Multiplicative.toAdd x).1 =
      (Multiplicative.toAdd x).1
    simp
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change (Scheme.Hom.appTop (g.unop.left ≫ f.unop.left)).hom (Multiplicative.toAdd x).1 =
      g.unop.left.appTop.hom (f.unop.left.appTop.hom (Multiplicative.toAdd x).1)
    simp [Scheme.Hom.appTop]
    rfl

private def inclKH : KFun.{u} ⟶ HFun.{u} where
  app T := GrpCat.ofHom
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  naturality _ _ _ := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    rfl

private lemma mono_inclKH (T : (Over baseS.{u})ᵒᵖ) : Mono (inclKH.app T) := by
  rw [GrpCat.mono_iff_injective]
  intro x y hxy
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  exact congrArg Multiplicative.toAdd hxy

private lemma overBaseS_hom_ext {T : Scheme.{u}} (f g : T ⟶ baseS.{u}) : f = g := by
  apply (ΓSpec.adjunction.homEquiv T (op ZRing)).symm.injective
  apply Quiver.Hom.unop_inj
  apply CommRingCat.hom_ext
  exact uLiftInt_ringHom_ext _ _

private def yonedaGaIso :
    yoneda.obj gaScheme.{u} ≅ (HFun.{u} ⋙ forget GrpCat.{u}) :=
  NatIso.ofComponents
    (fun T =>
      { hom := TypeCat.ofHom fun φ =>
          Multiplicative.ofAdd
            (((ΓSpec.adjunction.homEquiv T.unop.left (op ZPolyRing)).symm φ.left).unop.hom
              Polynomial.X)
        inv := TypeCat.ofHom fun x =>
          Over.homMk
            ((ΓSpec.adjunction.homEquiv T.unop.left (op ZPolyRing))
              (op (CommRingCat.ofHom
                (Polynomial.eval₂RingHom
                  ((Int.castRingHom Γ(T.unop.left, ⊤)).comp downIntHom)
                  (Multiplicative.toAdd x)))))
            (overBaseS_hom_ext _ _)
        hom_inv_id := by
          ext φ
          apply Over.OverMorphism.ext
          apply (ΓSpec.adjunction.homEquiv T.unop.left (op ZPolyRing)).symm.injective
          change (ΓSpec.adjunction.homEquiv T.unop.left (op ZPolyRing)).symm
              ((ΓSpec.adjunction.homEquiv T.unop.left (op ZPolyRing))
                (op (CommRingCat.ofHom
                  (Polynomial.eval₂RingHom
                    ((Int.castRingHom Γ(T.unop.left, ⊤)).comp downIntHom)
                    (((ΓSpec.adjunction.homEquiv T.unop.left (op ZPolyRing)).symm φ.left).unop.hom
                      Polynomial.X))))) =
            (ΓSpec.adjunction.homEquiv T.unop.left (op ZPolyRing)).symm φ.left
          rw [Equiv.symm_apply_apply]
          apply Quiver.Hom.unop_inj
          apply CommRingCat.hom_ext
          apply Polynomial.ringHom_ext'
          · exact uLiftInt_ringHom_ext _ _
          · exact Polynomial.eval₂_X _ _
        inv_hom_id := by
          ext x
          change Multiplicative.ofAdd
              (((ΓSpec.adjunction.homEquiv T.unop.left (op ZPolyRing)).symm
                ((ΓSpec.adjunction.homEquiv T.unop.left (op ZPolyRing))
                  (op (CommRingCat.ofHom
                    (Polynomial.eval₂RingHom
                      ((Int.castRingHom Γ(T.unop.left, ⊤)).comp downIntHom)
                      (Multiplicative.toAdd x)))))).unop.hom Polynomial.X) = x
          rw [Equiv.symm_apply_apply]
          apply Multiplicative.toAdd.injective
          exact Polynomial.eval₂_X _ _ })
    (fun {T₁ T₂} f => by
      ext φ
      dsimp only [yoneda_obj_map, Functor.comp_map, TypeCat.Fun.toFun_apply,
        ConcreteCategory.comp_apply, TypeCat.ofHom_apply, HFun]
      have hnat := ΓSpec.adjunction.homEquiv_naturality_left_symm f.unop.left φ.left
      change Multiplicative.ofAdd
          (((ΓSpec.adjunction.homEquiv T₂.unop.left (op ZPolyRing)).symm
            (f.unop.left ≫ φ.left)).unop.hom Polynomial.X) =
        Multiplicative.ofAdd
          (f.unop.left.appTop.hom
            (((ΓSpec.adjunction.homEquiv T₁.unop.left (op ZPolyRing)).symm φ.left).unop.hom
              Polynomial.X))
      rw [hnat]
      rfl)

private theorem main_proof : type_of% @OMA.S_mo_332236.main.{u} := by
  intro hall
  rcases hall baseS.{u} gaScheme.{u} HFun.{u} KFun.{u} ⟨yonedaGaIso.{u}⟩ inclKH.{u}
    mono_inclKH.{u} with ⟨R, ⟨e⟩⟩
  let T1 : Over baseS.{u} := Over.mk (𝟙 baseS.{u})
  let T12 : Over baseS.{u} := Over.mk (Limits.coprod.desc (𝟙 baseS.{u}) (𝟙 baseS.{u}))
  let i1 : T1 ⟶ T12 := Over.homMk Limits.coprod.inl (coprod.inl_desc _ _)
  let i2 : T1 ⟶ T12 := Over.homMk Limits.coprod.inr (coprod.inr_desc _ _)
  let k0 : (KFun ⋙ forget GrpCat.{u}).obj (op T1) :=
    Multiplicative.ofAdd ⟨0, ⟨0, by simp⟩⟩
  let k1 : (KFun ⋙ forget GrpCat.{u}).obj (op T1) :=
    Multiplicative.ofAdd ⟨1, ⟨1, by simp⟩⟩
  let f0 : T1 ⟶ R := e.inv.app (op T1) k0
  let f1 : T1 ⟶ R := e.inv.app (op T1) k1
  let f : T12 ⟶ R := Over.homMk (Limits.coprod.desc f0.left f1.left) (overBaseS_hom_ext _ _)
  have h1 : i1 ≫ f = f0 := by
    apply Over.OverMorphism.ext
    exact coprod.inl_desc f0.left f1.left
  have h2 : i2 ≫ f = f1 := by
    apply Over.OverMorphism.ext
    exact coprod.inr_desc f0.left f1.left
  set y : (KFun ⋙ forget GrpCat.{u}).obj (op T12) := e.hom.app (op T12) f
  rcases (Multiplicative.toAdd y).2 with ⟨n, hn⟩
  have hnat1 := ConcreteCategory.congr_hom (e.hom.naturality i1.op) f
  have hnat2 := ConcreteCategory.congr_hom (e.hom.naturality i2.op) f
  have heq0 : (KFun ⋙ forget GrpCat.{u}).map i1.op y = k0 := by
    have hinv : e.hom.app (op T1) (e.inv.app (op T1) k0) = k0 :=
      ConcreteCategory.congr_hom (e.inv_hom_id_app (op T1)) k0
    change e.hom.app (op T1) (i1 ≫ f) = (KFun ⋙ forget GrpCat.{u}).map i1.op y at hnat1
    rw [h1] at hnat1
    exact hnat1.symm.trans hinv
  have heq1 : (KFun ⋙ forget GrpCat.{u}).map i2.op y = k1 := by
    have hinv : e.hom.app (op T1) (e.inv.app (op T1) k1) = k1 :=
      ConcreteCategory.congr_hom (e.inv_hom_id_app (op T1)) k1
    change e.hom.app (op T1) (i2 ≫ f) = (KFun ⋙ forget GrpCat.{u}).map i2.op y at hnat2
    rw [h2] at hnat2
    exact hnat2.symm.trans hinv
  have hn0 : (n : Γ(baseS.{u}, ⊤)) = 0 := by
    have hval := congrArg (fun z => (Multiplicative.toAdd z).1) heq0
    change i1.left.appTop.hom (Multiplicative.toAdd y).1 = 0 at hval
    rw [← hn, map_zsmul, map_one, zsmul_one] at hval
    exact hval
  have hn1 : (n : Γ(baseS.{u}, ⊤)) = 1 := by
    have hval := congrArg (fun z => (Multiplicative.toAdd z).1) heq1
    change i2.left.appTop.hom (Multiplicative.toAdd y).1 = 1 at hval
    rw [← hn, map_zsmul, map_one, zsmul_one] at hval
    exact hval
  have h01 : (0 : Γ(baseS.{u}, ⊤)) = 1 := hn0.symm.trans hn1
  have h01Z : (0 : ULift.{u} ℤ) = 1 := by
    have h := congrArg (Scheme.ΓSpecIso ZRing).hom.hom h01
    exact (map_zero (Scheme.ΓSpecIso ZRing).hom.hom).symm.trans
      (h.trans (map_one (Scheme.ΓSpecIso ZRing).hom.hom))
  have h01' : (0 : ℤ) = 1 := congrArg ULift.down h01Z
  omega

end

end OMA_mo_332236

theorem OMA.solution : type_of% @OMA.S_mo_332236.main := OMA_mo_332236.main_proof
