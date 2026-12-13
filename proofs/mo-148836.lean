import OMAStatements.S_mo_148836
import Mathlib

open OMA.S_mo_148836 CategoryTheory Opposite

universe u

section KaroubiPresheaves

variable (C : Type u) [SmallCategory C]

private def embedK : C ⥤ KaroubiEnvelope C where
  obj c := ⟨yoneda.obj c, ⟨c, ⟨Retract.refl _⟩⟩⟩
  map f := ObjectProperty.homMk (yoneda.map f)
  map_id c := congrArg ObjectProperty.homMk (yoneda.map_id c)
  map_comp f g := congrArg ObjectProperty.homMk (yoneda.map_comp f g)

private def restrictK : ((KaroubiEnvelope C)ᵒᵖ ⥤ Type u) ⥤ (Cᵒᵖ ⥤ Type u) where
  obj F := (embedK C).op ⋙ F
  map η := Functor.whiskerLeft (embedK C).op η
  map_id F := by ext c x; rfl
  map_comp η θ := by ext c x; rfl

private def extendK : (Cᵒᵖ ⥤ Type u) ⥤ ((KaroubiEnvelope C)ᵒᵖ ⥤ Type u) where
  obj G :=
    { obj := fun P => P.unop.obj ⟶ G
      map := fun f => TypeCat.ofHom (fun α => f.unop.hom ≫ α)
      map_id := fun P => by ext α; simp
      map_comp := fun f g => by ext α; simp }
  map η :=
    { app := fun P => TypeCat.ofHom (fun α => α ≫ η)
      naturality := fun P Q f => by ext α; simp }
  map_id G := by ext P α; simp
  map_comp η θ := by ext P α; simp

private def phiMap (F : (KaroubiEnvelope C)ᵒᵖ ⥤ Type u) (P : (KaroubiEnvelope C)ᵒᵖ)
    (x : F.obj P) : P.unop.obj ⟶ (restrictK C).obj F where
  app c := TypeCat.ofHom (fun a =>
    F.map (ObjectProperty.homMk (yonedaEquiv.symm a) : (embedK C).obj c.unop ⟶ P.unop).op x)
  naturality c₁ c₂ g := by
    ext a
    change F.map (ObjectProperty.homMk (yonedaEquiv.symm (P.unop.obj.map g a)) :
        (embedK C).obj c₂.unop ⟶ P.unop).op x =
      F.map ((embedK C).map g.unop).op
        (F.map (ObjectProperty.homMk (yonedaEquiv.symm a) :
          (embedK C).obj c₁.unop ⟶ P.unop).op x)
    have hcomp :
        (ObjectProperty.homMk (yonedaEquiv.symm (P.unop.obj.map g a)) :
          (embedK C).obj c₂.unop ⟶ P.unop) =
        (embedK C).map g.unop ≫
          (ObjectProperty.homMk (yonedaEquiv.symm a) : (embedK C).obj c₁.unop ⟶ P.unop) :=
      congrArg ObjectProperty.homMk (yonedaEquiv_symm_map g a)
    rw [hcomp, op_comp, F.map_comp]
    rfl

private lemma phiMap_nat_P (F : (KaroubiEnvelope C)ᵒᵖ ⥤ Type u)
    {P Q : (KaroubiEnvelope C)ᵒᵖ} (f : P ⟶ Q) (x : F.obj P) :
    phiMap C F Q (F.map f x) = f.unop.hom ≫ phiMap C F P x := by
  ext c a
  change F.map (ObjectProperty.homMk (yonedaEquiv.symm a) :
      (embedK C).obj c.unop ⟶ Q.unop).op (F.map f x) =
    F.map (ObjectProperty.homMk (yonedaEquiv.symm (f.unop.hom.app c a)) :
      (embedK C).obj c.unop ⟶ P.unop).op x
  have hcomp :
      (ObjectProperty.homMk (yonedaEquiv.symm (f.unop.hom.app c a)) :
        (embedK C).obj c.unop ⟶ P.unop) =
      (ObjectProperty.homMk (yonedaEquiv.symm a) : (embedK C).obj c.unop ⟶ Q.unop) ≫ f.unop :=
    congrArg ObjectProperty.homMk (yonedaEquiv_symm_naturality_right c.unop f.unop.hom a).symm
  rw [hcomp, op_comp, F.map_comp]
  rfl

private lemma phiMap_embed_left (F : (KaroubiEnvelope C)ᵒᵖ ⥤ Type u) (c : C)
    (x : F.obj (op ((embedK C).obj c))) :
    yonedaEquiv (F := (restrictK C).obj F) (X := c)
      (phiMap C F (op ((embedK C).obj c)) x) = x := by
  change F.map (ObjectProperty.homMk (yonedaEquiv.symm (𝟙 c)) :
      (embedK C).obj c ⟶ (embedK C).obj c).op x = x
  have hid : (ObjectProperty.homMk (yonedaEquiv.symm (𝟙 c)) :
      (embedK C).obj c ⟶ (embedK C).obj c) = 𝟙 ((embedK C).obj c) := by
    apply congrArg ObjectProperty.homMk
    change (yonedaEquiv (F := yoneda.obj c) (X := c)).symm (𝟙 c) = 𝟙 (yoneda.obj c)
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hid, op_id, F.map_id]
  rfl

private lemma phiMap_embed_right (F : (KaroubiEnvelope C)ᵒᵖ ⥤ Type u) (c : C)
    (α : yoneda.obj c ⟶ (restrictK C).obj F) :
    phiMap C F (op ((embedK C).obj c))
      (yonedaEquiv (F := (restrictK C).obj F) (X := c) α) = α := by
  ext d f
  change F.map (ObjectProperty.homMk (yonedaEquiv.symm f) :
      (embedK C).obj d.unop ⟶ (embedK C).obj c).op
      (yonedaEquiv (F := (restrictK C).obj F) (X := c) α) = α.app d f
  have hmap :
      (ObjectProperty.homMk (yonedaEquiv.symm f) : (embedK C).obj d.unop ⟶ (embedK C).obj c) =
      (embedK C).map f := by
    apply congrArg ObjectProperty.homMk
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (yonedaEquiv_yoneda_map f).symm
  rw [hmap]
  exact map_yonedaEquiv (F := (restrictK C).obj F) α f

private noncomputable def phiEquiv (F : (KaroubiEnvelope C)ᵒᵖ ⥤ Type u)
    (P : (KaroubiEnvelope C)ᵒᵖ) :
    F.obj P ≃ (P.unop.obj ⟶ (restrictK C).obj F) := by
  let c : C := P.unop.property.choose
  let ret : Retract P.unop.obj (yoneda.obj c) := P.unop.property.choose_spec.some
  let i' : P.unop ⟶ (embedK C).obj c := ObjectProperty.homMk ret.i
  let r' : (embedK C).obj c ⟶ P.unop := ObjectProperty.homMk ret.r
  have hir : i' ≫ r' = 𝟙 P.unop := congrArg ObjectProperty.homMk ret.retract
  refine
    { toFun := phiMap C F P
      invFun := fun α =>
        F.map i'.op (show F.obj (op ((embedK C).obj c)) from
          yonedaEquiv (F := (restrictK C).obj F) (X := c) (ret.r ≫ α))
      left_inv := fun x => by
        dsimp only
        have h1 : ret.r ≫ phiMap C F P x = phiMap C F (op ((embedK C).obj c)) (F.map r'.op x) :=
          (phiMap_nat_P C F r'.op x).symm
        rw [h1, phiMap_embed_left]
        change (F.map r'.op ≫ F.map i'.op) x = x
        rw [← F.map_comp, ← op_comp, hir, op_id, F.map_id]
        rfl
      right_inv := fun α => by
        dsimp only
        have hnat := phiMap_nat_P C F i'.op
          (show F.obj (op ((embedK C).obj c)) from
            yonedaEquiv (F := (restrictK C).obj F) (X := c) (ret.r ≫ α))
        rw [hnat, phiMap_embed_right]
        change ret.i ≫ ret.r ≫ α = α
        rw [← Category.assoc, ret.retract, Category.id_comp] }

private noncomputable def unitIsoK :
    𝟭 ((KaroubiEnvelope C)ᵒᵖ ⥤ Type u) ≅ restrictK C ⋙ extendK C :=
  NatIso.ofComponents
    (fun F => NatIso.ofComponents
      (fun P => (phiEquiv C F P).toIso)
      (fun f => by
        ext x
        exact phiMap_nat_P C F f x))
    (fun {F₁ F₂} η => by
      ext P x
      apply NatTrans.ext
      funext c
      ext a
      change F₂.map (ObjectProperty.homMk (yonedaEquiv.symm a) :
          (embedK C).obj c.unop ⟶ P.unop).op (η.app P x) =
        η.app (op ((embedK C).obj c.unop))
          (F₁.map (ObjectProperty.homMk (yonedaEquiv.symm a) :
            (embedK C).obj c.unop ⟶ P.unop).op x)
      exact (η.naturality_apply _ x).symm)

private noncomputable def counitIsoK :
    extendK C ⋙ restrictK C ≅ 𝟭 (Cᵒᵖ ⥤ Type u) :=
  NatIso.ofComponents
    (fun G => NatIso.ofComponents
      (fun c => (yonedaEquiv (F := G) (X := c.unop)).toIso)
      (fun g => by
        ext α
        exact (yonedaEquiv_naturality' α g).symm))
    (fun {G₁ G₂} η => by
      ext c α
      exact yonedaEquiv_comp α η)

end KaroubiPresheaves

theorem OMA.solution : type_of% @OMA.S_mo_148836.main := by
  intro C _
  exact ⟨CategoryTheory.Equivalence.mk (restrictK C) (extendK C) (unitIsoK C) (counitIsoK C)⟩
