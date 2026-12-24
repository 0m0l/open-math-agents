import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Data.Real.Basic

/-!
# Is the stack of varieties with a big line bundle algebraic?

Source: https://mathoverflow.net/questions/212651

Formalizes the question asking whether the fibred category of pairs `(X -> S, L)`, where `X -> S`
is a flat, proper, finitely presented morphism of algebraic spaces and `L` is a relatively big line
bundle on `X`, is an algebraic stack.

Definitions follow the Stacks Project: algebraic spaces over `Scheme.{0}` in the fppf topology
(Tag 025Y), flat, proper, finitely presented, smooth, and surjective morphisms of algebraic spaces
(Tags 03MP, 03MB, 03M8, 03ZC, 03MF), invertible `O_X`-modules on the big etale site `(Sch/X)_etale`
(Tags 03ED, 03DU, 03DV, 076B), Krull dimension of algebraic spaces (Tags 04N4, 04N9), fiberwise big
line bundles via growth `h^0(X, L^{otimes m}) >= c * m^{dim X}` (Lazarsfeld, Positivity in
Algebraic Geometry I, Definition 2.2.1 and Corollary 2.2.8), and algebraic stacks over
`(Scheme.{0})_fppf` (Tags 026F, 04SJ, 026O).
-/

namespace OMA.S_mo_212651

open AlgebraicGeometry CategoryTheory Limits Opposite

/-- A morphism of presheaves on `Scheme.{0}` is representable by schemes with property `P`. -/
def HasSchematicProp (P : MorphismProperty Scheme.{0})
    {F G : Scheme.{0}ᵒᵖ ⥤ Type} (f : F ⟶ G) : Prop :=
  ∀ (T : Scheme.{0}) (g : yoneda.obj T ⟶ G),
    ∃ (V : Scheme.{0}) (p₁ : V ⟶ T) (p₂ : yoneda.obj V ⟶ F),
      IsPullback (yoneda.map p₁) p₂ g f ∧ P p₁

/-- A morphism of presheaves is representable by schemes. -/
def IsSchematic {F G : Scheme.{0}ᵒᵖ ⥤ Type} (f : F ⟶ G) : Prop :=
  HasSchematicProp ⊤ f

/-- A morphism from a scheme to a presheaf is schematic and etale. -/
def IsSpaceEtale {U : Scheme.{0}} {X : Scheme.{0}ᵒᵖ ⥤ Type} (e : yoneda.obj U ⟶ X) : Prop :=
  HasSchematicProp @Etale e

/-- A morphism from a scheme to a presheaf is a schematic etale surjective covering. -/
def IsSpaceEtaleCover {U : Scheme.{0}} {X : Scheme.{0}ᵒᵖ ⥤ Type} (e : yoneda.obj U ⟶ X) : Prop :=
  HasSchematicProp (@Etale ⊓ @Surjective) e

/-- An algebraic space (Stacks Project, Tag 025Y): an fppf sheaf with schematic diagonal and an
etale surjective morphism from a scheme. -/
def IsAlgebraicSpace (X : Scheme.{0}ᵒᵖ ⥤ Type) : Prop :=
  Presheaf.IsSheaf Scheme.fppfTopology X ∧
    IsSchematic (Limits.diag X) ∧
    ∃ (U : Scheme.{0}) (e : yoneda.obj U ⟶ X), IsSpaceEtaleCover e

/-- A morphism `X -> S` from an algebraic space to a scheme is flat (Tag 03MP). -/
def IsSpaceFlat {X : Scheme.{0}ᵒᵖ ⥤ Type} {S : Scheme.{0}} (f : X ⟶ yoneda.obj S) : Prop :=
  ∃ (U : Scheme.{0}) (e : yoneda.obj U ⟶ X) (g : U ⟶ S),
    IsSpaceEtaleCover e ∧ yoneda.map g = e ≫ f ∧ Flat g

/-- A morphism `X -> S` is locally of finite type (Tag 03G4). -/
def IsSpaceLocallyOfFiniteType {X : Scheme.{0}ᵒᵖ ⥤ Type} {S : Scheme.{0}}
    (f : X ⟶ yoneda.obj S) : Prop :=
  ∃ (U : Scheme.{0}) (e : yoneda.obj U ⟶ X) (g : U ⟶ S),
    IsSpaceEtaleCover e ∧ yoneda.map g = e ≫ f ∧ LocallyOfFiniteType g

/-- A morphism `X -> S` is locally of finite presentation (Tag 03M8). -/
def IsSpaceLocallyOfFinitePresentation {X : Scheme.{0}ᵒᵖ ⥤ Type} {S : Scheme.{0}}
    (f : X ⟶ yoneda.obj S) : Prop :=
  ∃ (U : Scheme.{0}) (e : yoneda.obj U ⟶ X) (g : U ⟶ S),
    IsSpaceEtaleCover e ∧ yoneda.map g = e ≫ f ∧ LocallyOfFinitePresentation g

/-- A morphism `X -> S` is smooth (Tag 03ZC). -/
def IsSpaceSmooth {X : Scheme.{0}ᵒᵖ ⥤ Type} {S : Scheme.{0}} (f : X ⟶ yoneda.obj S) : Prop :=
  ∃ (U : Scheme.{0}) (e : yoneda.obj U ⟶ X) (g : U ⟶ S),
    IsSpaceEtaleCover e ∧ yoneda.map g = e ≫ f ∧ Smooth g

/-- A morphism `X -> S` is surjective (Tag 03MF). -/
def IsSpaceSurjective {X : Scheme.{0}ᵒᵖ ⥤ Type} {S : Scheme.{0}} (f : X ⟶ yoneda.obj S) : Prop :=
  ∃ (U : Scheme.{0}) (e : yoneda.obj U ⟶ X) (g : U ⟶ S),
    IsSpaceEtaleCover e ∧ yoneda.map g = e ≫ f ∧ Surjective g

/-- A morphism `X -> S` is quasi-compact (Tag 03K4). -/
def IsSpaceQuasiCompact {X : Scheme.{0}ᵒᵖ ⥤ Type} {S : Scheme.{0}}
    (f : X ⟶ yoneda.obj S) : Prop :=
  ∀ (T : Scheme.{0}), IsAffine T → ∀ (t : T ⟶ S)
    (XT : Scheme.{0}ᵒᵖ ⥤ Type) (fT : XT ⟶ yoneda.obj T) (pX : XT ⟶ X),
    IsPullback fT pX (yoneda.map t) f →
      ∃ (V : Scheme.{0}) (e : yoneda.obj V ⟶ XT), CompactSpace V ∧ IsSpaceEtaleCover e

/-- A morphism `X -> S` is quasi-separated: its relative diagonal is quasi-compact (Tag 03KO). -/
def IsSpaceQuasiSeparated {X : Scheme.{0}ᵒᵖ ⥤ Type} {S : Scheme.{0}}
    (f : X ⟶ yoneda.obj S) : Prop :=
  ∀ (T : Scheme.{0}) (a b : yoneda.obj T ⟶ X), a ≫ f = b ≫ f →
    ∃ (V : Scheme.{0}) (p₁ : V ⟶ T) (p₂ : yoneda.obj V ⟶ X),
      IsPullback (yoneda.map p₁) p₂ (Limits.prod.lift a b) (Limits.diag X) ∧ QuasiCompact p₁

/-- A morphism `X -> S` is separated: its relative diagonal is a closed immersion (Tag 03KM). -/
def IsSpaceSeparated {X : Scheme.{0}ᵒᵖ ⥤ Type} {S : Scheme.{0}}
    (f : X ⟶ yoneda.obj S) : Prop :=
  ∀ (T : Scheme.{0}) (a b : yoneda.obj T ⟶ X), a ≫ f = b ≫ f →
    ∃ (V : Scheme.{0}) (p₁ : V ⟶ T) (p₂ : yoneda.obj V ⟶ X),
      IsPullback (yoneda.map p₁) p₂ (Limits.prod.lift a b) (Limits.diag X) ∧ IsClosedImmersion p₁

/-- Set-theoretic image in `|T|` of a morphism `Z -> T` (Tags 03JG, 03JH). -/
def spaceImage {Z : Scheme.{0}ᵒᵖ ⥤ Type} {T : Scheme.{0}} (h : Z ⟶ yoneda.obj T) : Set T :=
  {y : T | ∃ (Ω : Type) (_ : Field Ω) (yΩ : Spec (.of Ω) ⟶ T)
    (zΩ : yoneda.obj (Spec (.of Ω)) ⟶ Z),
    zΩ ≫ h = yoneda.map yΩ ∧ y ∈ Set.range yΩ.base}

/-- A morphism `X -> S` is universally closed (Tags 03KA, 0483). -/
def IsSpaceUniversallyClosed {X : Scheme.{0}ᵒᵖ ⥤ Type} {S : Scheme.{0}}
    (f : X ⟶ yoneda.obj S) : Prop :=
  ∀ (T : Scheme.{0}) (t : T ⟶ S)
    (XT : Scheme.{0}ᵒᵖ ⥤ Type) (fT : XT ⟶ yoneda.obj T) (pX : XT ⟶ X),
    IsPullback fT pX (yoneda.map t) f →
      ∀ (Z : Scheme.{0}ᵒᵖ ⥤ Type) (i : Z ⟶ XT),
        IsAlgebraicSpace Z → HasSchematicProp @IsClosedImmersion i →
          IsClosed (spaceImage (i ≫ fT))

/-- A morphism `X -> S` is proper (Tag 03MB). -/
def IsSpaceProper {X : Scheme.{0}ᵒᵖ ⥤ Type} {S : Scheme.{0}} (f : X ⟶ yoneda.obj S) : Prop :=
  IsSpaceSeparated f ∧ IsSpaceQuasiCompact f ∧
    IsSpaceLocallyOfFiniteType f ∧ IsSpaceUniversallyClosed f

/-- A morphism `X -> S` is finitely presented (Tag 03M8). -/
def IsSpaceFinitelyPresented {X : Scheme.{0}ᵒᵖ ⥤ Type} {S : Scheme.{0}}
    (f : X ⟶ yoneda.obj S) : Prop :=
  IsSpaceLocallyOfFinitePresentation f ∧ IsSpaceQuasiCompact f ∧ IsSpaceQuasiSeparated f

/-- Objects of the slice category `(Sch / X)` of schemes over `X`. -/
structure SpaceOver (X : Scheme.{0}ᵒᵖ ⥤ Type) where
  dom : Scheme.{0}
  map : yoneda.obj dom ⟶ X

instance instCategorySpaceOver (X : Scheme.{0}ᵒᵖ ⥤ Type) : Category (SpaceOver X) where
  Hom U V := {g : U.dom ⟶ V.dom // yoneda.map g ≫ V.map = U.map}
  id U := ⟨𝟙 U.dom, (congrArg (· ≫ U.map) (yoneda.map_id U.dom)).trans (Category.id_comp U.map)⟩
  comp f g := ⟨f.1 ≫ g.1,
    (congrArg (· ≫ _) (yoneda.map_comp f.1 g.1)).trans
      ((Category.assoc _ _ _).trans ((congrArg (yoneda.map f.1 ≫ ·) g.2).trans f.2))⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The big etale precoverage on `(Sch / X)`: jointly surjective families of etale morphisms. -/
def spaceBigEtalePrecoverage (X : Scheme.{0}ᵒᵖ ⥤ Type) : Precoverage (SpaceOver X) where
  coverings U :=
    {R : Presieve U | (∀ ⦃V : SpaceOver X⦄ (g : V ⟶ U), R g → Etale g.1) ∧
      ∀ x : U.dom, ∃ (V : SpaceOver X) (g : V ⟶ U), R g ∧ x ∈ Set.range g.1.base}

/-- The big etale Grothendieck topology on `(Sch / X)` (Tag 03ED). -/
def spaceBigEtaleTopology (X : Scheme.{0}ᵒᵖ ⥤ Type) : GrothendieckTopology (SpaceOver X) :=
  (spaceBigEtalePrecoverage X).toGrothendieck

/-- A sheaf of `O_X`-modules on the big etale site `(Sch / X)_etale` (Tag 03DU). -/
structure SpaceModule (X : Scheme.{0}ᵒᵖ ⥤ Type) where
  presheaf : (SpaceOver X)ᵒᵖ ⥤ AddCommGrpCat.{0}
  isSheaf : Presheaf.IsSheaf (spaceBigEtaleTopology X) presheaf
  smul : ∀ U : SpaceOver X, Γ(U.dom, ⊤) →+* AddMonoid.End (presheaf.obj (op U))
  map_smul : ∀ {U V : SpaceOver X} (g : U ⟶ V) (r : Γ(V.dom, ⊤)) (m : presheaf.obj (op V)),
    presheaf.map g.op (smul V r m) = smul U (g.1.appTop.hom r) (presheaf.map g.op m)

instance instCategorySpaceModule (X : Scheme.{0}ᵒᵖ ⥤ Type) : Category (SpaceModule X) where
  Hom M N := {α : M.presheaf ⟶ N.presheaf //
    ∀ (U : SpaceOver X) (r : Γ(U.dom, ⊤)) (m : M.presheaf.obj (op U)),
      α.app (op U) (M.smul U r m) = N.smul U r (α.app (op U) m)}
  id M := ⟨𝟙 M.presheaf, fun _ _ _ => rfl⟩
  comp f g := ⟨f.1 ≫ g.1, fun U r m =>
    (congrArg (g.1.app (op U)) (f.2 U r m)).trans (g.2 U r (f.1.app (op U) m))⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- `M` is free of rank 1 over `U` in `(Sch / X)`. -/
def IsFreeRankOneOn {X : Scheme.{0}ᵒᵖ ⥤ Type} (M : SpaceModule X) (U : SpaceOver X) : Prop :=
  ∃ e : M.presheaf.obj (op U), ∀ (V : SpaceOver X) (g : V ⟶ U),
    Function.Bijective (fun r : Γ(V.dom, ⊤) => M.smul V r (M.presheaf.map g.op e))

/-- A line bundle (invertible `O_X`-module) on `X`: etale-locally free of rank 1 (Tags 03DV,
076B). -/
def IsLineBundle {X : Scheme.{0}ᵒᵖ ⥤ Type} (L : SpaceModule X) : Prop :=
  ∀ (T : SpaceOver X) (x : T.dom),
    ∃ (W : SpaceOver X) (g : W ⟶ T),
      Etale g.1 ∧ x ∈ Set.range g.1.base ∧ IsFreeRankOneOn L W

/-- Identity-domain morphism in `(Sch / X)` induced by an equality of structure maps. -/
def reindexMor {X : Scheme.{0}ᵒᵖ ⥤ Type} {D : Scheme.{0}} {a b : yoneda.obj D ⟶ X}
    (h : a = b) : (⟨D, a⟩ : SpaceOver X) ⟶ ⟨D, b⟩ :=
  ⟨𝟙 D, (congrArg (· ≫ b) (yoneda.map_id D)).trans ((Category.id_comp b).trans h.symm)⟩

/-- Additive isomorphism `M(⟨D, b⟩) ≃+ M(⟨D, a⟩)` induced by `a = b`. -/
def reindexEquiv {X : Scheme.{0}ᵒᵖ ⥤ Type} (M : SpaceModule X) {D : Scheme.{0}}
    {a b : yoneda.obj D ⟶ X} (h : a = b) :
    M.presheaf.obj (op ⟨D, b⟩) ≃+ M.presheaf.obj (op ⟨D, a⟩) :=
  let f := M.presheaf.map (op (reindexMor h))
  let g := M.presheaf.map (op (reindexMor h.symm))
  { toFun := f
    invFun := g
    left_inv := fun x =>
      (Functor.map_comp_apply M.presheaf (op (reindexMor h)) (op (reindexMor h.symm)) x).symm.trans
        ((congrArg (fun k : (⟨D, b⟩ : SpaceOver X) ⟶ ⟨D, b⟩ => M.presheaf.map k.op x)
          (Subtype.ext (Category.id_comp (𝟙 D)))).trans
          (Functor.map_id_apply M.presheaf (op ⟨D, b⟩) x))
    right_inv := fun x =>
      (Functor.map_comp_apply M.presheaf (op (reindexMor h.symm)) (op (reindexMor h)) x).symm.trans
        ((congrArg (fun k : (⟨D, a⟩ : SpaceOver X) ⟶ ⟨D, a⟩ => M.presheaf.map k.op x)
          (Subtype.ext (Category.id_comp (𝟙 D)))).trans
          (Functor.map_id_apply M.presheaf (op ⟨D, a⟩) x))
    map_add' := map_add f.hom }

/-- An isomorphism `M ≅ h^* N` of `O_X`-modules along a morphism `h : X -> Y`. -/
def PullbackModIso {X Y : Scheme.{0}ᵒᵖ ⥤ Type} (h : X ⟶ Y)
    (M : SpaceModule X) (N : SpaceModule Y) : Type 1 :=
  {e : ∀ U : SpaceOver X, M.presheaf.obj (op U) ≃+ N.presheaf.obj (op ⟨U.dom, U.map ≫ h⟩) //
    (∀ {U V : SpaceOver X} (g : U ⟶ V) (m : M.presheaf.obj (op V)),
      e U (M.presheaf.map g.op m) =
        N.presheaf.map
          (op (⟨g.1, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) g.2)⟩ :
            (⟨U.dom, U.map ≫ h⟩ : SpaceOver Y) ⟶ ⟨V.dom, V.map ≫ h⟩))
          (e V m)) ∧
    (∀ (U : SpaceOver X) (r : Γ(U.dom, ⊤)) (m : M.presheaf.obj (op U)),
      e U (M.smul U r m) = N.smul ⟨U.dom, U.map ≫ h⟩ r (e U m))}

/-- Identity pullback isomorphism `M ≅ (id_X)^* M`. -/
def pullbackModIsoId {X : Scheme.{0}ᵒᵖ ⥤ Type} (M : SpaceModule X) :
    PullbackModIso (𝟙 X) M M :=
  ⟨fun U => reindexEquiv M (Category.comp_id U.map),
   ⟨fun {U V} g m =>
      let rU := reindexMor (Category.comp_id U.map)
      let rV := reindexMor (Category.comp_id V.map)
      let g' : (⟨U.dom, U.map ≫ 𝟙 X⟩ : SpaceOver X) ⟶ ⟨V.dom, V.map ≫ 𝟙 X⟩ :=
        ⟨g.1, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ 𝟙 X) g.2)⟩
      (Functor.map_comp_apply M.presheaf g.op rU.op m).symm.trans
        ((congrArg (fun k : (⟨U.dom, U.map ≫ 𝟙 X⟩ : SpaceOver X) ⟶ V => M.presheaf.map k.op m)
          (Subtype.ext ((Category.id_comp g.1).trans (Category.comp_id g.1).symm))).trans
          (Functor.map_comp_apply M.presheaf rV.op g'.op m)),
    fun U r m =>
      (M.map_smul (reindexMor (Category.comp_id U.map)) r m).trans
        (congrArg (fun s => M.smul ⟨U.dom, U.map ≫ 𝟙 X⟩ s _)
          (congrArg (fun k : Γ(U.dom, ⊤) ⟶ Γ(U.dom, ⊤) => k.hom r) Scheme.Hom.id_appTop))⟩⟩

/-- Composition of pullback isomorphisms along `h_1 : X -> Y` and `h_2 : Y -> Z`. -/
def pullbackModIsoComp {X Y Z : Scheme.{0}ᵒᵖ ⥤ Type} {h₁ : X ⟶ Y} {h₂ : Y ⟶ Z}
    {L : SpaceModule X} {M : SpaceModule Y} {N : SpaceModule Z}
    (e₁ : PullbackModIso h₁ L M) (e₂ : PullbackModIso h₂ M N) :
    PullbackModIso (h₁ ≫ h₂) L N :=
  ⟨fun U => ((e₁.1 U).trans (e₂.1 ⟨U.dom, U.map ≫ h₁⟩)).trans
      (reindexEquiv N (Category.assoc U.map h₁ h₂).symm),
   ⟨fun {U V} g m =>
      let gY : (⟨U.dom, U.map ≫ h₁⟩ : SpaceOver Y) ⟶ ⟨V.dom, V.map ≫ h₁⟩ :=
        ⟨g.1, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h₁) g.2)⟩
      let gZ : (⟨U.dom, (U.map ≫ h₁) ≫ h₂⟩ : SpaceOver Z) ⟶ ⟨V.dom, (V.map ≫ h₁) ≫ h₂⟩ :=
        ⟨g.1, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h₂) gY.2)⟩
      let g12 : (⟨U.dom, U.map ≫ (h₁ ≫ h₂)⟩ : SpaceOver Z) ⟶ ⟨V.dom, V.map ≫ (h₁ ≫ h₂)⟩ :=
        ⟨g.1, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (h₁ ≫ h₂)) g.2)⟩
      let rU := reindexMor (Category.assoc U.map h₁ h₂).symm
      let rV := reindexMor (Category.assoc V.map h₁ h₂).symm
      let x := e₂.1 ⟨V.dom, V.map ≫ h₁⟩ (e₁.1 V m)
      (congrArg (fun a => N.presheaf.map rU.op (e₂.1 ⟨U.dom, U.map ≫ h₁⟩ a))
        (e₁.2.1 g m)).trans
        ((congrArg (N.presheaf.map rU.op) (e₂.2.1 gY (e₁.1 V m))).trans
          ((Functor.map_comp_apply N.presheaf gZ.op rU.op x).symm.trans
            ((congrArg (fun k : (⟨U.dom, U.map ≫ (h₁ ≫ h₂)⟩ : SpaceOver Z) ⟶
                ⟨V.dom, (V.map ≫ h₁) ≫ h₂⟩ => N.presheaf.map k.op x)
              (Subtype.ext ((Category.id_comp g.1).trans (Category.comp_id g.1).symm))).trans
              (Functor.map_comp_apply N.presheaf rV.op g12.op x)))),
    fun U r m =>
      let rU := reindexMor (Category.assoc U.map h₁ h₂).symm
      (congrArg (fun a => N.presheaf.map rU.op (e₂.1 ⟨U.dom, U.map ≫ h₁⟩ a))
        (e₁.2.2 U r m)).trans
        ((congrArg (N.presheaf.map rU.op) (e₂.2.2 ⟨U.dom, U.map ≫ h₁⟩ r (e₁.1 U m))).trans
          ((N.map_smul rU r _).trans
            (congrArg (fun s => N.smul ⟨U.dom, U.map ≫ (h₁ ≫ h₂)⟩ s _)
              (congrArg (fun k : Γ(U.dom, ⊤) ⟶ Γ(U.dom, ⊤) => k.hom r)
                Scheme.Hom.id_appTop))))⟩⟩

/-- An `O_X`-multilinear `m`-ary morphism `L x ... x L -> N`. -/
def IsMultilinearModMap {X : Scheme.{0}ᵒᵖ ⥤ Type} (L : SpaceModule X) (m : ℕ) (N : SpaceModule X)
    (μ : ∀ U : SpaceOver X, (Fin m → L.presheaf.obj (op U)) → N.presheaf.obj (op U)) : Prop :=
  (∀ {U V : SpaceOver X} (g : U ⟶ V) (v : Fin m → L.presheaf.obj (op V)),
    N.presheaf.map g.op (μ V v) = μ U (fun i => L.presheaf.map g.op (v i))) ∧
  (∀ (U : SpaceOver X) (v : Fin m → L.presheaf.obj (op U)) (i : Fin m)
    (a b : L.presheaf.obj (op U)),
    μ U (Function.update v i (a + b)) =
      μ U (Function.update v i a) + μ U (Function.update v i b)) ∧
  (∀ (U : SpaceOver X) (v : Fin m → L.presheaf.obj (op U)) (i : Fin m)
    (r : Γ(U.dom, ⊤)) (a : L.presheaf.obj (op U)),
    μ U (Function.update v i (L.smul U r a)) = N.smul U r (μ U (Function.update v i a)))

/-- `M` is the `m`-th tensor power `L^{otimes m}` of `L` as an `O_X`-module. -/
def IsTensorPower {X : Scheme.{0}ᵒᵖ ⥤ Type} (L : SpaceModule X) (m : ℕ)
    (M : SpaceModule X) : Prop :=
  ∃ μ : ∀ U : SpaceOver X, (Fin m → L.presheaf.obj (op U)) → M.presheaf.obj (op U),
    IsMultilinearModMap L m M μ ∧
    ∀ (N : SpaceModule X)
      (ν : ∀ U : SpaceOver X, (Fin m → L.presheaf.obj (op U)) → N.presheaf.obj (op U)),
      IsMultilinearModMap L m N ν →
        ∃! φ : M ⟶ N, ∀ (U : SpaceOver X) (v : Fin m → L.presheaf.obj (op U)),
          φ.1.app (op U) (μ U v) = ν U v

/-- Global sections `H^0(X, M)` of an `O_X`-module `M` over `f : X -> Spec K`. -/
def GlobalSections (K : Type) [Field K] {X : Scheme.{0}ᵒᵖ ⥤ Type}
    (_ : X ⟶ yoneda.obj (Spec (.of K))) (M : SpaceModule X) : Type 1 :=
  {s : ∀ U : SpaceOver X, M.presheaf.obj (op U) //
    ∀ {U V : SpaceOver X} (g : U ⟶ V), M.presheaf.map g.op (s V) = s U}

instance instAddCommGroupGlobalSections (K : Type) [Field K] {X : Scheme.{0}ᵒᵖ ⥤ Type}
    (f : X ⟶ yoneda.obj (Spec (.of K))) (M : SpaceModule X) :
    AddCommGroup (GlobalSections K f M) where
  zero := ⟨fun _ => 0, fun g => map_zero (M.presheaf.map g.op).hom⟩
  add s t := ⟨fun U => s.1 U + t.1 U, fun g =>
    (map_add (M.presheaf.map g.op).hom _ _).trans (congrArg₂ (· + ·) (s.2 g) (t.2 g))⟩
  neg s := ⟨fun U => -s.1 U, fun g =>
    (map_neg (M.presheaf.map g.op).hom _).trans (congrArg Neg.neg (s.2 g))⟩
  sub s t := ⟨fun U => s.1 U - t.1 U, fun g =>
    (map_sub (M.presheaf.map g.op).hom _ _).trans (congrArg₂ (· - ·) (s.2 g) (t.2 g))⟩
  nsmul n s := ⟨fun U => n • s.1 U, fun g =>
    (map_nsmul (M.presheaf.map g.op).hom n _).trans (congrArg (n • ·) (s.2 g))⟩
  zsmul n s := ⟨fun U => n • s.1 U, fun g =>
    (map_zsmul (M.presheaf.map g.op).hom n _).trans (congrArg (n • ·) (s.2 g))⟩
  add_assoc a b c := Subtype.ext (funext fun U => add_assoc (a.1 U) (b.1 U) (c.1 U))
  zero_add a := Subtype.ext (funext fun U => zero_add (a.1 U))
  add_zero a := Subtype.ext (funext fun U => add_zero (a.1 U))
  add_comm a b := Subtype.ext (funext fun U => add_comm (a.1 U) (b.1 U))
  neg_add_cancel a := Subtype.ext (funext fun U => neg_add_cancel (a.1 U))
  sub_eq_add_neg a b := Subtype.ext (funext fun U => sub_eq_add_neg (a.1 U) (b.1 U))
  nsmul_zero a := Subtype.ext (funext fun U => zero_nsmul (a.1 U))
  nsmul_succ n a := Subtype.ext (funext fun U => succ_nsmul (a.1 U) n)
  zsmul_zero' a := Subtype.ext (funext fun U => zero_zsmul (a.1 U))
  zsmul_succ' n a := Subtype.ext (funext fun U => SubNegMonoid.zsmul_succ' n (a.1 U))
  zsmul_neg' n a := Subtype.ext (funext fun U => SubNegMonoid.zsmul_neg' n (a.1 U))

/-- Scalar homomorphism `K -> Gamma(U, O_U)` for `U` over `X -> Spec K`. -/
noncomputable def fieldToSections (K : Type) [Field K] {X : Scheme.{0}ᵒᵖ ⥤ Type}
    (f : X ⟶ yoneda.obj (Spec (.of K))) (U : SpaceOver X) : K →+* Γ(U.dom, ⊤) :=
  (((U.map ≫ f).app (op U.dom) (𝟙 U.dom)).appTop.hom).comp (Scheme.ΓSpecIso (.of K)).inv.hom

noncomputable instance instModuleGlobalSections (K : Type) [Field K] {X : Scheme.{0}ᵒᵖ ⥤ Type}
    (f : X ⟶ yoneda.obj (Spec (.of K))) (M : SpaceModule X) :
    Module K (GlobalSections K f M) where
  smul c s := ⟨fun U => M.smul U (fieldToSections K f U c) (s.1 U), fun {U V} g =>
    let hnat : g.1 ≫ (V.map ≫ f).app (op V.dom) (𝟙 V.dom) =
        (V.map ≫ f).app (op U.dom) (g.1 ≫ 𝟙 V.dom) :=
      (NatTrans.naturality_apply (V.map ≫ f) g.1.op (𝟙 V.dom)).symm
    let hmor : g.1 ≫ (V.map ≫ f).app (op V.dom) (𝟙 V.dom) =
        (U.map ≫ f).app (op U.dom) (𝟙 U.dom) :=
      hnat.trans
        ((congrArg ((V.map ≫ f).app (op U.dom)) (Category.comp_id g.1)).trans
          (congrArg (fun k : yoneda.obj U.dom ⟶ yoneda.obj (Spec (.of K)) =>
            k.app (op U.dom) (𝟙 U.dom))
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) g.2))))
    let c0 := (Scheme.ΓSpecIso (.of K)).inv.hom c
    let v0 := (V.map ≫ f).app (op V.dom) (𝟙 V.dom)
    let hcomp : g.1.appTop.hom (v0.appTop.hom c0) = (g.1 ≫ v0).appTop.hom c0 :=
      congrArg (fun k : Γ(Spec (.of K), ⊤) ⟶ Γ(U.dom, ⊤) => k.hom c0)
        (Scheme.Hom.comp_appTop g.1 v0).symm
    (M.map_smul g (fieldToSections K f V c) (s.1 V)).trans
      (congrArg₂ (fun r a => M.smul U r a)
        (hcomp.trans (congrArg (fun k : U.dom ⟶ Spec (.of K) => k.appTop.hom c0) hmor))
        (s.2 g))⟩
  one_smul s := Subtype.ext (funext fun U =>
    (congrArg (fun r => M.smul U r (s.1 U)) (map_one (fieldToSections K f U))).trans
      (congrFun (congrArg DFunLike.coe (map_one (M.smul U))) (s.1 U)))
  mul_smul a b s := Subtype.ext (funext fun U =>
    (congrArg (fun r => M.smul U r (s.1 U)) (map_mul (fieldToSections K f U) a b)).trans
      (congrFun (congrArg DFunLike.coe (map_mul (M.smul U) _ _)) (s.1 U)))
  smul_zero _ := Subtype.ext (funext fun U => map_zero (M.smul U _))
  smul_add _ s t := Subtype.ext (funext fun U => map_add (M.smul U _) (s.1 U) (t.1 U))
  add_smul a b s := Subtype.ext (funext fun U =>
    (congrArg (fun r => M.smul U r (s.1 U)) (map_add (fieldToSections K f U) a b)).trans
      (congrFun (congrArg DFunLike.coe (map_add (M.smul U) _ _)) (s.1 U)))
  zero_smul s := Subtype.ext (funext fun U =>
    (congrArg (fun r => M.smul U r (s.1 U)) (map_zero (fieldToSections K f U))).trans
      (congrFun (congrArg DFunLike.coe (map_zero (M.smul U))) (s.1 U)))

/-- Krull dimension of an algebraic space `X`, as the supremum of Krull dimensions of schemes
etale over `X` (Tags 04N4, 04N9). -/
noncomputable def spaceKrullDim (X : Scheme.{0}ᵒᵖ ⥤ Type) : WithBot ℕ∞ :=
  ⨆ (U : {V : SpaceOver X // IsSpaceEtale V.map}), topologicalKrullDim U.1.dom

/-- A line bundle `L` on a proper algebraic space `X -> Spec K` over a field `K` is big if there
exists `c > 0` such that `h^0(X, L^{otimes m}) >= c * m^{dim X}` for all sufficiently large `m`
(Lazarsfeld, Positivity in Algebraic Geometry I, Definition 2.2.1 and Corollary 2.2.8). -/
def IsBigOverField (K : Type) [Field K] {X : Scheme.{0}ᵒᵖ ⥤ Type}
    (f : X ⟶ yoneda.obj (Spec (.of K))) (L : SpaceModule X) : Prop :=
  ∀ d : ℕ, spaceKrullDim X = ((d : ℕ∞) : WithBot ℕ∞) →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 1 ≤ m →
      ∃ M : SpaceModule X, IsTensorPower L m M ∧
        c * (m : ℝ) ^ d ≤ (Module.finrank K (GlobalSections K f M) : ℝ)

/-- A line bundle `L` on `f : X -> S` is relatively big (fiberwise big) if its pullback along
every field-valued point `Spec Omega -> S` is big on the fiber `X_Omega`. -/
def IsRelativelyBig {X : Scheme.{0}ᵒᵖ ⥤ Type} {S : Scheme.{0}}
    (f : X ⟶ yoneda.obj S) (L : SpaceModule X) : Prop :=
  ∀ (Ω : Type) [Field Ω] (x : Spec (.of Ω) ⟶ S)
    (XΩ : Scheme.{0}ᵒᵖ ⥤ Type) (fΩ : XΩ ⟶ yoneda.obj (Spec (.of Ω))) (pX : XΩ ⟶ X),
    IsPullback fΩ pX (yoneda.map x) f →
      ∃ LΩ : SpaceModule XΩ, Nonempty (PullbackModIso pX LΩ L) ∧ IsBigOverField Ω fΩ LΩ

/-- Objects of the fibred category of pairs `(X -> S, L)` where `X -> S` is a flat, proper,
finitely presented morphism of algebraic spaces and `L` is a relatively big line bundle on `X`. -/
structure RelBigPair where
  base : Scheme.{0}
  space : Scheme.{0}ᵒᵖ ⥤ Type
  isSpace : IsAlgebraicSpace space
  hom : space ⟶ yoneda.obj base
  isFlat : IsSpaceFlat hom
  isProper : IsSpaceProper hom
  isFinPres : IsSpaceFinitelyPresented hom
  lineBundle : SpaceModule space
  isLineBundle : IsLineBundle lineBundle
  isRelBig : IsRelativelyBig hom lineBundle

/-- Morphisms in `RelBigPair`: Cartesian squares `(X_1 -> S_1) -> (X_2 -> S_2)` with an
isomorphism `L_1 ≅ g^* L_2`. -/
structure RelBigPairHom (P Q : RelBigPair) where
  baseHom : P.base ⟶ Q.base
  spaceHom : P.space ⟶ Q.space
  isCart : IsPullback P.hom spaceHom (yoneda.map baseHom) Q.hom
  lineIso : PullbackModIso spaceHom P.lineBundle Q.lineBundle

instance instCategoryStructRelBigPair : CategoryStruct RelBigPair where
  Hom := RelBigPairHom
  id P := ⟨𝟙 P.base, 𝟙 P.space,
    (yoneda.map_id P.base).symm ▸ IsPullback.of_id_snd,
    pullbackModIsoId P.lineBundle⟩
  comp f g := ⟨f.baseHom ≫ g.baseHom, f.spaceHom ≫ g.spaceHom,
    (yoneda.map_comp f.baseHom g.baseHom).symm ▸ f.isCart.paste_vert g.isCart,
    pullbackModIsoComp f.lineIso g.lineIso⟩

instance instCategoryRelBigPair : Category RelBigPair where
  toCategoryStruct := instCategoryStructRelBigPair
  id_comp {P Q} f :=
    (fun (x y : RelBigPairHom P Q) (hb : x.baseHom = y.baseHom) (hs : x.spaceHom = y.spaceHom)
      (hl : ∀ (U : SpaceOver P.space) (m : P.lineBundle.presheaf.obj (op U)),
        Q.lineBundle.presheaf.map (op (reindexMor (congrArg (U.map ≫ ·) hs.symm)))
          (x.lineIso.1 U m) = y.lineIso.1 U m) =>
      (match x, y, hb, hs, hl with
      | ⟨b, s, c, fl⟩, ⟨_, _, _, _gl⟩, rfl, rfl, hl' =>
        congrArg (RelBigPairHom.mk b s c)
          (Subtype.ext (funext fun (U : SpaceOver P.space) => AddEquiv.ext fun m =>
          (Functor.map_id_apply Q.lineBundle.presheaf (op ⟨U.dom, U.map ≫ s⟩)
            (fl.1 U m)).symm.trans (hl' U m))) : x = y)) (𝟙 P ≫ f) f
      (Category.id_comp f.baseHom) (Category.id_comp f.spaceHom)
        (fun (U : SpaceOver P.space) (m : P.lineBundle.presheaf.obj (op U)) =>
          let r0 := reindexMor (Category.comp_id U.map)
          let r0' : (⟨U.dom, (U.map ≫ 𝟙 P.space) ≫ f.spaceHom⟩ : SpaceOver Q.space) ⟶
              ⟨U.dom, U.map ≫ f.spaceHom⟩ :=
            ⟨𝟙 U.dom, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.spaceHom) r0.2)⟩
          let r1 := reindexMor (Category.assoc U.map (𝟙 P.space) f.spaceHom).symm
          let r2 := reindexMor (congrArg (U.map ≫ ·) (Category.id_comp f.spaceHom).symm)
          let x := f.lineIso.1 U m
          (congrArg (fun a => Q.lineBundle.presheaf.map r2.op
              (Q.lineBundle.presheaf.map r1.op a)) (f.lineIso.2.1 r0 m)).trans
            ((congrArg (Q.lineBundle.presheaf.map r2.op)
              (Functor.map_comp_apply Q.lineBundle.presheaf r0'.op r1.op x).symm).trans
              ((Functor.map_comp_apply Q.lineBundle.presheaf (r1 ≫ r0').op r2.op x).symm.trans
                ((congrArg (fun k : (⟨U.dom, U.map ≫ f.spaceHom⟩ : SpaceOver Q.space) ⟶
                    ⟨U.dom, U.map ≫ f.spaceHom⟩ => Q.lineBundle.presheaf.map k.op x)
                  (Subtype.ext ((Category.id_comp (𝟙 U.dom)).trans
                    (Category.id_comp (𝟙 U.dom))))).trans
                  (Functor.map_id_apply Q.lineBundle.presheaf
                    (op ⟨U.dom, U.map ≫ f.spaceHom⟩) x)))))
  comp_id {P Q} f :=
    (fun (x y : RelBigPairHom P Q) (hb : x.baseHom = y.baseHom) (hs : x.spaceHom = y.spaceHom)
      (hl : ∀ (U : SpaceOver P.space) (m : P.lineBundle.presheaf.obj (op U)),
        Q.lineBundle.presheaf.map (op (reindexMor (congrArg (U.map ≫ ·) hs.symm)))
          (x.lineIso.1 U m) = y.lineIso.1 U m) =>
      (match x, y, hb, hs, hl with
      | ⟨b, s, c, fl⟩, ⟨_, _, _, _gl⟩, rfl, rfl, hl' =>
        congrArg (RelBigPairHom.mk b s c)
          (Subtype.ext (funext fun (U : SpaceOver P.space) => AddEquiv.ext fun m =>
          (Functor.map_id_apply Q.lineBundle.presheaf (op ⟨U.dom, U.map ≫ s⟩)
            (fl.1 U m)).symm.trans (hl' U m))) : x = y)) (f ≫ 𝟙 Q) f
      (Category.comp_id f.baseHom) (Category.comp_id f.spaceHom)
        (fun (U : SpaceOver P.space) (m : P.lineBundle.presheaf.obj (op U)) =>
          let r0 := reindexMor (Category.comp_id (U.map ≫ f.spaceHom))
          let r1 := reindexMor (Category.assoc U.map f.spaceHom (𝟙 Q.space)).symm
          let r2 := reindexMor (congrArg (U.map ≫ ·) (Category.comp_id f.spaceHom).symm)
          let x := f.lineIso.1 U m
          (congrArg (Q.lineBundle.presheaf.map r2.op)
            (Functor.map_comp_apply Q.lineBundle.presheaf r0.op r1.op x).symm).trans
            ((Functor.map_comp_apply Q.lineBundle.presheaf (r1 ≫ r0).op r2.op x).symm.trans
              ((congrArg (fun k : (⟨U.dom, U.map ≫ f.spaceHom⟩ : SpaceOver Q.space) ⟶
                  ⟨U.dom, U.map ≫ f.spaceHom⟩ => Q.lineBundle.presheaf.map k.op x)
                (Subtype.ext ((Category.id_comp (𝟙 U.dom)).trans
                  (Category.id_comp (𝟙 U.dom))))).trans
                (Functor.map_id_apply Q.lineBundle.presheaf
                  (op ⟨U.dom, U.map ≫ f.spaceHom⟩) x))))
  assoc {P _ _ T} f g h :=
    (fun (x y : RelBigPairHom P T) (hb : x.baseHom = y.baseHom) (hs : x.spaceHom = y.spaceHom)
      (hl : ∀ (U : SpaceOver P.space) (m : P.lineBundle.presheaf.obj (op U)),
        T.lineBundle.presheaf.map (op (reindexMor (congrArg (U.map ≫ ·) hs.symm)))
          (x.lineIso.1 U m) = y.lineIso.1 U m) =>
      (match x, y, hb, hs, hl with
      | ⟨b, s, c, fl⟩, ⟨_, _, _, _gl⟩, rfl, rfl, hl' =>
        congrArg (RelBigPairHom.mk b s c)
          (Subtype.ext (funext fun (U : SpaceOver P.space) => AddEquiv.ext fun m =>
          (Functor.map_id_apply T.lineBundle.presheaf (op ⟨U.dom, U.map ≫ s⟩)
            (fl.1 U m)).symm.trans (hl' U m))) : x = y)) ((f ≫ g) ≫ h) (f ≫ (g ≫ h))
      (Category.assoc f.baseHom g.baseHom h.baseHom)
      (Category.assoc f.spaceHom g.spaceHom h.spaceHom)
        (fun (U : SpaceOver P.space) (m : P.lineBundle.presheaf.obj (op U)) =>
          let rfg := reindexMor (Category.assoc U.map f.spaceHom g.spaceHom).symm
          let rfg' : (⟨U.dom, (U.map ≫ (f.spaceHom ≫ g.spaceHom)) ≫ h.spaceHom⟩ :
              SpaceOver T.space) ⟶ ⟨U.dom, ((U.map ≫ f.spaceHom) ≫ g.spaceHom) ≫ h.spaceHom⟩ :=
            ⟨𝟙 U.dom, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h.spaceHom) rfg.2)⟩
          let r1 := reindexMor (Category.assoc U.map (f.spaceHom ≫ g.spaceHom) h.spaceHom).symm
          let r2 := reindexMor
            (congrArg (U.map ≫ ·) (Category.assoc f.spaceHom g.spaceHom h.spaceHom).symm)
          let r3 := reindexMor (Category.assoc (U.map ≫ f.spaceHom) g.spaceHom h.spaceHom).symm
          let r4 := reindexMor (Category.assoc U.map f.spaceHom (g.spaceHom ≫ h.spaceHom)).symm
          let y := g.lineIso.1 ⟨U.dom, U.map ≫ f.spaceHom⟩ (f.lineIso.1 U m)
          let x := h.lineIso.1 ⟨U.dom, (U.map ≫ f.spaceHom) ≫ g.spaceHom⟩ y
          (congrArg (fun a => T.lineBundle.presheaf.map r2.op
              (T.lineBundle.presheaf.map r1.op a)) (h.lineIso.2.1 rfg y)).trans
            ((congrArg (T.lineBundle.presheaf.map r2.op)
              (Functor.map_comp_apply T.lineBundle.presheaf rfg'.op r1.op x).symm).trans
              ((Functor.map_comp_apply T.lineBundle.presheaf (r1 ≫ rfg').op r2.op x).symm.trans
                ((congrArg (fun k :
                    (⟨U.dom, U.map ≫ (f.spaceHom ≫ (g.spaceHom ≫ h.spaceHom))⟩ :
                      SpaceOver T.space) ⟶
                    ⟨U.dom, ((U.map ≫ f.spaceHom) ≫ g.spaceHom) ≫ h.spaceHom⟩ =>
                    T.lineBundle.presheaf.map k.op x)
                  (Subtype.ext ((Category.id_comp (𝟙 U.dom)).trans
                    ((Category.id_comp (𝟙 U.dom)).trans
                      (Category.id_comp (𝟙 U.dom)).symm)))).trans
                  (Functor.map_comp_apply T.lineBundle.presheaf r3.op r4.op x)))))

/-- The forgetful projection `(X -> S, L) |-> S`. -/
def relBigPairProj : RelBigPair ⥤ Scheme.{0} where
  obj P := P.base
  map f := f.baseHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A morphism `phi : x -> y` is strongly Cartesian for `p : C -> Scheme.{0}` (Tag 02XJ). -/
def IsCartesianMor {C : Type*} [Category C] (p : C ⥤ Scheme.{0})
    {x y : C} (φ : x ⟶ y) : Prop :=
  ∀ {z : C} (ψ : z ⟶ y) (h : p.obj z ⟶ p.obj x),
    h ≫ p.map φ = p.map ψ → ∃! χ : z ⟶ x, χ ≫ φ = ψ ∧ p.map χ = h

/-- `p : C -> Scheme.{0}` is a category fibred in groupoids (Tag 003S). -/
def IsFiberedInGroupoids {C : Type*} [Category C] (p : C ⥤ Scheme.{0}) : Prop :=
  (∀ {x y : C} (φ : x ⟶ y), IsCartesianMor p φ) ∧
  (∀ (y : C) (S : Scheme.{0}) (g : S ⟶ p.obj y),
    ∃ (x : C) (e : p.obj x = S) (φ : x ⟶ y), eqToHom e.symm ≫ p.map φ = g)

/-- Morphism descent for `p` in the fppf topology on `Scheme.{0}` (Tag 026F (2)). -/
def HasFppfMorphismDescent {C : Type*} [Category C] (p : C ⥤ Scheme.{0}) : Prop :=
  ∀ (x y : C) (e : p.obj x = p.obj y) (cov : Sieve (p.obj x)),
    cov ∈ Scheme.fppfTopology (p.obj x) →
    ∀ (loc : ∀ {z : C} (φ : z ⟶ x), cov (p.map φ) →
        {ψ : z ⟶ y // p.map ψ = p.map φ ≫ eqToHom e}),
      (∀ {z' z : C} (χ : z' ⟶ z) (φ : z ⟶ x) (hφ : cov (p.map φ)),
        (loc (χ ≫ φ) ((p.map_comp χ φ).symm ▸ cov.downward_closed hφ (p.map χ))).1 =
          χ ≫ (loc φ hφ).1) →
      ∃! θ : x ⟶ y, p.map θ = eqToHom e ∧
        ∀ {z : C} (φ : z ⟶ x) (hφ : cov (p.map φ)), φ ≫ θ = (loc φ hφ).1

/-- Effective object descent for `p` in the fppf topology on `Scheme.{0}` (Tags 026E, 026F (3)). -/
def HasFppfEffectiveDescent {C : Type*} [Category C] (p : C ⥤ Scheme.{0}) : Prop :=
  ∀ (S : Scheme.{0}) (ι : Type) (U : ι → Scheme.{0}) (f : ∀ i, U i ⟶ S),
    Sieve.ofArrows U f ∈ Scheme.fppfTopology S →
    ∀ (x : ι → C) (hx : ∀ i, p.obj (x i) = U i)
      (y : ι → ι → C)
      (hy : ∀ i j, p.obj (y i j) = Limits.pullback (f i) (f j))
      (pr₁ : ∀ i j, y i j ⟶ x i)
      (pr₂ : ∀ i j, y i j ⟶ x j),
      (∀ i j, p.map (pr₁ i j) =
        eqToHom (hy i j) ≫ Limits.pullback.fst (f i) (f j) ≫ eqToHom (hx i).symm) →
      (∀ i j, p.map (pr₂ i j) =
        eqToHom (hy i j) ≫ Limits.pullback.snd (f i) (f j) ≫ eqToHom (hx j).symm) →
      (∀ (i j k : ι) (w : C) (a : w ⟶ y i j) (b : w ⟶ y j k) (c : w ⟶ y i k),
        p.map a ≫ eqToHom (hy i j) ≫ Limits.pullback.fst (f i) (f j) =
          p.map c ≫ eqToHom (hy i k) ≫ Limits.pullback.fst (f i) (f k) →
        p.map a ≫ eqToHom (hy i j) ≫ Limits.pullback.snd (f i) (f j) =
          p.map b ≫ eqToHom (hy j k) ≫ Limits.pullback.fst (f j) (f k) →
        p.map b ≫ eqToHom (hy j k) ≫ Limits.pullback.snd (f j) (f k) =
          p.map c ≫ eqToHom (hy i k) ≫ Limits.pullback.snd (f i) (f k) →
        a ≫ pr₂ i j = b ≫ pr₁ j k →
        (a ≫ pr₁ i j = c ≫ pr₁ i k ∧ b ≫ pr₂ j k = c ≫ pr₂ i k)) →
      ∃ (x₀ : C) (hx₀ : p.obj x₀ = S) (φ : ∀ i, x i ⟶ x₀),
        (∀ i, p.map (φ i) = eqToHom (hx i) ≫ f i ≫ eqToHom hx₀.symm) ∧
        (∀ i j, pr₁ i j ≫ φ i = pr₂ i j ≫ φ j)

/-- `(I, pi_1, pi_2)` represents the 2-fiber product `(Sch / p(x)) x_C (Sch / p(y))` (Tag 04SJ). -/
def RepresentsIsom {C : Type*} [Category C] (p : C ⥤ Scheme.{0}) (x y : C)
    (I : Scheme.{0}ᵒᵖ ⥤ Type) (π₁ : I ⟶ yoneda.obj (p.obj x))
    (π₂ : I ⟶ yoneda.obj (p.obj y)) : Prop :=
  ∃ equiv : ∀ {z : C} (φ : z ⟶ x),
      {s : I.obj (op (p.obj z)) // π₁.app (op (p.obj z)) s = p.map φ} ≃ (z ⟶ y),
    (∀ {z : C} (φ : z ⟶ x)
      (s : {s : I.obj (op (p.obj z)) // π₁.app (op (p.obj z)) s = p.map φ}),
      π₂.app (op (p.obj z)) s.1 = p.map (equiv φ s)) ∧
    (∀ {z' z : C} (χ : z' ⟶ z) (φ : z ⟶ x)
      (s : {s : I.obj (op (p.obj z)) // π₁.app (op (p.obj z)) s = p.map φ}),
      equiv (χ ≫ φ) ⟨I.map (p.map χ).op s.1,
        (NatTrans.naturality_apply π₁ (p.map χ).op s.1).trans
          ((congrArg (p.map χ ≫ ·) s.2).trans (p.map_comp χ φ).symm)⟩ =
        χ ≫ equiv φ s)

/-- `p : C -> Scheme.{0}` is an algebraic stack (Stacks Project, Tag 026O): a stack in groupoids
for the fppf topology with diagonal representable by algebraic spaces and a smooth surjective
1-morphism from a scheme. -/
def IsAlgebraicStack {C : Type*} [Category C] (p : C ⥤ Scheme.{0}) : Prop :=
  IsFiberedInGroupoids p ∧
  HasFppfMorphismDescent p ∧
  HasFppfEffectiveDescent p ∧
  (∀ x y : C, ∃ (I : Scheme.{0}ᵒᵖ ⥤ Type)
    (π₁ : I ⟶ yoneda.obj (p.obj x)) (π₂ : I ⟶ yoneda.obj (p.obj y)),
    IsAlgebraicSpace I ∧ RepresentsIsom p x y I π₁ π₂) ∧
  (∃ (U : Scheme.{0}) (u : C), p.obj u = U ∧
    ∀ x : C, ∃ (I : Scheme.{0}ᵒᵖ ⥤ Type)
      (π₁ : I ⟶ yoneda.obj (p.obj x)) (π₂ : I ⟶ yoneda.obj (p.obj u)),
      IsAlgebraicSpace I ∧ IsSpaceSmooth π₁ ∧ IsSpaceSurjective π₁ ∧
        RepresentsIsom p x u I π₁ π₂)

/-- Is the fibred category of pairs `(X -> S, L)`, where `X -> S` is a flat, proper, finitely
presented morphism of algebraic spaces and `L` is a relatively big line bundle on `X`, an algebraic
stack? -/
theorem main : IsAlgebraicStack relBigPairProj := by
  sorry

end OMA.S_mo_212651
