import Mathlib

/-!
# Pullbacks of Abelian Categories and their Ext-Groups

Formalization of MathOverflow question 71001.

Given abelian categories `A`, `B`, `C` (with enough injectives) and exact functors
`F : A ⥤ C` and `G : B ⥤ C` (having both left and right adjoints), define the concrete
pullback category `PullbackCat F G` whose objects are triples `(objA, objB, iso)` with
`iso : F.obj objA ≅ G.obj objB` and whose morphisms are pairs `(homA, homB)` satisfying
`F.map homA ≫ Y.iso.hom = X.iso.hom ≫ G.map homB`.

Assuming `PullbackCat F G` is abelian with enough injectives and the two projection functors
`projA` and `projB` are additive and exact, `main` asks whether there exist additive boundary
morphisms `δ n : Ext^n_C(F X.objA, G Y.objB) →+ Ext^{n+1}_{PullbackCat F G}(X, Y)` making the
emerging Mayer-Vietoris sequence of `Ext` groups long exact.
-/

namespace OMA.S_mo_71001

open CategoryTheory CategoryTheory.Limits

/-- Objects of the concrete pullback category `A ×_C B` along `F : A ⥤ C` and `G : B ⥤ C`. -/
structure PullbackCat {A B C : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    (F : A ⥤ C) (G : B ⥤ C) where
  objA : A
  objB : B
  iso : F.obj objA ≅ G.obj objB

/-- Morphisms in the concrete pullback category `PullbackCat F G`. -/
structure PullbackCat.Hom {A B C : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    {F : A ⥤ C} {G : B ⥤ C} (X Y : PullbackCat F G) where
  homA : X.objA ⟶ Y.objA
  homB : X.objB ⟶ Y.objB
  comm : F.map homA ≫ Y.iso.hom = X.iso.hom ≫ G.map homB

/-- Category structure on `PullbackCat F G`. -/
instance instCategoryPullbackCat {A B C : Type 1} [Category.{0} A] [Category.{0} B]
    [Category.{0} C] (F : A ⥤ C) (G : B ⥤ C) : Category.{0} (PullbackCat F G) where
  Hom := PullbackCat.Hom
  id X :=
    { homA := 𝟙 X.objA
      homB := 𝟙 X.objB
      comm :=
        (congrArg (· ≫ X.iso.hom) (F.map_id X.objA)).trans <|
          (Category.id_comp X.iso.hom).trans <|
            (Category.comp_id X.iso.hom).symm.trans <|
              congrArg (X.iso.hom ≫ ·) (G.map_id X.objB).symm }
  comp {X Y Z} f g :=
    { homA := f.homA ≫ g.homA
      homB := f.homB ≫ g.homB
      comm :=
        (congrArg (· ≫ Z.iso.hom) (F.map_comp f.homA g.homA)).trans <|
          (Category.assoc (F.map f.homA) (F.map g.homA) Z.iso.hom).trans <|
            (congrArg (F.map f.homA ≫ ·) g.comm).trans <|
              (Category.assoc (F.map f.homA) Y.iso.hom (G.map g.homB)).symm.trans <|
                (congrArg (· ≫ G.map g.homB) f.comm).trans <|
                  (Category.assoc X.iso.hom (G.map f.homB) (G.map g.homB)).trans <|
                    congrArg (X.iso.hom ≫ ·) (G.map_comp f.homB g.homB).symm }
  id_comp {X Y} f :=
    match f with
    | ⟨u, v, c⟩ =>
      (Category.id_comp u).rec
        (motive := fun u' _ =>
          ∀ (v' : X.objB ⟶ Y.objB) (_ : 𝟙 X.objB ≫ v = v')
            (c₀ : F.map (𝟙 X.objA ≫ u) ≫ Y.iso.hom = X.iso.hom ≫ G.map (𝟙 X.objB ≫ v))
            (c' : F.map u' ≫ Y.iso.hom = X.iso.hom ≫ G.map v'),
            PullbackCat.Hom.mk (𝟙 X.objA ≫ u) (𝟙 X.objB ≫ v) c₀ = PullbackCat.Hom.mk u' v' c')
        (fun _ hv' =>
          hv'.rec
            (motive := fun v'' _ =>
              ∀ (c₀ : F.map (𝟙 X.objA ≫ u) ≫ Y.iso.hom = X.iso.hom ≫ G.map (𝟙 X.objB ≫ v))
                (c' : F.map (𝟙 X.objA ≫ u) ≫ Y.iso.hom = X.iso.hom ≫ G.map v''),
                PullbackCat.Hom.mk (𝟙 X.objA ≫ u) (𝟙 X.objB ≫ v) c₀ =
                  PullbackCat.Hom.mk (𝟙 X.objA ≫ u) v'' c')
            (fun _ _ => rfl))
        v (Category.id_comp v) _ c
  comp_id {X Y} f :=
    match f with
    | ⟨u, v, c⟩ =>
      (Category.comp_id u).rec
        (motive := fun u' _ =>
          ∀ (v' : X.objB ⟶ Y.objB) (_ : v ≫ 𝟙 Y.objB = v')
            (c₀ : F.map (u ≫ 𝟙 Y.objA) ≫ Y.iso.hom = X.iso.hom ≫ G.map (v ≫ 𝟙 Y.objB))
            (c' : F.map u' ≫ Y.iso.hom = X.iso.hom ≫ G.map v'),
            PullbackCat.Hom.mk (u ≫ 𝟙 Y.objA) (v ≫ 𝟙 Y.objB) c₀ = PullbackCat.Hom.mk u' v' c')
        (fun _ hv' =>
          hv'.rec
            (motive := fun v'' _ =>
              ∀ (c₀ : F.map (u ≫ 𝟙 Y.objA) ≫ Y.iso.hom = X.iso.hom ≫ G.map (v ≫ 𝟙 Y.objB))
                (c' : F.map (u ≫ 𝟙 Y.objA) ≫ Y.iso.hom = X.iso.hom ≫ G.map v''),
                PullbackCat.Hom.mk (u ≫ 𝟙 Y.objA) (v ≫ 𝟙 Y.objB) c₀ =
                  PullbackCat.Hom.mk (u ≫ 𝟙 Y.objA) v'' c')
            (fun _ _ => rfl))
        v (Category.comp_id v) _ c
  assoc {W _ _ Z} f g h :=
    (Category.assoc f.homA g.homA h.homA).rec
      (motive := fun u' _ =>
        ∀ (v' : W.objB ⟶ Z.objB) (_ : (f.homB ≫ g.homB) ≫ h.homB = v')
          (c₀ : F.map ((f.homA ≫ g.homA) ≫ h.homA) ≫ Z.iso.hom =
            W.iso.hom ≫ G.map ((f.homB ≫ g.homB) ≫ h.homB))
          (c' : F.map u' ≫ Z.iso.hom = W.iso.hom ≫ G.map v'),
          PullbackCat.Hom.mk ((f.homA ≫ g.homA) ≫ h.homA) ((f.homB ≫ g.homB) ≫ h.homB) c₀ =
            PullbackCat.Hom.mk u' v' c')
      (fun _ hv' =>
        hv'.rec
          (motive := fun v'' _ =>
            ∀ (c₀ : F.map ((f.homA ≫ g.homA) ≫ h.homA) ≫ Z.iso.hom =
              W.iso.hom ≫ G.map ((f.homB ≫ g.homB) ≫ h.homB))
              (c' : F.map ((f.homA ≫ g.homA) ≫ h.homA) ≫ Z.iso.hom = W.iso.hom ≫ G.map v''),
              PullbackCat.Hom.mk ((f.homA ≫ g.homA) ≫ h.homA) ((f.homB ≫ g.homB) ≫ h.homB) c₀ =
                PullbackCat.Hom.mk ((f.homA ≫ g.homA) ≫ h.homA) v'' c')
          (fun _ _ => rfl))
      (f.homB ≫ g.homB ≫ h.homB) (Category.assoc f.homB g.homB h.homB) _ _

/-- Projection from `PullbackCat F G` to `A`. -/
def projA {A B C : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    (F : A ⥤ C) (G : B ⥤ C) : PullbackCat F G ⥤ A where
  obj X := X.objA
  map f := f.homA
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Projection from `PullbackCat F G` to `B`. -/
def projB {A B C : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    (F : A ⥤ C) (G : B ⥤ C) : PullbackCat F G ⥤ B where
  obj X := X.objB
  map f := f.homB
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The pair map `Ext^n_D(X, Y) →+ Ext^n_A(X.objA, Y.objA) × Ext^n_B(X.objB, Y.objB)`. -/
noncomputable def extPairMap {A B C : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    [Abelian A] [Abelian B] [Abelian C] [HasExt.{0} A] [HasExt.{0} B] [HasExt.{0} C]
    (F : A ⥤ C) (G : B ⥤ C)
    [Abelian (PullbackCat F G)] [HasExt.{0} (PullbackCat F G)]
    [(projA F G).Additive] [PreservesFiniteLimits (projA F G)]
    [PreservesFiniteColimits (projA F G)]
    [(projB F G).Additive] [PreservesFiniteLimits (projB F G)]
    [PreservesFiniteColimits (projB F G)]
    (X Y : PullbackCat F G) (n : ℕ) :
    Abelian.Ext.{0} X Y n →+
      Abelian.Ext.{0} X.objA Y.objA n × Abelian.Ext.{0} X.objB Y.objB n :=
  ((projA F G).mapExtAddHom X Y n).prod ((projB F G).mapExtAddHom X Y n)

/-- The difference map
`Ext^n_A(X.objA, Y.objA) × Ext^n_B(X.objB, Y.objB) →+ Ext^n_C(F X.objA, G Y.objB)`
induced by `(a, b) ↦ F(a) ∘ Y.iso.hom - X.iso.hom ∘ G(b)`. -/
noncomputable def extDiffMap {A B C : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    [Abelian A] [Abelian B] [Abelian C] [HasExt.{0} A] [HasExt.{0} B] [HasExt.{0} C]
    (F : A ⥤ C) (G : B ⥤ C)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (X Y : PullbackCat F G) (n : ℕ) :
    Abelian.Ext.{0} X.objA Y.objA n × Abelian.Ext.{0} X.objB Y.objB n →+
      Abelian.Ext.{0} (F.obj X.objA) (G.obj Y.objB) n :=
  (((Abelian.Ext.mk₀ Y.iso.hom).postcomp (F.obj X.objA) (add_zero n)).comp
      (F.mapExtAddHom X.objA Y.objA n)).comp
    (AddMonoidHom.fst (Abelian.Ext.{0} X.objA Y.objA n) (Abelian.Ext.{0} X.objB Y.objB n)) -
  (((Abelian.Ext.mk₀ X.iso.hom).precomp (G.obj Y.objB) (zero_add n)).comp
      (G.mapExtAddHom X.objB Y.objB n)).comp
    (AddMonoidHom.snd (Abelian.Ext.{0} X.objA Y.objA n) (Abelian.Ext.{0} X.objB Y.objB n))

/-- Do there always exist boundary maps `Ext^n_C(F X.objA, G Y.objB) →+ Ext^{n+1}_D(X, Y)`
making the emerging sequence of `Ext` groups long exact? -/
theorem main :
    ∀ (A B C : Type 1) [Category.{0} A] [Category.{0} B] [Category.{0} C]
      [Abelian A] [Abelian B] [Abelian C]
      [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
      [HasExt.{0} A] [HasExt.{0} B] [HasExt.{0} C]
      (F : A ⥤ C) (G : B ⥤ C)
      [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
      [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
      [F.IsLeftAdjoint] [F.IsRightAdjoint] [G.IsLeftAdjoint] [G.IsRightAdjoint]
      [Abelian (PullbackCat F G)] [EnoughInjectives (PullbackCat F G)]
      [HasExt.{0} (PullbackCat F G)]
      [(projA F G).Additive] [PreservesFiniteLimits (projA F G)]
      [PreservesFiniteColimits (projA F G)]
      [(projB F G).Additive] [PreservesFiniteLimits (projB F G)]
      [PreservesFiniteColimits (projB F G)]
      (X Y : PullbackCat F G),
      ∃ δ : ∀ n : ℕ,
        Abelian.Ext.{0} (F.obj X.objA) (G.obj Y.objB) n →+ Abelian.Ext.{0} X Y (n + 1),
        Function.Injective (extPairMap F G X Y 0) ∧
        ∀ n : ℕ,
          (∀ p, extDiffMap F G X Y n p = 0 ↔ ∃ d, extPairMap F G X Y n d = p) ∧
          (∀ e, δ n e = 0 ↔ ∃ p, extDiffMap F G X Y n p = e) ∧
          (∀ d, extPairMap F G X Y (n + 1) d = 0 ↔ ∃ e, δ n e = d) := by
  sorry

end OMA.S_mo_71001
