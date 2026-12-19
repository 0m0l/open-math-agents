import Mathlib.Logic.Equiv.Defs

/-!
# Equivalence of categories between recollements and TTF triples

Source: https://mathoverflow.net/questions/210705

The question asks for a categorical equivalence between a category of TTF
triples on a fixed category `A` and a category of recollements centered at `A`,
lifting the well-known object-level correspondence from Beilinson-Bernstein-
Deligne to an equivalence of categories.

We formalize pointed categories, adjunctions, recollements centered at a fixed
pointed category `A`, stable TTF triples on `A`, the categories `RecolCat A`
and `TTFCat A`, and state that they are equivalent via the functor sending each
recollement `(i*, i_*, i^!, j_!, j*, j_*)` to `(essIm j_!, essIm i_*, essIm j_*)`,
together with a non-degeneracy witness exhibiting a pointed category with two
distinct, incomparable non-trivial TTF triples.
-/

namespace OMA.S_mo_210705

/-- A general category with universe-polymorphic objects and morphisms. -/
structure Cat.{u, v} : Type (max (u + 1) (v + 1)) where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between categories. -/
structure Functor.{u₁, v₁, u₂, v₂} (C : Cat.{u₁, v₁}) (D : Cat.{u₂, v₂}) :
    Type (max u₁ v₁ u₂ v₂) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor. -/
abbrev idFunctor.{u, v} (C : Cat.{u, v}) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors. -/
abbrev compFunctor.{u₁, v₁, u₂, v₂, u₃, v₃}
    {C : Cat.{u₁, v₁}} {D : Cat.{u₂, v₂}} {E : Cat.{u₃, v₃}}
    (G : Functor D E) (F : Functor C D) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- A natural transformation between parallel functors. -/
structure NatTrans.{u₁, v₁, u₂, v₂} {C : Cat.{u₁, v₁}} {D : Cat.{u₂, v₂}}
    (F G : Functor C D) : Type (max u₁ v₂) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (G.map f) (app X) = D.comp (app Y) (F.map f)

/-- A morphism is an isomorphism if it admits a two-sided inverse. -/
def IsIso.{u, v} {C : Cat.{u, v}} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- Two objects in a category are isomorphic. -/
def AreIso.{u, v} (C : Cat.{u, v}) (X Y : C.Obj) : Prop :=
  ∃ f : C.Hom X Y, IsIso f

/-- A natural isomorphism between parallel functors. -/
structure NatIso.{u₁, v₁, u₂, v₂} {C : Cat.{u₁, v₁}} {D : Cat.{u₂, v₂}}
    (F G : Functor C D) : Type (max u₁ v₂) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv : ∀ X : C.Obj, D.comp (inv.app X) (hom.app X) = D.id (F.obj X)
  inv_hom : ∀ X : C.Obj, D.comp (hom.app X) (inv.app X) = D.id (G.obj X)

/-- An equivalence of categories. -/
structure CatEquiv.{u₁, v₁, u₂, v₂} (C : Cat.{u₁, v₁}) (D : Cat.{u₂, v₂}) :
    Type (max u₁ v₁ u₂ v₂) where
  toFun : Functor C D
  invFun : Functor D C
  unitIso : NatIso (idFunctor C) (compFunctor invFun toFun)
  counitIso : NatIso (compFunctor toFun invFun) (idFunctor D)

/-- A small pointed category (a category with a zero object). -/
structure PointedCat : Type 1 where
  toCat : Cat.{0, 0}
  zeroObj : toCat.Obj
  toZero : ∀ X : toCat.Obj, toCat.Hom X zeroObj
  fromZero : ∀ X : toCat.Obj, toCat.Hom zeroObj X
  toZero_uniq : ∀ {X : toCat.Obj} (f : toCat.Hom X zeroObj), f = toZero X
  fromZero_uniq : ∀ {X : toCat.Obj} (f : toCat.Hom zeroObj X), f = fromZero X

/-- Canonical zero morphism factoring through the zero object. -/
def zeroHom (A : PointedCat) (X Y : A.toCat.Obj) : A.toCat.Hom X Y :=
  A.toCat.comp (A.fromZero Y) (A.toZero X)

/-- An object is a zero object iff it is isomorphic to `A.zeroObj`. -/
def IsZeroObj (A : PointedCat) (X : A.toCat.Obj) : Prop :=
  AreIso A.toCat X A.zeroObj

/-- Essential image of a functor. -/
def essIm {C D : Cat.{0, 0}} (F : Functor C D) (Y : D.Obj) : Prop :=
  ∃ X : C.Obj, AreIso D Y (F.obj X)

/-- A functor is fully faithful if its action on each hom-set is bijective. -/
def FullyFaithful {C D : Cat.{0, 0}} (F : Functor C D) : Prop :=
  ∀ X Y : C.Obj, Function.Bijective (fun f : C.Hom X Y => F.map f)

/-- An adjunction `L ⊣ R` given by unit, counit, and triangle identities. -/
structure Adjunction {C D : Cat.{0, 0}} (L : Functor C D) (R : Functor D C) : Type where
  unit : NatTrans (idFunctor C) (compFunctor R L)
  counit : NatTrans (compFunctor L R) (idFunctor D)
  left_triangle : ∀ X : C.Obj,
    D.comp (counit.app (L.obj X)) (L.map (unit.app X)) = D.id (L.obj X)
  right_triangle : ∀ Y : D.Obj,
    C.comp (R.map (counit.app Y)) (unit.app (R.obj Y)) = C.id (R.obj Y)

/-- A recollement centered at a fixed pointed category `A`. -/
structure Recollement (A : PointedCat) : Type 1 where
  A' : PointedCat
  A'' : PointedCat
  iL : Functor A.toCat A'.toCat
  iM : Functor A'.toCat A.toCat
  iR : Functor A.toCat A'.toCat
  jL : Functor A''.toCat A.toCat
  jM : Functor A.toCat A''.toCat
  jR : Functor A''.toCat A.toCat
  adj_iLM : Adjunction iL iM
  adj_iMR : Adjunction iM iR
  adj_jLM : Adjunction jL jM
  adj_jMR : Adjunction jM jR
  iM_ff : FullyFaithful iM
  jL_ff : FullyFaithful jL
  jR_ff : FullyFaithful jR
  ker_jM_eq_essIm_iM : ∀ X : A.toCat.Obj, IsZeroObj A'' (jM.obj X) ↔ essIm iM X
  counit_j_iso_of_iL_zero : ∀ X : A.toCat.Obj,
    IsZeroObj A' (iL.obj X) → IsIso (adj_jLM.counit.app X)
  unit_j_iso_of_iR_zero : ∀ X : A.toCat.Obj,
    IsZeroObj A' (iR.obj X) → IsIso (adj_jMR.unit.app X)

/-- A stable TTF triple `(X, Y, Z)` on a fixed pointed category `A`. -/
structure TTFTriple (A : PointedCat) : Type where
  X : A.toCat.Obj → Prop
  Y : A.toCat.Obj → Prop
  Z : A.toCat.Obj → Prop
  X_replete : ∀ {a b : A.toCat.Obj}, AreIso A.toCat a b → X a → X b
  Y_replete : ∀ {a b : A.toCat.Obj}, AreIso A.toCat a b → Y a → Y b
  Z_replete : ∀ {a b : A.toCat.Obj}, AreIso A.toCat a b → Z a → Z b
  X_eq_leftOrth_Y : ∀ a : A.toCat.Obj,
    X a ↔ ∀ b : A.toCat.Obj, Y b → ∀ f : A.toCat.Hom a b, f = zeroHom A a b
  Y_eq_rightOrth_X : ∀ b : A.toCat.Obj,
    Y b ↔ ∀ a : A.toCat.Obj, X a → ∀ f : A.toCat.Hom a b, f = zeroHom A a b
  Y_eq_leftOrth_Z : ∀ a : A.toCat.Obj,
    Y a ↔ ∀ b : A.toCat.Obj, Z b → ∀ f : A.toCat.Hom a b, f = zeroHom A a b
  Z_eq_rightOrth_Y : ∀ b : A.toCat.Obj,
    Z b ↔ ∀ a : A.toCat.Obj, Y a → ∀ f : A.toCat.Hom a b, f = zeroHom A a b
  rY : A.toCat.Obj → A.toCat.Obj
  rY_mem : ∀ a : A.toCat.Obj, Y (rY a)
  ηY : ∀ a : A.toCat.Obj, A.toCat.Hom a (rY a)
  lift_rY : ∀ {a b : A.toCat.Obj}, Y b → A.toCat.Hom a b → A.toCat.Hom (rY a) b
  lift_rY_comp : ∀ {a b : A.toCat.Obj} (hb : Y b) (f : A.toCat.Hom a b),
    A.toCat.comp (lift_rY hb f) (ηY a) = f
  lift_rY_uniq : ∀ {a b : A.toCat.Obj} (_ : Y b) (g₁ g₂ : A.toCat.Hom (rY a) b),
    A.toCat.comp g₁ (ηY a) = A.toCat.comp g₂ (ηY a) → g₁ = g₂
  cY : A.toCat.Obj → A.toCat.Obj
  cY_mem : ∀ a : A.toCat.Obj, Y (cY a)
  εY : ∀ a : A.toCat.Obj, A.toCat.Hom (cY a) a
  lift_cY : ∀ {a b : A.toCat.Obj}, Y a → A.toCat.Hom a b → A.toCat.Hom a (cY b)
  lift_cY_comp : ∀ {a b : A.toCat.Obj} (ha : Y a) (f : A.toCat.Hom a b),
    A.toCat.comp (εY b) (lift_cY ha f) = f
  lift_cY_uniq : ∀ {a b : A.toCat.Obj} (_ : Y a) (g₁ g₂ : A.toCat.Hom a (cY b)),
    A.toCat.comp (εY b) g₁ = A.toCat.comp (εY b) g₂ → g₁ = g₂
  cX : A.toCat.Obj → A.toCat.Obj
  cX_mem : ∀ a : A.toCat.Obj, X (cX a)
  εX : ∀ a : A.toCat.Obj, A.toCat.Hom (cX a) a
  lift_cX : ∀ {a b : A.toCat.Obj}, X a → A.toCat.Hom a b → A.toCat.Hom a (cX b)
  lift_cX_comp : ∀ {a b : A.toCat.Obj} (ha : X a) (f : A.toCat.Hom a b),
    A.toCat.comp (εX b) (lift_cX ha f) = f
  lift_cX_uniq : ∀ {a b : A.toCat.Obj} (_ : X a) (g₁ g₂ : A.toCat.Hom a (cX b)),
    A.toCat.comp (εX b) g₁ = A.toCat.comp (εX b) g₂ → g₁ = g₂
  rZ : A.toCat.Obj → A.toCat.Obj
  rZ_mem : ∀ a : A.toCat.Obj, Z (rZ a)
  ηZ : ∀ a : A.toCat.Obj, A.toCat.Hom a (rZ a)
  lift_rZ : ∀ {a b : A.toCat.Obj}, Z b → A.toCat.Hom a b → A.toCat.Hom (rZ a) b
  lift_rZ_comp : ∀ {a b : A.toCat.Obj} (hb : Z b) (f : A.toCat.Hom a b),
    A.toCat.comp (lift_rZ hb f) (ηZ a) = f
  lift_rZ_uniq : ∀ {a b : A.toCat.Obj} (_ : Z b) (g₁ g₂ : A.toCat.Hom (rZ a) b),
    A.toCat.comp g₁ (ηZ a) = A.toCat.comp g₂ (ηZ a) → g₁ = g₂
  ext_X : ∀ {a z : A.toCat.Obj}, Z z → A.toCat.Hom (cX a) z → A.toCat.Hom a z
  ext_X_comp : ∀ {a z : A.toCat.Obj} (hz : Z z) (f : A.toCat.Hom (cX a) z),
    A.toCat.comp (ext_X hz f) (εX a) = f
  ext_X_uniq : ∀ {a z : A.toCat.Obj} (_ : Z z) (g₁ g₂ : A.toCat.Hom a z),
    A.toCat.comp g₁ (εX a) = A.toCat.comp g₂ (εX a) → g₁ = g₂
  lift_XZ : ∀ {x₁ x₂ : A.toCat.Obj}, X x₁ → X x₂ → A.toCat.Hom x₁ (rZ x₂) → A.toCat.Hom x₁ x₂
  lift_XZ_comp : ∀ {x₁ x₂ : A.toCat.Obj} (h₁ : X x₁) (h₂ : X x₂) (f : A.toCat.Hom x₁ (rZ x₂)),
    A.toCat.comp (ηZ x₂) (lift_XZ h₁ h₂ f) = f
  lift_XZ_uniq : ∀ {x₁ x₂ : A.toCat.Obj} (_ : X x₁) (_ : X x₂) (g₁ g₂ : A.toCat.Hom x₁ x₂),
    A.toCat.comp (ηZ x₂) g₁ = A.toCat.comp (ηZ x₂) g₂ → g₁ = g₂

/-- A pre-morphism between recollements centered at `A`: a functor on the
subcategories `A'` compatible with the embeddings `iM` up to isomorphism. -/
structure PreRecolMor {A : PointedCat} (R₁ R₂ : Recollement A) : Type where
  F : Functor R₁.A'.toCat R₂.A'.toCat
  α : NatTrans R₁.iM (compFunctor R₂.iM F)
  hα : ∀ C : R₁.A'.toCat.Obj, IsIso (α.app C)

/-- Equivalence of pre-morphisms of recollements via compatible pointwise isomorphisms. -/
def PreRecolMorEquiv {A : PointedCat} {R₁ R₂ : Recollement A}
    (m₁ m₂ : PreRecolMor R₁ R₂) : Prop :=
  ∀ C : R₁.A'.toCat.Obj,
    ∃ (g : R₂.A'.toCat.Hom (m₁.F.obj C) (m₂.F.obj C))
      (gInv : R₂.A'.toCat.Hom (m₂.F.obj C) (m₁.F.obj C)),
      R₂.A'.toCat.comp gInv g = R₂.A'.toCat.id (m₁.F.obj C) ∧
      R₂.A'.toCat.comp g gInv = R₂.A'.toCat.id (m₂.F.obj C) ∧
      A.toCat.comp (R₂.iM.map g) (m₁.α.app C) = m₂.α.app C

/-- Setoid on pre-morphisms of recollements. -/
def preRecolMorSetoid {A : PointedCat} (R₁ R₂ : Recollement A) :
    Setoid (PreRecolMor R₁ R₂) where
  r := PreRecolMorEquiv
  iseqv :=
    { refl := fun m C =>
        ⟨R₂.A'.toCat.id (m.F.obj C), R₂.A'.toCat.id (m.F.obj C),
          R₂.A'.toCat.id_comp _, R₂.A'.toCat.id_comp _,
          by rw [R₂.iM.map_id, A.toCat.id_comp]⟩
      symm := fun h C => by
        rcases h C with ⟨g, gInv, h1, h2, h3⟩
        refine ⟨gInv, g, h2, h1, ?_⟩
        rw [← h3, ← A.toCat.assoc, ← R₂.iM.map_comp, h1, R₂.iM.map_id, A.toCat.id_comp]
      trans := fun h12 h23 C => by
        rcases h12 C with ⟨g1, g1i, a1, a2, a3⟩
        rcases h23 C with ⟨g2, g2i, b1, b2, b3⟩
        refine ⟨R₂.A'.toCat.comp g2 g1, R₂.A'.toCat.comp g1i g2i, ?_, ?_, ?_⟩
        · rw [R₂.A'.toCat.assoc, ← R₂.A'.toCat.assoc g2i g2 g1, b1, R₂.A'.toCat.id_comp, a1]
        · rw [R₂.A'.toCat.assoc, ← R₂.A'.toCat.assoc g1 g1i g2i, a2, R₂.A'.toCat.id_comp, b2]
        · rw [R₂.iM.map_comp, A.toCat.assoc, a3, b3] }

/-- Morphisms in `RecolCat A` are compatible isomorphism classes of pre-morphisms. -/
def RecolHom {A : PointedCat} (R₁ R₂ : Recollement A) : Type :=
  Quotient (preRecolMorSetoid R₁ R₂)

/-- Identity pre-morphism of recollements. -/
abbrev preRecolId {A : PointedCat} (R : Recollement A) : PreRecolMor R R where
  F := idFunctor R.A'.toCat
  α :=
    { app := fun C => A.toCat.id (R.iM.obj C)
      naturality := fun f => by rw [A.toCat.id_comp, A.toCat.comp_id] }
  hα := fun C => ⟨A.toCat.id (R.iM.obj C), A.toCat.id_comp _, A.toCat.id_comp _⟩

/-- Composition of pre-morphisms of recollements. -/
abbrev preRecolComp {A : PointedCat} {R₁ R₂ R₃ : Recollement A}
    (m₂ : PreRecolMor R₂ R₃) (m₁ : PreRecolMor R₁ R₂) : PreRecolMor R₁ R₃ where
  F := compFunctor m₂.F m₁.F
  α :=
    { app := fun C => A.toCat.comp (m₂.α.app (m₁.F.obj C)) (m₁.α.app C)
      naturality := fun f => by
        change A.toCat.comp (R₃.iM.map (m₂.F.map (m₁.F.map f)))
            (A.toCat.comp (m₂.α.app (m₁.F.obj _)) (m₁.α.app _)) =
          A.toCat.comp (A.toCat.comp (m₂.α.app (m₁.F.obj _)) (m₁.α.app _)) (R₁.iM.map f)
        rw [← A.toCat.assoc, m₂.α.naturality (m₁.F.map f), A.toCat.assoc,
          m₁.α.naturality f, A.toCat.assoc] }
  hα := fun C => by
    rcases m₁.hα C with ⟨g1, h1l, h1r⟩
    rcases m₂.hα (m₁.F.obj C) with ⟨g2, h2l, h2r⟩
    refine ⟨A.toCat.comp g1 g2, ?_, ?_⟩
    · rw [A.toCat.assoc, ← A.toCat.assoc g2 _ _, h2l, A.toCat.id_comp, h1l]
    · rw [A.toCat.assoc, ← A.toCat.assoc (m₁.α.app C) g1 g2, h1r, A.toCat.id_comp, h2r]

/-- The category of recollements centered at a fixed pointed category `A`. -/
def RecolCat (A : PointedCat) : Cat.{1, 0} where
  Obj := Recollement A
  Hom := RecolHom
  id := fun R => Quotient.mk (preRecolMorSetoid R R) (preRecolId R)
  comp := fun {R₁ R₂ R₃} =>
    Quotient.lift₂ (fun m₂ m₁ => Quotient.mk (preRecolMorSetoid R₁ R₃) (preRecolComp m₂ m₁))
      (fun m₂ m₁ m₂' m₁' h₂ h₁ => by
        apply Quotient.sound
        intro C
        rcases h₁ C with ⟨g1, g1i, a1, a2, a3⟩
        rcases h₂ (m₁'.F.obj C) with ⟨g2, g2i, b1, b2, b3⟩
        refine ⟨R₃.A'.toCat.comp g2 (m₂.F.map g1),
          R₃.A'.toCat.comp (m₂.F.map g1i) g2i, ?_, ?_, ?_⟩
        · rw [R₃.A'.toCat.assoc, ← R₃.A'.toCat.assoc g2i g2 _, b1, R₃.A'.toCat.id_comp,
            ← m₂.F.map_comp, a1, m₂.F.map_id]
        · rw [R₃.A'.toCat.assoc, ← R₃.A'.toCat.assoc (m₂.F.map g1) (m₂.F.map g1i) g2i,
            ← m₂.F.map_comp, a2, m₂.F.map_id, R₃.A'.toCat.id_comp, b2]
        · change A.toCat.comp (R₃.iM.map (R₃.A'.toCat.comp g2 (m₂.F.map g1)))
              (A.toCat.comp (m₂.α.app (m₁.F.obj C)) (m₁.α.app C)) =
            A.toCat.comp (m₂'.α.app (m₁'.F.obj C)) (m₁'.α.app C)
          rw [R₃.iM.map_comp, A.toCat.assoc, ← A.toCat.assoc (R₃.iM.map (m₂.F.map g1)),
            m₂.α.naturality g1, A.toCat.assoc, a3, ← A.toCat.assoc, b3])
  id_comp := fun {_ R₂} f => Quotient.inductionOn f fun m => Quotient.sound fun C =>
    ⟨R₂.A'.toCat.id _, R₂.A'.toCat.id _, R₂.A'.toCat.id_comp _, R₂.A'.toCat.id_comp _,
      by change A.toCat.comp (R₂.iM.map (R₂.A'.toCat.id _))
          (A.toCat.comp (A.toCat.id _) (m.α.app C)) = m.α.app C
         rw [R₂.iM.map_id, A.toCat.id_comp, A.toCat.id_comp]⟩
  comp_id := fun {_ R₂} f => Quotient.inductionOn f fun m => Quotient.sound fun C =>
    ⟨R₂.A'.toCat.id _, R₂.A'.toCat.id _, R₂.A'.toCat.id_comp _, R₂.A'.toCat.id_comp _,
      by change A.toCat.comp (R₂.iM.map (R₂.A'.toCat.id _))
          (A.toCat.comp (m.α.app C) (A.toCat.id _)) = m.α.app C
         rw [R₂.iM.map_id, A.toCat.id_comp, A.toCat.comp_id]⟩
  assoc := fun {_ _ _ R₄} h g f => Quotient.inductionOn₃ h g f fun m₃ m₂ m₁ => Quotient.sound fun C =>
    ⟨R₄.A'.toCat.id _, R₄.A'.toCat.id _, R₄.A'.toCat.id_comp _, R₄.A'.toCat.id_comp _,
      by change A.toCat.comp (R₄.iM.map (R₄.A'.toCat.id _))
          (A.toCat.comp (A.toCat.comp (m₃.α.app _) (m₂.α.app _)) (m₁.α.app C)) =
          A.toCat.comp (m₃.α.app _) (A.toCat.comp (m₂.α.app _) (m₁.α.app C))
         rw [R₄.iM.map_id, A.toCat.id_comp, A.toCat.assoc]⟩

/-- The category of TTF triples on a fixed pointed category `A`, ordered by
inclusion of the central TTF subcategory `Y`. -/
def TTFCat (A : PointedCat) : Cat.{0, 0} where
  Obj := TTFTriple A
  Hom := fun T₁ T₂ => PLift (∀ x : A.toCat.Obj, T₁.Y x → T₂.Y x)
  id := fun _ => ⟨fun _ h => h⟩
  comp := fun g f => ⟨fun x h => g.down x (f.down x h)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The correspondence between recollements centered at `A` and TTF triples on `A`
extends to an equivalence of categories `RecolCat A ≃ TTFCat A`, and there exists a
pointed category admitting two distinct, incomparable non-trivial TTF triples. -/
theorem main :
    (∀ A : PointedCat,
      ∃ E : CatEquiv (RecolCat A) (TTFCat A),
        ∀ R : Recollement A,
          (E.toFun.obj R).X = essIm R.jL ∧
          (E.toFun.obj R).Y = essIm R.iM ∧
          (E.toFun.obj R).Z = essIm R.jR) ∧
    (∃ (A : PointedCat) (T₁ T₂ : TTFTriple A),
      (∃ x : A.toCat.Obj, T₁.Y x ∧ ¬ T₂.Y x) ∧
      (∃ x : A.toCat.Obj, T₂.Y x ∧ ¬ T₁.Y x) ∧
      (∃ x : A.toCat.Obj, T₁.X x ∧ ¬ IsZeroObj A x) ∧
      (∃ x : A.toCat.Obj, T₁.Y x ∧ ¬ IsZeroObj A x) ∧
      (∃ x : A.toCat.Obj, T₁.Z x ∧ ¬ IsZeroObj A x)) := by
  sorry

end OMA.S_mo_210705
