import Mathlib.Logic.Basic

/-!
# Formalization of MathOverflow 496014: Colimits in Segal Spaces (Flagged Categories)

A Segal space can be modeled via the Ayala-Francis equivalence as a flagged category:
a small category `C` equipped with an essentially surjective functor `flag : G -> C`
from a groupoid `G` (the space of objects). In a flagged category there are two notions
of isomorphism between objects `a, b` of `G`:
- Strong isomorphism (`StrongIso`): an isomorphism (path) in `G`.
- Weak isomorphism (`WeakIso`): an isomorphism between `flag a` and `flag b` in `C`.

A flagged category is complete (a complete Segal space / univalent category) when
`flag` induces a bijection `Hom_G(a, b) -> Iso_C(flag a, flag b)` for all `a, b`.

Our main theorem establishes:
1. Yoneda and weak colimit uniqueness: objects with naturally isomorphic corepresentables
   are weakly isomorphic, and any two weak colimits of a diagram are weakly isomorphic.
2. Exact characterization of strong uniqueness: weak colimits in a flagged category are
   uniquely determined up to strong isomorphism if and only if every weak isomorphism
   lifts to a strong isomorphism; in particular, complete flagged categories satisfy
   strong uniqueness, and no weak-isomorphism-invariant predicate can separate weakly
   isomorphic objects up to strong isomorphism unless weak implies strong isomorphism.
3. Rezk completion: every flagged category admits a Dwyer-Kan equivalent complete flagged
   category (via the core groupoid of `C`) in which strong and weak isomorphism coincide
   and all weak colimits are uniquely determined up to strong isomorphism.
4. Non-complete separation benchmark: `nonCompleteFlagged` (discrete two-point groupoid
   over the terminal category) is not complete and has two weak colimits of the empty
   diagram (`false` and `true`) that are weakly isomorphic but not strongly isomorphic.
-/

namespace OMA.S_mo_496014

structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

structure CatIso (C : SmallCat) (x y : C.Obj) where
  toFun : C.Hom x y
  invFun : C.Hom y x
  left_inv : C.comp invFun toFun = C.id x
  right_inv : C.comp toFun invFun = C.id y

structure Groupoid where
  toCat : SmallCat
  inv : ∀ {x y : toCat.Obj}, toCat.Hom x y → toCat.Hom y x
  inv_comp : ∀ {x y : toCat.Obj} (f : toCat.Hom x y), toCat.comp (inv f) f = toCat.id x
  comp_inv : ∀ {x y : toCat.Obj} (f : toCat.Hom x y), toCat.comp f (inv f) = toCat.id y

structure Functor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x : C.Obj, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y),
    map (C.comp g f) = D.comp (map g) (map f)

def IsEssSurj {C D : SmallCat} (F : Functor C D) : Prop :=
  ∀ d : D.Obj, ∃ c : C.Obj, Nonempty (CatIso D (F.obj c) d)

def IsBijective {α β : Type} (f : α → β) : Prop :=
  ∃ g : β → α, (∀ a : α, g (f a) = a) ∧ (∀ b : β, f (g b) = b)

/-- A flagged category (the Ayala-Francis model of a Segal space). -/
structure FlaggedCat where
  G : Groupoid
  C : SmallCat
  flag : Functor G.toCat C
  essSurj : IsEssSurj flag

/-- Strong isomorphism: a morphism (path) in the object groupoid `G`. -/
def StrongIso (F : FlaggedCat) (a b : F.G.toCat.Obj) : Prop :=
  Nonempty (F.G.toCat.Hom a b)

/-- Weak isomorphism: an isomorphism in the underlying category `C`. -/
def WeakIso (F : FlaggedCat) (a b : F.G.toCat.Obj) : Prop :=
  Nonempty (CatIso F.C (F.flag.obj a) (F.flag.obj b))

/-- The canonical map from morphisms in `G` to isomorphisms in `C`. -/
def flagOnIso (F : FlaggedCat) {a b : F.G.toCat.Obj}
    (u : F.G.toCat.Hom a b) : CatIso F.C (F.flag.obj a) (F.flag.obj b) where
  toFun := F.flag.map u
  invFun := F.flag.map (F.G.inv u)
  left_inv := by
    rw [← F.flag.map_comp, F.G.inv_comp, F.flag.map_id]
  right_inv := by
    rw [← F.flag.map_comp, F.G.comp_inv, F.flag.map_id]

/-- Completeness (univalence): `flag` induces bijections `Hom_G(a, b) -> Iso_C(flag a, flag b)`. -/
def IsComplete (F : FlaggedCat) : Prop :=
  ∀ a b : F.G.toCat.Obj, IsBijective (flagOnIso F (a := a) (b := b))

/-- Natural isomorphism between corepresentable functors `Hom_C(x, -)` and `Hom_C(y, -)`. -/
structure RepNatIso (C : SmallCat) (x y : C.Obj) where
  toFun : ∀ z : C.Obj, C.Hom x z → C.Hom y z
  invFun : ∀ z : C.Obj, C.Hom y z → C.Hom x z
  left_inv : ∀ (z : C.Obj) (f : C.Hom x z), invFun z (toFun z f) = f
  right_inv : ∀ (z : C.Obj) (g : C.Hom y z), toFun z (invFun z g) = g
  nat_to : ∀ {z w : C.Obj} (h : C.Hom z w) (f : C.Hom x z),
    toFun w (C.comp h f) = C.comp h (toFun z f)
  nat_inv : ∀ {z w : C.Obj} (h : C.Hom z w) (g : C.Hom y z),
    invFun w (C.comp h g) = C.comp h (invFun z g)

/-- A cocone under a diagram `D : J -> C` with apex `x` (an element of `lim_J Hom_C(D j, x)`). -/
structure Cocone {J C : SmallCat} (D : Functor J C) (x : C.Obj) where
  leg : ∀ j : J.Obj, C.Hom (D.obj j) x
  comm : ∀ {j₁ j₂ : J.Obj} (u : J.Hom j₁ j₂), C.comp (leg j₂) (D.map u) = leg j₁

def coconePostcomp {J C : SmallCat} {D : Functor J C} {x y : C.Obj}
    (h : C.Hom x y) (c : Cocone D x) : Cocone D y where
  leg := fun j => C.comp h (c.leg j)
  comm := fun u => by
    rw [C.assoc, c.comm u]

/-- Weak colimit in a flagged category: `Hom_C(flag a, x) ≃ lim_J Hom_C(D j, x)` naturally in `x`. -/
def IsWeakColimit (F : FlaggedCat) {J : SmallCat} (D : Functor J F.C)
    (a : F.G.toCat.Obj) : Prop :=
  ∃ c : Cocone D (F.flag.obj a),
    ∀ x : F.C.Obj, IsBijective (fun h : F.C.Hom (F.flag.obj a) x => coconePostcomp h c)

/-- Every diagram has its weak colimits uniquely determined up to strong isomorphism. -/
def HasStrongUniqueColimits (F : FlaggedCat) : Prop :=
  ∀ (J : SmallCat) (D : Functor J F.C) (a b : F.G.toCat.Obj),
    IsWeakColimit F D a → IsWeakColimit F D b → StrongIso F a b

/-- A predicate on objects of `G` that depends only on weak isomorphism class. -/
def IsWeakIsoInvariant (F : FlaggedCat) (P : F.G.toCat.Obj → Prop) : Prop :=
  ∀ a b : F.G.toCat.Obj, WeakIso F a b → (P a ↔ P b)

/-- Morphism of flagged categories with compatible groupoid and category functors. -/
structure FlaggedMor (F₁ F₂ : FlaggedCat) where
  onG : Functor F₁.G.toCat F₂.G.toCat
  onC : Functor F₁.C F₂.C
  comm_obj : ∀ a : F₁.G.toCat.Obj, onC.obj (F₁.flag.obj a) = F₂.flag.obj (onG.obj a)
  comm_map : ∀ {a b : F₁.G.toCat.Obj} (u : F₁.G.toCat.Hom a b),
    Eq.rec (motive := fun x _ => F₂.C.Hom x (F₂.flag.obj (onG.obj b)))
      (Eq.rec (motive := fun y _ => F₂.C.Hom (onC.obj (F₁.flag.obj a)) y)
        (onC.map (F₁.flag.map u)) (comm_obj b))
      (comm_obj a) = F₂.flag.map (onG.map u)

/-- A Dwyer-Kan equivalence of flagged categories: fully faithful and essentially surjective on `C`. -/
def IsDKEquiv {F₁ F₂ : FlaggedCat} (M : FlaggedMor F₁ F₂) : Prop :=
  IsEssSurj M.onC ∧ ∀ x y : F₁.C.Obj, IsBijective (M.onC.map (x := x) (y := y))

/-- The empty small category. -/
def emptyCat : SmallCat where
  Obj := Empty
  Hom := fun _ _ => Empty
  id := fun x => Empty.elim x
  comp := fun {_ _ _} _ f => Empty.elim f
  id_comp := fun {_ _} f => Empty.elim f
  comp_id := fun {_ _} f => Empty.elim f
  assoc := fun {_ _ _ _} _ _ f => Empty.elim f

def emptyDiagram (C : SmallCat) : Functor emptyCat C where
  obj := fun x => Empty.elim x
  map := fun {_ _} f => Empty.elim f
  map_id := fun x => Empty.elim x
  map_comp := fun {_ _ _} _ f => Empty.elim f

/-- The discrete groupoid on `Bool`. -/
def boolDiscGroupoid : Groupoid where
  toCat := {
    Obj := Bool
    Hom := fun a b => PLift (a = b)
    id := fun _ => ⟨rfl⟩
    comp := fun h g => ⟨g.down.trans h.down⟩
    id_comp := fun _ => rfl
    comp_id := fun _ => rfl
    assoc := fun _ _ _ => rfl
  }
  inv := fun f => ⟨f.down.symm⟩
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

/-- The terminal small category. -/
def terminalCat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- Non-complete flagged category benchmark: discrete two-point object space over the terminal category. -/
def nonCompleteFlagged : FlaggedCat where
  G := boolDiscGroupoid
  C := terminalCat
  flag := {
    obj := fun _ => ()
    map := fun _ => ()
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  essSurj := fun _ => ⟨false, ⟨{
    toFun := ()
    invFun := ()
    left_inv := rfl
    right_inv := rfl
  }⟩⟩

theorem main :
    (∀ (F : FlaggedCat) (a b : F.G.toCat.Obj),
      Nonempty (RepNatIso F.C (F.flag.obj a) (F.flag.obj b)) → WeakIso F a b) ∧
    (∀ (F : FlaggedCat) (J : SmallCat) (D : Functor J F.C) (a b : F.G.toCat.Obj),
      IsWeakColimit F D a → IsWeakColimit F D b → WeakIso F a b) ∧
    (∀ (F : FlaggedCat),
      HasStrongUniqueColimits F ↔ (∀ a b : F.G.toCat.Obj, WeakIso F a b → StrongIso F a b)) ∧
    (∀ (F : FlaggedCat),
      IsComplete F →
        (∀ a b : F.G.toCat.Obj, StrongIso F a b ↔ WeakIso F a b) ∧
        HasStrongUniqueColimits F) ∧
    (∀ (F : FlaggedCat) (P : F.G.toCat.Obj → Prop),
      IsWeakIsoInvariant F P →
      (∀ a b : F.G.toCat.Obj, P a → P b → StrongIso F a b) →
      ∀ a b : F.G.toCat.Obj, P a → WeakIso F a b → StrongIso F a b) ∧
    (∀ (F : FlaggedCat),
      ∃ (Fhat : FlaggedCat) (M : FlaggedMor F Fhat),
        IsComplete Fhat ∧ IsDKEquiv M ∧
        (∀ a b : Fhat.G.toCat.Obj, StrongIso Fhat a b ↔ WeakIso Fhat a b) ∧
        HasStrongUniqueColimits Fhat) ∧
    (¬ IsComplete nonCompleteFlagged ∧
     ¬ HasStrongUniqueColimits nonCompleteFlagged ∧
     IsWeakColimit nonCompleteFlagged (emptyDiagram terminalCat) false ∧
     IsWeakColimit nonCompleteFlagged (emptyDiagram terminalCat) true ∧
     WeakIso nonCompleteFlagged false true ∧
     ¬ StrongIso nonCompleteFlagged false true) := by
  sorry

end OMA.S_mo_496014
