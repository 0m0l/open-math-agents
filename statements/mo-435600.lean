import Mathlib.Logic.Equiv.Defs

/-!
# Embedding category-valued functors into indexed categories

Source: https://mathoverflow.net/questions/435600

For a small category `C`, the strict promotion 2-embedding
`[C, cat]^↑ ↪ [C^↑, Cat]` sends strict functors `C → cat` to `C`-indexed categories
(pseudofunctors `C^↑ → Cat`) with identity unitors and compositors, and strict natural
transformations to pseudonatural transformations with identity coherence isomorphisms.

We formalize and prove four core properties of this 2-embedding:
1. Injectivity on objects (strict functors).
2. Injectivity on 1-cells (strict natural transformations).
3. Preservation of the terminal object (a canonical 2-limit): the constant terminal functor
   promotes to a strictly terminal object in `[C^↑, Cat]` (unique 1-cell and unique 2-cell).
4. Failure of local fullness on 2-cells (concrete negative witness): there exist `C` and a
   strict functor `F : C → cat` whose promoted identity 1-cell admits two distinct
   modifications in `[C^↑, Cat]`.
-/

namespace OMA.S_mo_435600

/-- A small category in diagrammatic composition order (`comp f g` is `f` followed by `g`). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A functor between small categories. -/
structure Functor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- The identity functor on `C`. -/
def idFunctor (C : SmallCat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors (`F` followed by `G`). -/
def functorComp {C D E : SmallCat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => (congrArg G.map (F.map_id X)).trans (G.map_id (F.obj X))
  map_comp := fun f g => (congrArg G.map (F.map_comp f g)).trans (G.map_comp (F.map f) (F.map g))

/-- A natural transformation between parallel functors. -/
structure NatTrans {C D : SmallCat} (F G : Functor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

/-- A natural isomorphism between parallel functors. -/
structure NatIso {C D : SmallCat} (F G : Functor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv : ∀ X : C.Obj, D.comp (hom.app X) (inv.app X) = D.id (F.obj X)
  inv_hom : ∀ X : C.Obj, D.comp (inv.app X) (hom.app X) = D.id (G.obj X)

/-- The identity natural isomorphism on `F`. -/
def idNatIso {C D : SmallCat} (F : Functor C D) : NatIso F F where
  hom := { app := fun X => D.id (F.obj X), naturality := fun f => (D.comp_id _).trans (D.id_comp _).symm }
  inv := { app := fun X => D.id (F.obj X), naturality := fun f => (D.comp_id _).trans (D.id_comp _).symm }
  hom_inv := fun X => D.id_comp (D.id (F.obj X))
  inv_hom := fun X => D.id_comp (D.id (F.obj X))

/-- A strict functor `C → cat`. -/
structure StrictCatFunctor (C : SmallCat) where
  fiber : C.Obj → SmallCat
  reidx : ∀ {x y : C.Obj}, C.Hom x y → Functor (fiber x) (fiber y)
  reidx_id : ∀ x : C.Obj, reidx (C.id x) = idFunctor (fiber x)
  reidx_comp : ∀ {x y z : C.Obj} (f : C.Hom x y) (g : C.Hom y z),
    reidx (C.comp f g) = functorComp (reidx f) (reidx g)

/-- A strict natural transformation in `[C, cat]`. -/
structure StrictNat {C : SmallCat} (F G : StrictCatFunctor C) where
  comp : ∀ x : C.Obj, Functor (F.fiber x) (G.fiber x)
  naturality : ∀ {x y : C.Obj} (f : C.Hom x y),
    functorComp (F.reidx f) (comp y) = functorComp (comp x) (G.reidx f)

/-- The identity strict natural transformation on `F`. -/
def idStrictNat {C : SmallCat} (F : StrictCatFunctor C) : StrictNat F F where
  comp := fun x => idFunctor (F.fiber x)
  naturality := fun {x y} f => by
    cases F.reidx f
    rfl

/-- A `C`-indexed category (pseudofunctor `C^↑ → Cat`). -/
structure IndexedCat (C : SmallCat) where
  fiber : C.Obj → SmallCat
  reidx : ∀ {x y : C.Obj}, C.Hom x y → Functor (fiber x) (fiber y)
  unitor : ∀ x : C.Obj, NatIso (reidx (C.id x)) (idFunctor (fiber x))
  compositor : ∀ {x y z : C.Obj} (f : C.Hom x y) (g : C.Hom y z),
    NatIso (reidx (C.comp f g)) (functorComp (reidx f) (reidx g))

/-- A pseudonatural transformation in `[C^↑, Cat]`. -/
structure PseudoNat {C : SmallCat} (P Q : IndexedCat C) where
  comp : ∀ x : C.Obj, Functor (P.fiber x) (Q.fiber x)
  nat : ∀ {x y : C.Obj} (f : C.Hom x y),
    NatIso (functorComp (P.reidx f) (comp y)) (functorComp (comp x) (Q.reidx f))

/-- A modification (2-cell) between parallel pseudonatural transformations in `[C^↑, Cat]`. -/
structure Modification {C : SmallCat} {P Q : IndexedCat C} (η θ : PseudoNat P Q) where
  app : ∀ x : C.Obj, NatTrans (η.comp x) (θ.comp x)
  compat : ∀ {x y : C.Obj} (f : C.Hom x y) (a : (P.fiber x).Obj),
    (Q.fiber y).comp ((η.nat f).hom.app a) ((Q.reidx f).map ((app x).app a)) =
    (Q.fiber y).comp ((app y).app ((P.reidx f).obj a)) ((θ.nat f).hom.app a)

/-- Promote a strict functor `C → cat` to an indexed category in `[C^↑, Cat]`. -/
def promote {C : SmallCat} (F : StrictCatFunctor C) : IndexedCat C where
  fiber := F.fiber
  reidx := F.reidx
  unitor := fun x => F.reidx_id x ▸ idNatIso (idFunctor (F.fiber x))
  compositor := fun f g => F.reidx_comp f g ▸ idNatIso (functorComp (F.reidx f) (F.reidx g))

/-- Promote a strict natural transformation to a pseudonatural transformation. -/
def promoteNat {C : SmallCat} {F G : StrictCatFunctor C} (η : StrictNat F G) :
    PseudoNat (promote F) (promote G) where
  comp := η.comp
  nat := fun f => η.naturality f ▸ idNatIso (functorComp (η.comp _) (G.reidx f))

/-- The terminal small category with one object and one morphism. -/
def unitCat : SmallCat where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The constant terminal strict functor `C → cat`. -/
def termStrict (C : SmallCat) : StrictCatFunctor C where
  fiber := fun _ => unitCat
  reidx := fun _ => idFunctor unitCat
  reidx_id := fun _ => rfl
  reidx_comp := fun _ _ => rfl

/-- Main theorem for MathOverflow 435600: properties of the promotion 2-embedding
`[C, cat]^↑ ↪ [C^↑, Cat]`. -/
theorem main :
    (∀ (C : SmallCat) (F₁ F₂ : StrictCatFunctor C),
      promote F₁ = promote F₂ → F₁ = F₂) ∧
    (∀ (C : SmallCat) (F G : StrictCatFunctor C) (η₁ η₂ : StrictNat F G),
      promoteNat η₁ = promoteNat η₂ → η₁ = η₂) ∧
    (∀ (C : SmallCat) (P : IndexedCat C),
      (∃! η : PseudoNat P (promote (termStrict C)), True) ∧
      ∀ (η θ : PseudoNat P (promote (termStrict C))), ∃! m : Modification η θ, True) ∧
    (∃ (C : SmallCat) (F : StrictCatFunctor C)
      (m₁ m₂ : Modification (promoteNat (idStrictNat F)) (promoteNat (idStrictNat F))),
      m₁ ≠ m₂) := by
  sorry

end OMA.S_mo_435600
