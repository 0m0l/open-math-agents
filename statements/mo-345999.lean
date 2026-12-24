import Mathlib.Logic.Equiv.Defs

/-!
# Well-Pointed Bicategories (mo-345999)

In 1-category theory, a category with a terminal object `1` is well-pointed if `1` is a
separator, equivalently if the global-elements functor `Hom(1, -) : C -> Set` is faithful.

For a weak bicategory `B` equipped with a biterminal object `1` (meaning `B(b, 1)` is
equivalent to the terminal category for every object `b`), the global points of an object `x`
form the hom-category `pt(x) := B(1, x)`, and horizontal composition induces for every pair
of objects `x, y` a points-action functor
`Phi_{x,y} : B(x, y) -> Cat(pt(x), pt(y))`
sending a 1-cell `f : x -> y` to post-composition `f o (-)` and a 2-cell `alpha : f => g`
to right-whiskering `(alpha * id_p)_{p : 1 -> x}`.

This formalization captures the canonical bicategorical hierarchy of well-pointedness
(following Hazratpour, Definition 1.5.8 and Proposition 1.5.7):
1. Local faithfulness (2-cell well-pointedness): `Phi_{x,y}` is faithful for all `x, y`,
   characterized equivalently by right-whiskering with global points `p : 1 -> x`.
2. Strong well-pointedness (local full faithfulness): `Phi_{x,y}` is full and faithful for
   all `x, y`, which implies local faithfulness, local conservativity (reflection of 2-isos),
   and 1-cell well-pointedness (reflection of 1-cell isomorphism).
3. Exact 1-categorical reduction: on the locally discrete bicategory `Disc(C)` of any
   1-category `C` with a terminal object, local faithfulness always holds, while both
   1-cell well-pointedness and strong well-pointedness reduce equivalently to classical
   1-categorical well-pointedness of `C`.
4. Non-degenerate witnesses:
   - The 2-category `Cat` of small categories is strongly well-pointed.
   - There exists a bicategory with a biterminal object that is locally faithful and locally
     conservative, yet neither 1-cell well-pointed nor strongly well-pointed.
   - There exists a bicategory with a biterminal object that fails even local faithfulness.
-/

namespace OMA.S_mo_345999

universe u v w u' v' u'' v''

/-- A category with objects in `Type u` and morphisms in `Type v`. -/
structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom y z → Hom x y → Hom x z
  id_left : {x y : Obj} → (f : Hom x y) → comp (id y) f = f
  id_right : {x y : Obj} → (f : Hom x y) → comp f (id x) = f
  assoc : {w x y z : Obj} → (h : Hom y z) → (g : Hom x y) → (f : Hom w x) →
    comp (comp h g) f = comp h (comp g f)

/-- A functor between categories. -/
structure CatFunctor (C : SmallCat.{u, v}) (D : SmallCat.{u', v'}) where
  obj : C.Obj → D.Obj
  map : {x y : C.Obj} → C.Hom x y → D.Hom (obj x) (obj y)
  map_id : (x : C.Obj) → map (C.id x) = D.id (obj x)
  map_comp : {x y z : C.Obj} → (g : C.Hom y z) → (f : C.Hom x y) →
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor. -/
def CatFunctor.id (C : SmallCat.{u, v}) : CatFunctor C C where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors. -/
def CatFunctor.comp {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}} {E : SmallCat.{u'', v''}}
    (G : CatFunctor D E) (F : CatFunctor C D) : CatFunctor C E where
  obj := fun x => G.obj (F.obj x)
  map := fun f => G.map (F.map f)
  map_id := fun x => by
    rw [F.map_id, G.map_id]
  map_comp := fun g f => by
    rw [F.map_comp, G.map_comp]

/-- A natural transformation between parallel functors. -/
structure NatTrans {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    (F G : CatFunctor C D) where
  app : (x : C.Obj) → D.Hom (F.obj x) (G.obj x)
  naturality : {x y : C.Obj} → (f : C.Hom x y) →
    D.comp (G.map f) (app x) = D.comp (app y) (F.map f)

/-- Identity natural transformation. -/
def NatTrans.id {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    (F : CatFunctor C D) : NatTrans F F where
  app := fun x => D.id (F.obj x)
  naturality := fun f => by
    rw [D.id_right, D.id_left]

/-- Vertical composition of natural transformations. -/
def NatTrans.vcomp {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    {F G H : CatFunctor C D} (β : NatTrans G H) (α : NatTrans F G) : NatTrans F H where
  app := fun x => D.comp (β.app x) (α.app x)
  naturality := fun f => by
    rw [← D.assoc, β.naturality f, D.assoc, α.naturality f, ← D.assoc]

/-- Natural isomorphism between parallel functors. -/
structure NatIso {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    (F G : CatFunctor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  inv_hom_id : ∀ x, D.comp (inv.app x) (hom.app x) = D.id (F.obj x)
  hom_inv_id : ∀ x, D.comp (hom.app x) (inv.app x) = D.id (G.obj x)

/-- Equivalence of categories. -/
structure CatEquiv (C : SmallCat.{u, v}) (D : SmallCat.{u', v'}) where
  toFun : CatFunctor C D
  invFun : CatFunctor D C
  unitIso : NatIso (CatFunctor.id C) (CatFunctor.comp invFun toFun)
  counitIso : NatIso (CatFunctor.comp toFun invFun) (CatFunctor.id D)

/-- The terminal category with one object and one morphism. -/
def TerminalCat : SmallCat.{0, 0} where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_left := fun _ => rfl
  id_right := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The functor category `Cat(C, D)`. -/
def FunctorCat (C : SmallCat.{u, v}) (D : SmallCat.{u', v'}) :
    SmallCat.{max u v u' v', max u v'} where
  Obj := CatFunctor C D
  Hom := NatTrans
  id := NatTrans.id
  comp := NatTrans.vcomp
  id_left := fun α => by
    cases α with
    | mk app nat =>
      simp only [NatTrans.vcomp, NatTrans.id]
      congr
      funext x
      exact D.id_left (app x)
  id_right := fun α => by
    cases α with
    | mk app nat =>
      simp only [NatTrans.vcomp, NatTrans.id]
      congr
      funext x
      exact D.id_right (app x)
  assoc := fun γ β α => by
    cases γ; cases β; cases α
    simp only [NatTrans.vcomp]
    congr
    funext x
    exact D.assoc _ _ _

/-- A functor is faithful if it is injective on every hom-set. -/
def CatFunctor.IsFaithful {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    (F : CatFunctor C D) : Prop :=
  ∀ {x y : C.Obj} (f g : C.Hom x y), F.map f = F.map g → f = g

/-- A functor is full if it is surjective on every hom-set. -/
def CatFunctor.IsFull {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    (F : CatFunctor C D) : Prop :=
  ∀ {x y : C.Obj} (h : D.Hom (F.obj x) (F.obj y)), ∃ f : C.Hom x y, F.map f = h

/-- A 2-isomorphism between parallel 1-cells in a bicategory, defined over raw vertical data. -/
structure TwoIsoData {Hom : Type v} (TwoCell : Hom → Hom → Type w)
    (id2 : (f : Hom) → TwoCell f f)
    (vcomp : {f g h : Hom} → TwoCell g h → TwoCell f g → TwoCell f h)
    (f g : Hom) where
  hom : TwoCell f g
  inv : TwoCell g f
  inv_hom_id : vcomp inv hom = id2 f
  hom_inv_id : vcomp hom inv = id2 g

/-- A weak bicategory in the sense of Benabou, with explicit associator, left/right unitors,
naturality, interchange law, pentagon axiom, and triangle axiom. -/
structure Bicat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  TwoCell : {a b : Obj} → Hom a b → Hom a b → Type w
  id2 : {a b : Obj} → (f : Hom a b) → TwoCell f f
  vcomp : {a b : Obj} → {f g h : Hom a b} → TwoCell g h → TwoCell f g → TwoCell f h
  vcomp_id_left : {a b : Obj} → {f g : Hom a b} → (α : TwoCell f g) →
    vcomp (id2 g) α = α
  vcomp_id_right : {a b : Obj} → {f g : Hom a b} → (α : TwoCell f g) →
    vcomp α (id2 f) = α
  vcomp_assoc : {a b : Obj} → {f g h k : Hom a b} →
    (γ : TwoCell h k) → (β : TwoCell g h) → (α : TwoCell f g) →
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  id1 : (a : Obj) → Hom a a
  hcomp : {a b c : Obj} → Hom b c → Hom a b → Hom a c
  hcomp2 : {a b c : Obj} → {g g' : Hom b c} → {f f' : Hom a b} →
    TwoCell g g' → TwoCell f f' → TwoCell (hcomp g f) (hcomp g' f')
  hcomp2_id : {a b c : Obj} → (g : Hom b c) → (f : Hom a b) →
    hcomp2 (id2 g) (id2 f) = id2 (hcomp g f)
  interchange : {a b c : Obj} → {g g' g'' : Hom b c} → {f f' f'' : Hom a b} →
    (β₂ : TwoCell g' g'') → (β₁ : TwoCell g g') →
    (α₂ : TwoCell f' f'') → (α₁ : TwoCell f f') →
    hcomp2 (vcomp β₂ β₁) (vcomp α₂ α₁) = vcomp (hcomp2 β₂ α₂) (hcomp2 β₁ α₁)
  assocIso : {a b c d : Obj} → (h : Hom c d) → (g : Hom b c) → (f : Hom a b) →
    TwoIsoData TwoCell id2 vcomp (hcomp (hcomp h g) f) (hcomp h (hcomp g f))
  assoc_nat : {a b c d : Obj} → {h h' : Hom c d} → {g g' : Hom b c} → {f f' : Hom a b} →
    (γ : TwoCell h h') → (β : TwoCell g g') → (α : TwoCell f f') →
    vcomp (hcomp2 γ (hcomp2 β α)) (assocIso h g f).hom =
      vcomp (assocIso h' g' f').hom (hcomp2 (hcomp2 γ β) α)
  leftUnitor : {a b : Obj} → (f : Hom a b) →
    TwoIsoData TwoCell id2 vcomp (hcomp (id1 b) f) f
  leftUnitor_nat : {a b : Obj} → {f f' : Hom a b} → (α : TwoCell f f') →
    vcomp α (leftUnitor f).hom = vcomp (leftUnitor f').hom (hcomp2 (id2 (id1 b)) α)
  rightUnitor : {a b : Obj} → (f : Hom a b) →
    TwoIsoData TwoCell id2 vcomp (hcomp f (id1 a)) f
  rightUnitor_nat : {a b : Obj} → {f f' : Hom a b} → (α : TwoCell f f') →
    vcomp α (rightUnitor f).hom = vcomp (rightUnitor f').hom (hcomp2 α (id2 (id1 a)))
  pentagon : {a b c d e : Obj} →
    (k : Hom d e) → (h : Hom c d) → (g : Hom b c) → (f : Hom a b) →
    vcomp (assocIso k h (hcomp g f)).hom (assocIso (hcomp k h) g f).hom =
      vcomp (hcomp2 (id2 k) (assocIso h g f).hom)
        (vcomp (assocIso k (hcomp h g) f).hom (hcomp2 (assocIso k h g).hom (id2 f)))
  triangle : {a b c : Obj} → (g : Hom b c) → (f : Hom a b) →
    vcomp (hcomp2 (id2 g) (leftUnitor f).hom) (assocIso g (id1 b) f).hom =
      hcomp2 (rightUnitor g).hom (id2 f)

/-- A 2-isomorphism between parallel 1-cells in `B`. -/
abbrev TwoIso (B : Bicat.{u, v, w}) {a b : B.Obj} (f g : B.Hom a b) :=
  TwoIsoData B.TwoCell B.id2 B.vcomp f g

/-- A 2-cell is invertible if it admits a two-sided vertical inverse. -/
def IsTwoIso (B : Bicat.{u, v, w}) {a b : B.Obj} {f g : B.Hom a b}
    (α : B.TwoCell f g) : Prop :=
  ∃ β : B.TwoCell g f, B.vcomp β α = B.id2 f ∧ B.vcomp α β = B.id2 g

/-- The hom-category `B(a, b)` of a bicategory `B`. -/
def HomCat (B : Bicat.{u, v, w}) (a b : B.Obj) : SmallCat.{v, w} where
  Obj := B.Hom a b
  Hom := B.TwoCell
  id := B.id2
  comp := B.vcomp
  id_left := B.vcomp_id_left
  id_right := B.vcomp_id_right
  assoc := B.vcomp_assoc

/-- A biterminal object `1` in a bicategory `B`: for every object `b`, the hom-category
`B(b, 1)` is equivalent to the terminal category. -/
structure Biterminal (B : Bicat.{u, v, w}) where
  term : B.Obj
  equivTerminal : (b : B.Obj) → CatEquiv (HomCat B b term) TerminalCat

/-- The category of global points `pt_B(x) := B(1, x)`. -/
def PointsCat (B : Bicat.{u, v, w}) (t : Biterminal B) (x : B.Obj) : SmallCat.{v, w} :=
  HomCat B t.term x

/-- Post-composition by a 1-cell `f : x -> y` on global points `pt_B(x) -> pt_B(y)`. -/
def postCompPoints (B : Bicat.{u, v, w}) (t : Biterminal B) {x y : B.Obj}
    (f : B.Hom x y) : CatFunctor (PointsCat B t x) (PointsCat B t y) where
  obj := fun p => B.hcomp f p
  map := fun θ => B.hcomp2 (B.id2 f) θ
  map_id := fun p => B.hcomp2_id f p
  map_comp := fun θ₂ θ₁ => by
    change B.hcomp2 (B.id2 f) (B.vcomp θ₂ θ₁) =
      B.vcomp (B.hcomp2 (B.id2 f) θ₂) (B.hcomp2 (B.id2 f) θ₁)
    rw [← B.interchange (B.id2 f) (B.id2 f) θ₂ θ₁, B.vcomp_id_left]

/-- Right-whiskering a 2-cell `α : f => g` along global points yields a natural
transformation `postCompPoints f => postCompPoints g`. -/
def whiskerPoints (B : Bicat.{u, v, w}) (t : Biterminal B) {x y : B.Obj}
    {f g : B.Hom x y} (α : B.TwoCell f g) :
    NatTrans (postCompPoints B t f) (postCompPoints B t g) where
  app := fun p => B.hcomp2 α (B.id2 p)
  naturality := fun {p q} θ => by
    change B.vcomp (B.hcomp2 (B.id2 g) θ) (B.hcomp2 α (B.id2 p)) =
      B.vcomp (B.hcomp2 α (B.id2 q)) (B.hcomp2 (B.id2 f) θ)
    rw [← B.interchange (B.id2 g) α θ (B.id2 p),
      ← B.interchange α (B.id2 f) (B.id2 q) θ]
    erw [B.vcomp_id_left, B.vcomp_id_right, B.vcomp_id_right, B.vcomp_id_left]

/-- The canonical points-action functor
`Phi_{x,y} : B(x, y) -> Cat(pt_B(x), pt_B(y))`. -/
def pointsActionFunctor (B : Bicat.{u, v, w}) (t : Biterminal B) (x y : B.Obj) :
    CatFunctor (HomCat B x y) (FunctorCat (PointsCat B t x) (PointsCat B t y)) where
  obj := postCompPoints B t
  map := whiskerPoints B t
  map_id := fun f => by
    simp only [whiskerPoints, FunctorCat, NatTrans.id, HomCat]
    congr
    funext p
    exact B.hcomp2_id f p
  map_comp := fun β α => by
    simp only [whiskerPoints, FunctorCat, NatTrans.vcomp, HomCat]
    congr
    funext p
    change B.hcomp2 (B.vcomp β α) (B.id2 p) =
      B.vcomp (B.hcomp2 β (B.id2 p)) (B.hcomp2 α (B.id2 p))
    rw [← B.interchange β α (B.id2 p) (B.id2 p)]
    erw [B.vcomp_id_left]

/-- Locally faithful (2-cell well-pointed, Hazratpour Def. 1.5.8):
`Phi_{x,y}` is faithful for all objects `x, y`. -/
def IsLocallyFaithful (B : Bicat.{u, v, w}) (t : Biterminal B) : Prop :=
  ∀ x y : B.Obj, (pointsActionFunctor B t x y).IsFaithful

/-- Locally conservative: a 2-cell `α : f => g` is invertible whenever `Phi_{x,y}(α)`
is a natural isomorphism in `Cat(pt_B(x), pt_B(y))`. -/
def IsLocallyConservative (B : Bicat.{u, v, w}) (t : Biterminal B) : Prop :=
  ∀ {x y : B.Obj} {f g : B.Hom x y} (α : B.TwoCell f g),
    (∃ η : NatTrans (postCompPoints B t g) (postCompPoints B t f),
      NatTrans.vcomp η (whiskerPoints B t α) = NatTrans.id (postCompPoints B t f) ∧
      NatTrans.vcomp (whiskerPoints B t α) η = NatTrans.id (postCompPoints B t g)) →
    IsTwoIso B α

/-- 1-cell well-pointed: parallel 1-cells with naturally isomorphic point-actions are
2-isomorphic in `B`. -/
def IsOneCellWellPointed (B : Bicat.{u, v, w}) (t : Biterminal B) : Prop :=
  ∀ {x y : B.Obj} (f g : B.Hom x y),
    Nonempty (NatIso (postCompPoints B t f) (postCompPoints B t g)) →
      Nonempty (TwoIso B f g)

/-- Strongly well-pointed (locally fully faithful): `Phi_{x,y}` is full and faithful for
all objects `x, y`. -/
def IsStronglyWellPointed (B : Bicat.{u, v, w}) (t : Biterminal B) : Prop :=
  ∀ x y : B.Obj,
    (pointsActionFunctor B t x y).IsFaithful ∧ (pointsActionFunctor B t x y).IsFull

/-- A terminal object in a 1-category `C`. -/
structure HasTerminal (C : SmallCat.{u, v}) where
  term : C.Obj
  toTerm : (x : C.Obj) → C.Hom x term
  toTerm_unique : {x : C.Obj} → (f : C.Hom x term) → f = toTerm x

/-- Classical 1-categorical well-pointedness: the terminal object is a separator. -/
def IsOneCatWellPointed (C : SmallCat.{u, v}) (t : HasTerminal C) : Prop :=
  ∀ {x y : C.Obj} (f g : C.Hom x y),
    (∀ p : C.Hom t.term x, C.comp f p = C.comp g p) → f = g

/-- The locally discrete bicategory `Disc(C)` associated to a 1-category `C`. -/
def DiscBicat (C : SmallCat.{u, v}) : Bicat.{u, v, 0} where
  Obj := C.Obj
  Hom := C.Hom
  TwoCell := fun f g => PLift (f = g)
  id2 := fun _ => ⟨rfl⟩
  vcomp := fun β α => ⟨α.down.trans β.down⟩
  vcomp_id_left := fun ⟨_⟩ => rfl
  vcomp_id_right := fun ⟨_⟩ => rfl
  vcomp_assoc := fun ⟨_⟩ ⟨_⟩ ⟨_⟩ => rfl
  id1 := C.id
  hcomp := C.comp
  hcomp2 := fun β α => ⟨by rw [β.down, α.down]⟩
  hcomp2_id := fun _ _ => rfl
  interchange := fun ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ => rfl
  assocIso := fun h g f =>
    { hom := ⟨C.assoc h g f⟩
      inv := ⟨(C.assoc h g f).symm⟩
      inv_hom_id := rfl
      hom_inv_id := rfl }
  assoc_nat := fun ⟨_⟩ ⟨_⟩ ⟨_⟩ => rfl
  leftUnitor := fun f =>
    { hom := ⟨C.id_left f⟩
      inv := ⟨(C.id_left f).symm⟩
      inv_hom_id := rfl
      hom_inv_id := rfl }
  leftUnitor_nat := fun ⟨_⟩ => rfl
  rightUnitor := fun f =>
    { hom := ⟨C.id_right f⟩
      inv := ⟨(C.id_right f).symm⟩
      inv_hom_id := rfl
      hom_inv_id := rfl }
  rightUnitor_nat := fun ⟨_⟩ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

/-- A terminal object in `C` induces a biterminal object in `Disc(C)`. -/
def DiscBiterminal (C : SmallCat.{u, v}) (t : HasTerminal C) : Biterminal (DiscBicat C) where
  term := t.term
  equivTerminal := fun b =>
    { toFun :=
        { obj := fun _ => PUnit.unit
          map := fun _ => PUnit.unit
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      invFun :=
        { obj := fun _ => t.toTerm b
          map := fun _ => ⟨rfl⟩
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      unitIso :=
        { hom := { app := fun f => ⟨t.toTerm_unique f⟩, naturality := fun _ => rfl }
          inv := { app := fun f => ⟨(t.toTerm_unique f).symm⟩, naturality := fun _ => rfl }
          inv_hom_id := fun _ => rfl
          hom_inv_id := fun _ => rfl }
      counitIso :=
        { hom := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
          inv := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
          inv_hom_id := fun _ => rfl
          hom_inv_id := fun _ => rfl } }

/-- Horizontal composition of natural transformations. -/
def NatTrans.hcomp {C D E : SmallCat.{0, 0}}
    {G G' : CatFunctor D E} {F F' : CatFunctor C D}
    (β : NatTrans G G') (α : NatTrans F F') :
    NatTrans (CatFunctor.comp G F) (CatFunctor.comp G' F') where
  app := fun x => E.comp (β.app (F'.obj x)) (G.map (α.app x))
  naturality := fun {x y} f => by
    change E.comp (G'.map (F'.map f)) (E.comp (β.app (F'.obj x)) (G.map (α.app x))) =
      E.comp (E.comp (β.app (F'.obj y)) (G.map (α.app y))) (G.map (F.map f))
    rw [← E.assoc, β.naturality (F'.map f), E.assoc, ← G.map_comp,
      α.naturality f, G.map_comp, ← E.assoc]

/-- The strict 2-category `Cat` of small categories, functors, and natural transformations. -/
def CatBicat : Bicat.{1, 0, 0} where
  Obj := SmallCat.{0, 0}
  Hom := CatFunctor
  TwoCell := NatTrans
  id2 := NatTrans.id
  vcomp := NatTrans.vcomp
  vcomp_id_left := fun α => by
    cases α with
    | mk app nat =>
      simp only [NatTrans.vcomp, NatTrans.id]
      congr
      funext x
      exact _root_.OMA.S_mo_345999.SmallCat.id_left _ (app x)
  vcomp_id_right := fun α => by
    cases α with
    | mk app nat =>
      simp only [NatTrans.vcomp, NatTrans.id]
      congr
      funext x
      exact _root_.OMA.S_mo_345999.SmallCat.id_right _ (app x)
  vcomp_assoc := fun γ β α => by
    cases γ; cases β; cases α
    simp only [NatTrans.vcomp]
    congr
    funext x
    exact _root_.OMA.S_mo_345999.SmallCat.assoc _ _ _ _
  id1 := CatFunctor.id
  hcomp := CatFunctor.comp
  hcomp2 := NatTrans.hcomp
  hcomp2_id := fun G F => by
    simp only [NatTrans.hcomp, NatTrans.id, CatFunctor.comp]
    congr
    funext x
    rw [G.map_id, _root_.OMA.S_mo_345999.SmallCat.id_left]
  interchange := fun {A B C} {G G' G''} {F F' F''} β₂ β₁ α₂ α₁ => by
    simp only [NatTrans.hcomp, NatTrans.vcomp, CatFunctor.comp]
    congr
    funext x
    rw [G.map_comp, C.assoc, ← C.assoc (β₁.app (F''.obj x)),
      ← β₁.naturality (α₂.app x), C.assoc, ← C.assoc]
  assocIso := fun H G F =>
    { hom :=
        { app := fun x => _root_.OMA.S_mo_345999.SmallCat.id _ (H.obj (G.obj (F.obj x)))
          naturality := fun f => by
            simp only [CatFunctor.comp]
            rw [_root_.OMA.S_mo_345999.SmallCat.id_right, _root_.OMA.S_mo_345999.SmallCat.id_left] }
      inv :=
        { app := fun x => _root_.OMA.S_mo_345999.SmallCat.id _ (H.obj (G.obj (F.obj x)))
          naturality := fun f => by
            simp only [CatFunctor.comp]
            rw [_root_.OMA.S_mo_345999.SmallCat.id_right, _root_.OMA.S_mo_345999.SmallCat.id_left] }
      inv_hom_id := by
        simp only [NatTrans.vcomp, NatTrans.id, CatFunctor.comp]
        congr
        funext x
        exact _root_.OMA.S_mo_345999.SmallCat.id_left _ _
      hom_inv_id := by
        simp only [NatTrans.vcomp, NatTrans.id, CatFunctor.comp]
        congr
        funext x
        exact _root_.OMA.S_mo_345999.SmallCat.id_left _ _ }
  assoc_nat := fun {A B C D} {H H'} {G G'} {F F'} γ β α => by
    simp only [NatTrans.vcomp, NatTrans.hcomp, CatFunctor.comp]
    congr
    funext x
    rw [D.id_right, D.id_left, H.map_comp, D.assoc]
  leftUnitor := fun F =>
    { hom :=
        { app := fun x => _root_.OMA.S_mo_345999.SmallCat.id _ (F.obj x)
          naturality := fun f => by
            simp only [CatFunctor.comp, CatFunctor.id]
            rw [_root_.OMA.S_mo_345999.SmallCat.id_right, _root_.OMA.S_mo_345999.SmallCat.id_left] }
      inv :=
        { app := fun x => _root_.OMA.S_mo_345999.SmallCat.id _ (F.obj x)
          naturality := fun f => by
            simp only [CatFunctor.comp, CatFunctor.id]
            rw [_root_.OMA.S_mo_345999.SmallCat.id_right, _root_.OMA.S_mo_345999.SmallCat.id_left] }
      inv_hom_id := by
        simp only [NatTrans.vcomp, NatTrans.id, CatFunctor.comp, CatFunctor.id]
        congr
        funext x
        exact _root_.OMA.S_mo_345999.SmallCat.id_left _ _
      hom_inv_id := by
        simp only [NatTrans.vcomp, NatTrans.id, CatFunctor.comp, CatFunctor.id]
        congr
        funext x
        exact _root_.OMA.S_mo_345999.SmallCat.id_left _ _ }
  leftUnitor_nat := fun {A B} {F F'} α => by
    simp only [NatTrans.vcomp, NatTrans.hcomp, NatTrans.id, CatFunctor.comp, CatFunctor.id]
    congr
    funext x
    rw [B.id_right, B.id_left, B.id_left]
  rightUnitor := fun F =>
    { hom :=
        { app := fun x => _root_.OMA.S_mo_345999.SmallCat.id _ (F.obj x)
          naturality := fun f => by
            simp only [CatFunctor.comp, CatFunctor.id]
            rw [_root_.OMA.S_mo_345999.SmallCat.id_right, _root_.OMA.S_mo_345999.SmallCat.id_left] }
      inv :=
        { app := fun x => _root_.OMA.S_mo_345999.SmallCat.id _ (F.obj x)
          naturality := fun f => by
            simp only [CatFunctor.comp, CatFunctor.id]
            rw [_root_.OMA.S_mo_345999.SmallCat.id_right, _root_.OMA.S_mo_345999.SmallCat.id_left] }
      inv_hom_id := by
        simp only [NatTrans.vcomp, NatTrans.id, CatFunctor.comp, CatFunctor.id]
        congr
        funext x
        exact _root_.OMA.S_mo_345999.SmallCat.id_left _ _
      hom_inv_id := by
        simp only [NatTrans.vcomp, NatTrans.id, CatFunctor.comp, CatFunctor.id]
        congr
        funext x
        exact _root_.OMA.S_mo_345999.SmallCat.id_left _ _ }
  rightUnitor_nat := fun {A B} {F F'} α => by
    simp only [NatTrans.vcomp, NatTrans.hcomp, NatTrans.id, CatFunctor.comp, CatFunctor.id]
    congr
    funext x
    rw [B.id_right, B.id_left, F.map_id, B.id_right]
  pentagon := fun {A B C D E} K H G F => by
    simp only [NatTrans.vcomp, NatTrans.hcomp, NatTrans.id, CatFunctor.comp]
    congr
    funext x
    rw [E.id_left, G.map_id, H.map_id, K.map_id, E.id_left, E.id_left, E.id_left]
  triangle := fun {A B C} G F => by
    simp only [NatTrans.vcomp, NatTrans.hcomp, NatTrans.id, CatFunctor.comp, CatFunctor.id]
    congr
    funext x
    rw [G.map_id, C.id_left, C.id_right]

/-- Complete characterization of well-pointed bicategories, their structural hierarchy,
exact 1-categorical reduction, positive witness `Cat`, and strict separation witnesses. -/
theorem main :
    -- 1. Whiskering characterization of local faithfulness (Hazratpour Def. 1.5.8)
    (∀ (B : Bicat.{u, v, w}) (t : Biterminal B),
      IsLocallyFaithful B t ↔
        ∀ {x y : B.Obj} {f g : B.Hom x y} (α β : B.TwoCell f g),
          (∀ p : B.Hom t.term x, B.hcomp2 α (B.id2 p) = B.hcomp2 β (B.id2 p)) → α = β) ∧
    -- 2. Strong well-pointedness implies local faithfulness, local conservativity, and 1-cell well-pointedness
    (∀ (B : Bicat.{u, v, w}) (t : Biterminal B),
      IsStronglyWellPointed B t →
        IsLocallyFaithful B t ∧ IsLocallyConservative B t ∧ IsOneCellWellPointed B t) ∧
    -- 3. Exact 1-categorical reduction on locally discrete bicategories
    (∀ (C : SmallCat.{u, v}) (t : HasTerminal C),
      IsLocallyFaithful (DiscBicat C) (DiscBiterminal C t) ∧
      (IsOneCellWellPointed (DiscBicat C) (DiscBiterminal C t) ↔ IsOneCatWellPointed C t) ∧
      (IsStronglyWellPointed (DiscBicat C) (DiscBiterminal C t) ↔ IsOneCatWellPointed C t)) ∧
    -- 4. Canonical positive witness: `Cat` is strongly well-pointed (Hazratpour Prop. 1.5.7)
    (∃ t : Biterminal CatBicat, IsStronglyWellPointed CatBicat t) ∧
    -- 5. Strict separation witness A: locally faithful & conservative, but neither 1-cell nor strongly well-pointed
    (∃ (B : Bicat.{0, 0, 0}) (t : Biterminal B),
      IsLocallyFaithful B t ∧ IsLocallyConservative B t ∧
      ¬ IsOneCellWellPointed B t ∧ ¬ IsStronglyWellPointed B t) ∧
    -- 6. Strict separation witness B: fails even local faithfulness
    (∃ (B : Bicat.{0, 0, 0}) (t : Biterminal B),
      ¬ IsLocallyFaithful B t ∧ ¬ IsStronglyWellPointed B t) := by
  sorry

end OMA.S_mo_345999
