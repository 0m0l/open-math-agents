import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_474549

universe u

/-- A strict 2-category (a category enriched over small categories). -/
structure Strict2Cat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id1 : (X : Obj) → Hom X X
  comp1 : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id1_comp1 : ∀ {X Y : Obj} (f : Hom X Y), comp1 (id1 Y) f = f
  comp1_id1 : ∀ {X Y : Obj} (f : Hom X Y), comp1 f (id1 X) = f
  comp1_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  Cell : {X Y : Obj} → Hom X Y → Hom X Y → Type u
  id2 : {X Y : Obj} → (f : Hom X Y) → Cell f f
  vcomp : {X Y : Obj} → {f g h : Hom X Y} → Cell g h → Cell f g → Cell f h
  id2_vcomp : ∀ {X Y : Obj} {f g : Hom X Y} (α : Cell f g), vcomp (id2 g) α = α
  vcomp_id2 : ∀ {X Y : Obj} {f g : Hom X Y} (α : Cell f g), vcomp α (id2 f) = α
  vcomp_assoc : ∀ {X Y : Obj} {f g h k : Hom X Y} (γ : Cell h k) (β : Cell g h) (α : Cell f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  hcomp : {X Y Z : Obj} → {g g' : Hom Y Z} → {f f' : Hom X Y} →
    Cell g g' → Cell f f' → Cell (comp1 g f) (comp1 g' f')
  hcomp_id2 : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y),
    hcomp (id2 g) (id2 f) = id2 (comp1 g f)
  interchange : ∀ {X Y Z : Obj} {g g' g'' : Hom Y Z} {f f' f'' : Hom X Y}
    (β' : Cell g' g'') (β : Cell g g') (α' : Cell f' f'') (α : Cell f f'),
    vcomp (hcomp β' α') (hcomp β α) = hcomp (vcomp β' β) (vcomp α' α)
  id1_hcomp : ∀ {X Y : Obj} {f f' : Hom X Y} (α : Cell f f'),
    HEq (hcomp (id2 (id1 Y)) α) α
  hcomp_id1 : ∀ {X Y : Obj} {f f' : Hom X Y} (α : Cell f f'),
    HEq (hcomp α (id2 (id1 X))) α
  hcomp_assoc : ∀ {W X Y Z : Obj} {h h' : Hom Y Z} {g g' : Hom X Y} {f f' : Hom W X}
    (γ : Cell h h') (β : Cell g g') (α : Cell f f'),
    HEq (hcomp (hcomp γ β) α) (hcomp γ (hcomp β α))

/-- A strict 2-functor between strict 2-categories. -/
structure Strict2Functor (C D : Strict2Cat.{u}) where
  obj : C.Obj → D.Obj
  map1 : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map1_id : ∀ X : C.Obj, map1 (C.id1 X) = D.id1 (obj X)
  map1_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map1 (C.comp1 g f) = D.comp1 (map1 g) (map1 f)
  map2 : {X Y : C.Obj} → {f g : C.Hom X Y} → C.Cell f g → D.Cell (map1 f) (map1 g)
  map2_id : ∀ {X Y : C.Obj} (f : C.Hom X Y), map2 (C.id2 f) = D.id2 (map1 f)
  map2_vcomp : ∀ {X Y : C.Obj} {f g h : C.Hom X Y} (β : C.Cell g h) (α : C.Cell f g),
    map2 (C.vcomp β α) = D.vcomp (map2 β) (map2 α)
  map2_hcomp : ∀ {X Y Z : C.Obj} {g g' : C.Hom Y Z} {f f' : C.Hom X Y}
    (β : C.Cell g g') (α : C.Cell f f'),
    HEq (map2 (C.hcomp β α)) (D.hcomp (map2 β) (map2 α))

/-- Composition of strict 2-functors. -/
def Strict2Functor.comp {C D E : Strict2Cat.{u}}
    (G : Strict2Functor D E) (F : Strict2Functor C D) : Strict2Functor C E where
  obj := fun X => G.obj (F.obj X)
  map1 := fun f => G.map1 (F.map1 f)
  map1_id := fun X => by rw [F.map1_id, G.map1_id]
  map1_comp := fun g f => by rw [F.map1_comp, G.map1_comp]
  map2 := fun α => G.map2 (F.map2 α)
  map2_id := fun f => by rw [F.map2_id, G.map2_id]
  map2_vcomp := fun β α => by rw [F.map2_vcomp, G.map2_vcomp]
  map2_hcomp := fun {X Y Z g g' f f'} β α => by
    have h1 := F.map2_hcomp β α
    have h2 := G.map2_hcomp (F.map2 β) (F.map2 α)
    have hmap : ∀ {u1 u2 v1 v2 : D.Hom (F.obj X) (F.obj Z)}
        (hu : u1 = u2) (hv : v1 = v2) (γ1 : D.Cell u1 v1) (γ2 : D.Cell u2 v2),
        HEq γ1 γ2 → HEq (G.map2 γ1) (G.map2 γ2) := by
      intro u1 u2 v1 v2 hu hv γ1 γ2 hγ
      subst hu; subst hv; cases eq_of_heq hγ; rfl
    exact (hmap (F.map1_comp g f) (F.map1_comp g' f') _ _ h1).trans h2

/-- A strict 2-natural transformation (1-cell in the strict internal hom). -/
structure Strict2NatTrans {A B : Strict2Cat.{u}} (F G : Strict2Functor A B) where
  app : (a : A.Obj) → B.Hom (F.obj a) (G.obj a)
  nat1 : ∀ {a a' : A.Obj} (u : A.Hom a a'),
    B.comp1 (app a') (F.map1 u) = B.comp1 (G.map1 u) (app a)
  nat2 : ∀ {a a' : A.Obj} {u u' : A.Hom a a'} (φ : A.Cell u u'),
    HEq (B.hcomp (B.id2 (app a')) (F.map2 φ)) (B.hcomp (G.map2 φ) (B.id2 (app a)))

/-- A modification between strict 2-natural transformations (2-cell in the strict internal hom). -/
structure Modification {A B : Strict2Cat.{u}} {F G : Strict2Functor A B}
    (α β : Strict2NatTrans F G) where
  comp : (a : A.Obj) → B.Cell (α.app a) (β.app a)
  mod_nat : ∀ {a a' : A.Obj} (u : A.Hom a a'),
    HEq (B.hcomp (comp a') (B.id2 (F.map1 u))) (B.hcomp (B.id2 (G.map1 u)) (comp a))

/-- A strict 2-isomorphism between strict 2-categories. -/
structure Strict2CatIso (C D : Strict2Cat.{u}) where
  toFun : Strict2Functor C D
  invFun : Strict2Functor D C
  left_inv_obj : ∀ X : C.Obj, invFun.obj (toFun.obj X) = X
  right_inv_obj : ∀ Y : D.Obj, toFun.obj (invFun.obj Y) = Y
  left_inv_map1 : ∀ {X Y : C.Obj} (f : C.Hom X Y), HEq (invFun.map1 (toFun.map1 f)) f
  right_inv_map1 : ∀ {X Y : D.Obj} (g : D.Hom X Y), HEq (toFun.map1 (invFun.map1 g)) g
  left_inv_map2 : ∀ {X Y : C.Obj} {f f' : C.Hom X Y} (α : C.Cell f f'),
    HEq (invFun.map2 (toFun.map2 α)) α
  right_inv_map2 : ∀ {X Y : D.Obj} {g g' : D.Hom X Y} (β : D.Cell g g'),
    HEq (toFun.map2 (invFun.map2 β)) β

/-- Specification of the strict internal hom 2-category [A, B]:
    0-cells are strict 2-functors, 1-cells are strict 2-natural transformations,
    and 2-cells are modifications, with pointwise identities and compositions. -/
structure IsInternalHom2Cat (A B H : Strict2Cat.{u}) where
  e0 : H.Obj ≃ Strict2Functor A B
  e1 : ∀ {x y : H.Obj}, H.Hom x y ≃ Strict2NatTrans (e0 x) (e0 y)
  e2 : ∀ {x y : H.Obj} {p q : H.Hom x y}, H.Cell p q ≃ Modification (e1 p) (e1 q)
  e1_id : ∀ (x : H.Obj) (a : A.Obj), (e1 (H.id1 x)).app a = B.id1 ((e0 x).obj a)
  e1_comp : ∀ {x y z : H.Obj} (q : H.Hom y z) (p : H.Hom x y) (a : A.Obj),
    (e1 (H.comp1 q p)).app a = B.comp1 ((e1 q).app a) ((e1 p).app a)
  e2_id : ∀ {x y : H.Obj} (p : H.Hom x y) (a : A.Obj),
    (e2 (H.id2 p)).comp a = B.id2 ((e1 p).app a)
  e2_vcomp : ∀ {x y : H.Obj} {p q r : H.Hom x y} (η : H.Cell q r) (ξ : H.Cell p q) (a : A.Obj),
    (e2 (H.vcomp η ξ)).comp a = B.vcomp ((e2 η).comp a) ((e2 ξ).comp a)
  e2_hcomp : ∀ {x y z : H.Obj} {q q' : H.Hom y z} {p p' : H.Hom x y}
    (η : H.Cell q q') (ξ : H.Cell p p') (a : A.Obj),
    HEq ((e2 (H.hcomp η ξ)).comp a) (B.hcomp ((e2 η).comp a) ((e2 ξ).comp a))

/-- Cartesian product of strict 2-categories. -/
def Prod2Cat (C A : Strict2Cat.{u}) : Strict2Cat.{u} where
  Obj := C.Obj × A.Obj
  Hom := fun X Y => C.Hom X.1 Y.1 × A.Hom X.2 Y.2
  id1 := fun X => (C.id1 X.1, A.id1 X.2)
  comp1 := fun g f => (C.comp1 g.1 f.1, A.comp1 g.2 f.2)
  id1_comp1 := fun f => Prod.ext (C.id1_comp1 f.1) (A.id1_comp1 f.2)
  comp1_id1 := fun f => Prod.ext (C.comp1_id1 f.1) (A.comp1_id1 f.2)
  comp1_assoc := fun h g f => Prod.ext (C.comp1_assoc h.1 g.1 f.1) (A.comp1_assoc h.2 g.2 f.2)
  Cell := fun f g => C.Cell f.1 g.1 × A.Cell f.2 g.2
  id2 := fun f => (C.id2 f.1, A.id2 f.2)
  vcomp := fun β α => (C.vcomp β.1 α.1, A.vcomp β.2 α.2)
  id2_vcomp := fun α => Prod.ext (C.id2_vcomp α.1) (A.id2_vcomp α.2)
  vcomp_id2 := fun α => Prod.ext (C.vcomp_id2 α.1) (A.vcomp_id2 α.2)
  vcomp_assoc := fun γ β α => Prod.ext (C.vcomp_assoc γ.1 β.1 α.1) (A.vcomp_assoc γ.2 β.2 α.2)
  hcomp := fun β α => (C.hcomp β.1 α.1, A.hcomp β.2 α.2)
  hcomp_id2 := fun g f => Prod.ext (C.hcomp_id2 g.1 f.1) (A.hcomp_id2 g.2 f.2)
  interchange := fun β' β α' α =>
    Prod.ext (C.interchange β'.1 β.1 α'.1 α.1) (A.interchange β'.2 β.2 α'.2 α.2)
  id1_hcomp := fun {X Y f f'} α => by
    have h1 := C.id1_hcomp α.1
    have h2 := A.id1_hcomp α.2
    have hprod : ∀ {X1 X2 : Type u} {Y1 Y2 : Type u} (hX : X1 = X2) (hY : Y1 = Y2)
        (x1 : X1) (x2 : X2) (y1 : Y1) (y2 : Y2), HEq x1 x2 → HEq y1 y2 → HEq (x1, y1) (x2, y2) := by
      intro X1 X2 Y1 Y2 hX hY x1 x2 y1 y2 hx hy
      subst hX; subst hY; cases eq_of_heq hx; cases eq_of_heq hy; rfl
    exact hprod (congrArg₂ C.Cell (C.id1_comp1 f.1) (C.id1_comp1 f'.1))
      (congrArg₂ A.Cell (A.id1_comp1 f.2) (A.id1_comp1 f'.2)) _ _ _ _ h1 h2
  hcomp_id1 := fun {X Y f f'} α => by
    have h1 := C.hcomp_id1 α.1
    have h2 := A.hcomp_id1 α.2
    have hprod : ∀ {X1 X2 : Type u} {Y1 Y2 : Type u} (hX : X1 = X2) (hY : Y1 = Y2)
        (x1 : X1) (x2 : X2) (y1 : Y1) (y2 : Y2), HEq x1 x2 → HEq y1 y2 → HEq (x1, y1) (x2, y2) := by
      intro X1 X2 Y1 Y2 hX hY x1 x2 y1 y2 hx hy
      subst hX; subst hY; cases eq_of_heq hx; cases eq_of_heq hy; rfl
    exact hprod (congrArg₂ C.Cell (C.comp1_id1 f.1) (C.comp1_id1 f'.1))
      (congrArg₂ A.Cell (A.comp1_id1 f.2) (A.comp1_id1 f'.2)) _ _ _ _ h1 h2
  hcomp_assoc := fun {W X Y Z h h' g g' f f'} γ β α => by
    have h1 := C.hcomp_assoc γ.1 β.1 α.1
    have h2 := A.hcomp_assoc γ.2 β.2 α.2
    have hprod : ∀ {X1 X2 : Type u} {Y1 Y2 : Type u} (hX : X1 = X2) (hY : Y1 = Y2)
        (x1 : X1) (x2 : X2) (y1 : Y1) (y2 : Y2), HEq x1 x2 → HEq y1 y2 → HEq (x1, y1) (x2, y2) := by
      intro X1 X2 Y1 Y2 hX hY x1 x2 y1 y2 hx hy
      subst hX; subst hY; cases eq_of_heq hx; cases eq_of_heq hy; rfl
    exact hprod (congrArg₂ C.Cell (C.comp1_assoc h.1 g.1 f.1) (C.comp1_assoc h'.1 g'.1 f'.1))
      (congrArg₂ A.Cell (A.comp1_assoc h.2 g.2 f.2) (A.comp1_assoc h'.2 g'.2 f'.2)) _ _ _ _ h1 h2

/-- Functorial action (G × id_A) : Prod2Cat C' A → Prod2Cat C A. -/
def Prod2Cat.mapLeft {C' C A : Strict2Cat.{u}} (G : Strict2Functor C' C) :
    Strict2Functor (Prod2Cat C' A) (Prod2Cat C A) where
  obj := fun X => (G.obj X.1, X.2)
  map1 := fun f => (G.map1 f.1, f.2)
  map1_id := fun X => Prod.ext (G.map1_id X.1) rfl
  map1_comp := fun g f => Prod.ext (G.map1_comp g.1 f.1) rfl
  map2 := fun α => (G.map2 α.1, α.2)
  map2_id := fun f => Prod.ext (G.map2_id f.1) rfl
  map2_vcomp := fun β α => Prod.ext (G.map2_vcomp β.1 α.1) rfl
  map2_hcomp := fun {X Y Z g g' f f'} β α => by
    have h1 := G.map2_hcomp β.1 α.1
    have hprod : ∀ {X1 X2 : Type u} {Y1 : Type u} (hX : X1 = X2)
        (x1 : X1) (x2 : X2) (y : Y1), HEq x1 x2 → HEq (x1, y) (x2, y) := by
      intro X1 X2 Y1 hX x1 x2 y hx
      subst hX; cases eq_of_heq hx; rfl
    exact hprod (congrArg₂ C.Cell (G.map1_comp g.1 f.1) (G.map1_comp g'.1 f'.1)) _ _ _ h1

/-- A strictly bilinear 2-functor (the 2-categorical analogue of a bilinear map of abelian groups):
    strict 2-functors in each variable agreeing on objects and satisfying the 3 strict interchange
    relations (corresponding to the pushout/quotient presentation of C × A). -/
structure Bilinear2Functor (C A B : Strict2Cat.{u}) where
  obj : C.Obj → A.Obj → B.Obj
  map1L : ∀ (a : A.Obj) {c c' : C.Obj}, C.Hom c c' → B.Hom (obj c a) (obj c' a)
  map1L_id : ∀ (a : A.Obj) (c : C.Obj), map1L a (C.id1 c) = B.id1 (obj c a)
  map1L_comp : ∀ (a : A.Obj) {c0 c1 c2 : C.Obj} (g : C.Hom c1 c2) (f : C.Hom c0 c1),
    map1L a (C.comp1 g f) = B.comp1 (map1L a g) (map1L a f)
  map2L : ∀ (a : A.Obj) {c c' : C.Obj} {f f' : C.Hom c c'}, C.Cell f f' →
    B.Cell (map1L a f) (map1L a f')
  map2L_id : ∀ (a : A.Obj) {c c' : C.Obj} (f : C.Hom c c'), map2L a (C.id2 f) = B.id2 (map1L a f)
  map2L_vcomp : ∀ (a : A.Obj) {c c' : C.Obj} {f g h : C.Hom c c'} (β : C.Cell g h) (α : C.Cell f g),
    map2L a (C.vcomp β α) = B.vcomp (map2L a β) (map2L a α)
  map2L_hcomp : ∀ (a : A.Obj) {c0 c1 c2 : C.Obj} {g g' : C.Hom c1 c2} {f f' : C.Hom c0 c1}
    (β : C.Cell g g') (α : C.Cell f f'),
    HEq (map2L a (C.hcomp β α)) (B.hcomp (map2L a β) (map2L a α))
  map1R : ∀ (c : C.Obj) {a a' : A.Obj}, A.Hom a a' → B.Hom (obj c a) (obj c a')
  map1R_id : ∀ (c : C.Obj) (a : A.Obj), map1R c (A.id1 a) = B.id1 (obj c a)
  map1R_comp : ∀ (c : C.Obj) {a0 a1 a2 : A.Obj} (v : A.Hom a1 a2) (u : A.Hom a0 a1),
    map1R c (A.comp1 v u) = B.comp1 (map1R c v) (map1R c u)
  map2R : ∀ (c : C.Obj) {a a' : A.Obj} {u u' : A.Hom a a'}, A.Cell u u' →
    B.Cell (map1R c u) (map1R c u')
  map2R_id : ∀ (c : C.Obj) {a a' : A.Obj} (u : A.Hom a a'), map2R c (A.id2 u) = B.id2 (map1R c u)
  map2R_vcomp : ∀ (c : C.Obj) {a a' : A.Obj} {u v w : A.Hom a a'} (ψ : A.Cell v w) (φ : A.Cell u v),
    map2R c (A.vcomp ψ φ) = B.vcomp (map2R c ψ) (map2R c φ)
  map2R_hcomp : ∀ (c : C.Obj) {a0 a1 a2 : A.Obj} {v v' : A.Hom a1 a2} {u u' : A.Hom a0 a1}
    (ψ : A.Cell v v') (φ : A.Cell u u'),
    HEq (map2R c (A.hcomp ψ φ)) (B.hcomp (map2R c ψ) (map2R c φ))
  interchange1 : ∀ {c c' : C.Obj} {a a' : A.Obj} (f : C.Hom c c') (u : A.Hom a a'),
    B.comp1 (map1L a' f) (map1R c u) = B.comp1 (map1R c' u) (map1L a f)
  interchange12 : ∀ {c c' : C.Obj} {a a' : A.Obj} (f : C.Hom c c') {u u' : A.Hom a a'}
    (φ : A.Cell u u'),
    HEq (B.hcomp (B.id2 (map1L a' f)) (map2R c φ))
        (B.hcomp (map2R c' φ) (B.id2 (map1L a f)))
  interchange21 : ∀ {c c' : C.Obj} {a a' : A.Obj} {f f' : C.Hom c c'} (γ : C.Cell f f')
    (u : A.Hom a a'),
    HEq (B.hcomp (map2L a' γ) (B.id2 (map1R c u)))
        (B.hcomp (B.id2 (map1R c' u)) (map2L a γ))

/-- A strict 2-groupoid: a strict 2-category in which all 1-cells and 2-cells are strictly invertible. -/
structure Strict2Gpd where
  to2Cat : Strict2Cat.{u}
  inv1 : ∀ {X Y : to2Cat.Obj}, to2Cat.Hom X Y → to2Cat.Hom Y X
  inv1_comp1 : ∀ {X Y : to2Cat.Obj} (f : to2Cat.Hom X Y), to2Cat.comp1 (inv1 f) f = to2Cat.id1 X
  comp1_inv1 : ∀ {X Y : to2Cat.Obj} (f : to2Cat.Hom X Y), to2Cat.comp1 f (inv1 f) = to2Cat.id1 Y
  inv2 : ∀ {X Y : to2Cat.Obj} {f g : to2Cat.Hom X Y}, to2Cat.Cell f g → to2Cat.Cell g f
  inv2_vcomp : ∀ {X Y : to2Cat.Obj} {f g : to2Cat.Hom X Y} (α : to2Cat.Cell f g),
    to2Cat.vcomp (inv2 α) α = to2Cat.id2 f
  vcomp_inv2 : ∀ {X Y : to2Cat.Obj} {f g : to2Cat.Hom X Y} (α : to2Cat.Cell f g),
    to2Cat.vcomp α (inv2 α) = to2Cat.id2 g

/-- Cartesian product of strict 2-groupoids. -/
def Prod2Gpd (C A : Strict2Gpd.{u}) : Strict2Gpd.{u} where
  to2Cat := Prod2Cat C.to2Cat A.to2Cat
  inv1 := fun f => (C.inv1 f.1, A.inv1 f.2)
  inv1_comp1 := fun f => Prod.ext (C.inv1_comp1 f.1) (A.inv1_comp1 f.2)
  comp1_inv1 := fun f => Prod.ext (C.comp1_inv1 f.1) (A.comp1_inv1 f.2)
  inv2 := fun α => (C.inv2 α.1, A.inv2 α.2)
  inv2_vcomp := fun α => Prod.ext (C.inv2_vcomp α.1) (A.inv2_vcomp α.2)
  vcomp_inv2 := fun α => Prod.ext (C.vcomp_inv2 α.1) (A.vcomp_inv2 α.2)

/-- Helper lifting any small 1-category to a locally discrete strict 2-category. -/
def discrete2Cat (Obj : Type u) (Hom : Obj → Obj → Type u)
    (id1 : (X : Obj) → Hom X X)
    (comp1 : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z)
    (id1_comp1 : ∀ {X Y : Obj} (f : Hom X Y), comp1 (id1 Y) f = f)
    (comp1_id1 : ∀ {X Y : Obj} (f : Hom X Y), comp1 f (id1 X) = f)
    (comp1_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
      comp1 (comp1 h g) f = comp1 h (comp1 g f)) : Strict2Cat.{u} where
  Obj := Obj
  Hom := Hom
  id1 := id1
  comp1 := comp1
  id1_comp1 := id1_comp1
  comp1_id1 := comp1_id1
  comp1_assoc := comp1_assoc
  Cell := fun f g => ULift.{u} (PLift (f = g))
  id2 := fun _ => ⟨⟨rfl⟩⟩
  vcomp := fun β α => ⟨⟨α.down.down.trans β.down.down⟩⟩
  id2_vcomp := fun α => by rcases α with ⟨⟨_⟩⟩; rfl
  vcomp_id2 := fun α => by rcases α with ⟨⟨_⟩⟩; rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp := fun β α => ⟨⟨by cases β.down.down; cases α.down.down; rfl⟩⟩
  hcomp_id2 := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  id1_hcomp := fun {X Y f f'} α => by
    rcases α with ⟨⟨h⟩⟩
    subst h
    have hplift : ∀ {u v : Hom X Y} (hu : u = v),
        HEq (ULift.up.{u} (PLift.up (rfl : u = u))) (ULift.up.{u} (PLift.up (rfl : v = v))) := by
      intro u v hu; subst hu; rfl
    exact hplift (id1_comp1 f)
  hcomp_id1 := fun {X Y f f'} α => by
    rcases α with ⟨⟨h⟩⟩
    subst h
    have hplift : ∀ {u v : Hom X Y} (hu : u = v),
        HEq (ULift.up.{u} (PLift.up (rfl : u = u))) (ULift.up.{u} (PLift.up (rfl : v = v))) := by
      intro u v hu; subst hu; rfl
    exact hplift (comp1_id1 f)
  hcomp_assoc := fun {W X Y Z h h' g g' f f'} γ β α => by
    rcases γ with ⟨⟨hh⟩⟩; rcases β with ⟨⟨hg⟩⟩; rcases α with ⟨⟨hf⟩⟩
    subst hh; subst hg; subst hf
    have hplift : ∀ {u v : Hom W Z} (hu : u = v),
        HEq (ULift.up.{u} (PLift.up (rfl : u = u))) (ULift.up.{u} (PLift.up (rfl : v = v))) := by
      intro u v hu; subst hu; rfl
    exact hplift (comp1_assoc h g f)

/-- Walking arrow strict 2-category (0 → 1, discrete on 2-cells). -/
def WalkingArrow : Strict2Cat.{0} :=
  discrete2Cat Bool (fun x y => PLift (x = y ∨ (x = false ∧ y = true)))
    (fun _ => ⟨Or.inl rfl⟩)
    (fun {x y z} g f => ⟨by
      rcases f.down with rfl | ⟨rfl, rfl⟩
      · exact g.down
      · rcases g.down with rfl | ⟨h, _⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · cases h⟩)
    (fun f => by cases f; rfl)
    (fun f => by cases f; rfl)
    (fun _ _ _ => rfl)

/-- 1-cells of the walking 2-cell strict 2-category. -/
inductive W2Hom : Bool → Bool → Type where
  | id : (b : Bool) → W2Hom b b
  | arr : Bool → W2Hom false true

/-- Composition of 1-cells in the walking 2-cell strict 2-category. -/
def W2Hom.comp : {x y z : Bool} → W2Hom y z → W2Hom x y → W2Hom x z
  | _, _, _, .id _, f => f
  | _, _, _, g, .id _ => g

/-- 2-cells of the walking 2-cell strict 2-category. -/
def W2Cell : {x y : Bool} → W2Hom x y → W2Hom x y → Type
  | _, _, .id _, .id _ => PUnit
  | _, _, .arr f, .arr g => PLift (f = g ∨ (f = false ∧ g = true))

/-- Identity 2-cells in the walking 2-cell strict 2-category. -/
def W2Cell.id : {x y : Bool} → (f : W2Hom x y) → W2Cell f f
  | _, _, .id _ => PUnit.unit
  | _, _, .arr _ => ⟨Or.inl rfl⟩

/-- Vertical composition in the walking 2-cell strict 2-category. -/
def W2Cell.vcomp : {x y : Bool} → {f g h : W2Hom x y} → W2Cell g h → W2Cell f g → W2Cell f h
  | _, _, .id _, .id _, .id _, _, _ => PUnit.unit
  | _, _, .arr _, .arr _, .arr _, β, α => ⟨by
      rcases α.down with rfl | ⟨rfl, rfl⟩
      · exact β.down
      · rcases β.down with rfl | ⟨h0, _⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · cases h0⟩

/-- Horizontal composition in the walking 2-cell strict 2-category. -/
def W2Cell.hcomp : {x y z : Bool} → {g g' : W2Hom y z} → {f f' : W2Hom x y} →
    W2Cell g g' → W2Cell f f' → W2Cell (g.comp f) (g'.comp f')
  | _, _, _, .id _, .id _, .id _, .id _, _, _ => PUnit.unit
  | _, _, _, .id _, .id _, .arr _, .arr _, _, α => α
  | _, _, _, .arr _, .arr _, .id _, .id _, β, _ => β

/-- Walking 2-cell strict 2-category (0 ⇒ 1 with two parallel 1-cells and one non-identity 2-cell). -/
def Walking2Cell : Strict2Cat.{0} where
  Obj := Bool
  Hom := W2Hom
  id1 := W2Hom.id
  comp1 := W2Hom.comp
  id1_comp1 := fun f => by cases f <;> rfl
  comp1_id1 := fun f => by cases f <;> rfl
  comp1_assoc := fun h g f => by cases f <;> cases g <;> cases h <;> rfl
  Cell := W2Cell
  id2 := W2Cell.id
  vcomp := W2Cell.vcomp
  id2_vcomp := fun {x y f g} α => by cases f <;> cases g <;> cases α <;> rfl
  vcomp_id2 := fun {x y f g} α => by cases f <;> cases g <;> cases α <;> rfl
  vcomp_assoc := fun {x y f g h k} γ β α => by
    cases f <;> cases g <;> cases h <;> cases k <;> rfl
  hcomp := W2Cell.hcomp
  hcomp_id2 := fun g f => by cases g <;> cases f <;> rfl
  interchange := fun {x y z g g' g'' f f' f''} β' β α' α => by
    cases g <;> cases g' <;> cases g'' <;> cases f <;> cases f' <;> cases f'' <;> rfl
  id1_hcomp := fun {x y f f'} α => by cases f <;> cases f' <;> cases α <;> rfl
  hcomp_id1 := fun {x y f f'} α => by cases f <;> cases f' <;> cases α <;> rfl
  hcomp_assoc := fun {w x y z h h' g g' f f'} γ β α => by
    cases h <;> cases h' <;> cases g <;> cases g' <;> cases f <;> cases f' <;> rfl

/-- Non-trivial strict 2-groupoid B(Z/2, Z/2): one object, 1-cells Bool (XOR),
    and 2-cells between identical 1-cells given by Bool (XOR). -/
def Bool2Gpd : Strict2Gpd.{0} where
  to2Cat :=
    { Obj := PUnit
      Hom := fun _ _ => Bool
      id1 := fun _ => false
      comp1 := fun g f => xor g f
      id1_comp1 := fun f => by cases f <;> rfl
      comp1_id1 := fun f => by cases f <;> rfl
      comp1_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl
      Cell := fun f g => PLift (f = g) × Bool
      id2 := fun _ => (⟨rfl⟩, false)
      vcomp := fun β α => (⟨α.1.down.trans β.1.down⟩, xor β.2 α.2)
      id2_vcomp := fun α => by rcases α with ⟨⟨h⟩, b⟩; cases b <;> rfl
      vcomp_id2 := fun α => by rcases α with ⟨⟨h⟩, b⟩; cases b <;> rfl
      vcomp_assoc := fun γ β α => by
        rcases γ with ⟨⟨hγ⟩, c⟩; rcases β with ⟨⟨hβ⟩, b⟩; rcases α with ⟨⟨hα⟩, a⟩
        cases c <;> cases b <;> cases a <;> rfl
      hcomp := fun β α => (⟨by cases β.1.down; cases α.1.down; rfl⟩, xor β.2 α.2)
      hcomp_id2 := fun _ _ => rfl
      interchange := fun β' β α' α => by
        rcases β' with ⟨⟨h1⟩, b1⟩; rcases β with ⟨⟨h2⟩, b2⟩
        rcases α' with ⟨⟨h3⟩, a1⟩; rcases α with ⟨⟨h4⟩, a2⟩
        cases b1 <;> cases b2 <;> cases a1 <;> cases a2 <;> rfl
      id1_hcomp := fun {X Y f f'} α => by
        rcases α with ⟨⟨h⟩, b⟩; subst h
        cases f <;> cases b <;> rfl
      hcomp_id1 := fun {X Y f f'} α => by
        rcases α with ⟨⟨h⟩, b⟩; subst h
        cases f <;> cases b <;> rfl
      hcomp_assoc := fun {W X Y Z h h' g g' f f'} γ β α => by
        rcases γ with ⟨⟨hγ⟩, c⟩; rcases β with ⟨⟨hβ⟩, b⟩; rcases α with ⟨⟨hα⟩, a⟩
        subst hγ; subst hβ; subst hα
        cases h <;> cases g <;> cases f <;> cases c <;> cases b <;> cases a <;> rfl }
  inv1 := fun f => f
  inv1_comp1 := fun f => by cases f <;> rfl
  comp1_inv1 := fun f => by cases f <;> rfl
  inv2 := fun α => (⟨α.1.down.symm⟩, α.2)
  inv2_vcomp := fun α => by rcases α with ⟨⟨h⟩, b⟩; cases b <;> rfl
  vcomp_inv2 := fun α => by rcases α with ⟨⟨h⟩, b⟩; cases b <;> rfl

/-- Objects of the non-commuting square category. -/
inductive SqObj : Type where
  | s00 | s01 | s10 | s11

/-- Morphisms of the non-commuting square category: two distinct composites diagL ≠ diagR
    from s00 to s11. -/
inductive SqHom : SqObj → SqObj → Type where
  | id : (x : SqObj) → SqHom x x
  | top : SqHom .s00 .s01
  | left : SqHom .s00 .s10
  | right : SqHom .s01 .s11
  | bot : SqHom .s10 .s11
  | diagTop : SqHom .s00 .s11
  | diagBot : SqHom .s00 .s11

/-- Composition in the non-commuting square category. -/
def SqHom.comp : {x y z : SqObj} → SqHom y z → SqHom x y → SqHom x z
  | _, _, _, .id _, f => f
  | _, _, _, g, .id _ => g
  | _, _, _, .right, .top => .diagTop
  | _, _, _, .bot, .left => .diagBot

/-- Non-commuting square strict 2-category (discrete on 2-cells). -/
def NonCommSquare2Cat : Strict2Cat.{0} :=
  discrete2Cat SqObj SqHom SqHom.id SqHom.comp
    (fun f => by cases f <;> rfl)
    (fun f => by cases f <;> rfl)
    (fun h g f => by cases f <;> cases g <;> cases h <;> rfl)

/-- Main theorem for mo-474549:
    1. In the category of strict 2-categories and strict 2-functors, the strict internal hom [A, B]
       (0-cells = strict 2-functors, 1-cells = strict 2-natural transformations, 2-cells = modifications)
       admits the Cartesian product (- × A) as its left adjoint, natural in C, and moreover
       enriches to a strict 2-isomorphism [C × A, B] ≅ [C, [A, B]].
    2. Universal pushout/interchange presentation (analogous to tensor products of abelian groups):
       strict 2-functors C × A → B correspond bijectively to strictly bilinear 2-functors
       (strict 2-functors in each variable agreeing on objects and satisfying the 3 interchange laws).
    3. Strict 2-groupoids are closed under both Prod2Gpd and the strict internal hom, satisfying the
       same natural adjunction Hom(C × A, B) ≃ Hom(C, [A, B]).
    4. Non-degenerate positive witnesses (Walking2Cell and Bool2Gpd internal homs have distinct
       0-cells/1-cells/2-cells) and a negative witness (NonCommSquare2Cat) showing that compatible
       families of strict 2-functors failing the interchange equation do not extend to C × A. -/
theorem main :
    -- 1. Left adjoint (- × A) ⊣ [A, -] in strict 2-categories + enriched 2-isomorphism
    (∀ (A B : Strict2Cat.{u}),
      ∃ (H : Strict2Cat.{u}) (ih : IsInternalHom2Cat A B H),
        (∃ (adj : ∀ C : Strict2Cat.{u},
            Strict2Functor (Prod2Cat C A) B ≃ Strict2Functor C H),
          (∀ (C : Strict2Cat.{u}) (F : Strict2Functor (Prod2Cat C A) B) (c : C.Obj) (a : A.Obj),
            (ih.e0 ((adj C F).obj c)).obj a = F.obj (c, a)) ∧
          (∀ {C' C : Strict2Cat.{u}} (G : Strict2Functor C' C)
            (F : Strict2Functor (Prod2Cat C A) B) (c' : C'.Obj) (a : A.Obj),
            (ih.e0 ((adj C' (F.comp (Prod2Cat.mapLeft G))).obj c')).obj a =
              (ih.e0 (((adj C F).comp G).obj c')).obj a)) ∧
        (∀ (C : Strict2Cat.{u}) (HCA : Strict2Cat.{u}) (HCH : Strict2Cat.{u}),
          IsInternalHom2Cat (Prod2Cat C A) B HCA →
          IsInternalHom2Cat C H HCH →
          Nonempty (Strict2CatIso HCA HCH))) ∧
    -- 2. Universal property via strictly bilinear 2-functors (interchange quotient / pushout)
    (∀ (C A B : Strict2Cat.{u}),
      ∃ (e : Strict2Functor (Prod2Cat C A) B ≃ Bilinear2Functor C A B),
        ∀ (F : Strict2Functor (Prod2Cat C A) B) (c : C.Obj) (a : A.Obj),
          (e F).obj c a = F.obj (c, a)) ∧
    -- 3. Closure and adjunction for strict 2-groupoids
    (∀ (A B : Strict2Gpd.{u}),
      ∃ (H : Strict2Gpd.{u}) (ih : IsInternalHom2Cat A.to2Cat B.to2Cat H.to2Cat),
        ∀ C : Strict2Gpd.{u},
          ∃ (adj : Strict2Functor (Prod2Gpd C A).to2Cat B.to2Cat ≃ Strict2Functor C.to2Cat H.to2Cat),
            ∀ (F : Strict2Functor (Prod2Gpd C A).to2Cat B.to2Cat) (c : C.to2Cat.Obj) (a : A.to2Cat.Obj),
              (ih.e0 ((adj F).obj c)).obj a = F.obj (c, a)) ∧
    -- 4. Non-degenerate positive witnesses (Walking2Cell, Bool2Gpd) and negative witness (NonCommSquare2Cat)
    ((∃ (H : Strict2Cat.{0}), Nonempty (IsInternalHom2Cat Walking2Cell Walking2Cell H) ∧
        (∃ x y : H.Obj, x ≠ y) ∧
        (∃ (x y : H.Obj) (p q : H.Hom x y), p ≠ q ∧ Nonempty (H.Cell p q))) ∧
     (∃ (H : Strict2Gpd.{0}), Nonempty (IsInternalHom2Cat Bool2Gpd.to2Cat Bool2Gpd.to2Cat H.to2Cat) ∧
        (∃ (x : H.to2Cat.Obj) (p : H.to2Cat.Hom x x), p ≠ H.to2Cat.id1 x) ∧
        (∃ (x : H.to2Cat.Obj) (p : H.to2Cat.Hom x x) (ξ : H.to2Cat.Cell p p), ξ ≠ H.to2Cat.id2 p)) ∧
     (∃ (left : WalkingArrow.Obj → Strict2Functor WalkingArrow NonCommSquare2Cat)
        (right : WalkingArrow.Obj → Strict2Functor WalkingArrow NonCommSquare2Cat),
        (∀ c a : WalkingArrow.Obj, (left a).obj c = (right c).obj a) ∧
        ¬ ∃ (F : Strict2Functor (Prod2Cat WalkingArrow WalkingArrow) NonCommSquare2Cat),
            (∀ c a : WalkingArrow.Obj, F.obj (c, a) = (left a).obj c) ∧
            (∀ (a c c' : WalkingArrow.Obj) (f : WalkingArrow.Hom c c'),
              HEq (F.map1 (X := (c, a)) (Y := (c', a)) (f, WalkingArrow.id1 a)) ((left a).map1 f)) ∧
            (∀ (c a a' : WalkingArrow.Obj) (u : WalkingArrow.Hom a a'),
              HEq (F.map1 (X := (c, a)) (Y := (c, a')) (WalkingArrow.id1 c, u)) ((right c).map1 u)))) := by
  sorry

end OMA.S_mo_474549
