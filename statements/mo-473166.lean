import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_473166

universe u

-- ============================================================================
-- 1. Categories, Pointed Categories, Functors, Natural Isomorphisms, Adjunctions
-- ============================================================================

structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

structure PointedCat extends SmallCat.{u} where
  zero : Obj
  toZero : ∀ X, Hom X zero
  fromZero : ∀ X, Hom zero X
  toZero_unique : ∀ {X} (f : Hom X zero), f = toZero X
  fromZero_unique : ∀ {X} (f : Hom zero X), f = fromZero X

def PointedCat.zeroHom (C : PointedCat.{u}) (X Y : C.Obj) : C.Hom X Y :=
  C.comp (C.fromZero Y) (C.toZero X)

structure CatIso {C : SmallCat.{u}} (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_hom : C.comp inv hom = C.id X
  hom_inv : C.comp hom inv = C.id Y

structure Functor (C D : SmallCat.{u}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

def Functor.idFun (C : SmallCat.{u}) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def Functor.comp {C D E : SmallCat.{u}} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

def PointedCat.zeroFunctor (C D : PointedCat.{u}) : Functor C.toSmallCat D.toSmallCat where
  obj := fun _ => D.zero
  map := fun _ => D.id D.zero
  map_id := fun _ => rfl
  map_comp := fun _ _ => (D.id_comp (D.id D.zero)).symm

structure NatIso {C D : SmallCat.{u}} (F G : Functor C D) where
  hom : ∀ X, D.Hom (F.obj X) (G.obj X)
  inv : ∀ X, D.Hom (G.obj X) (F.obj X)
  inv_hom : ∀ X, D.comp (inv X) (hom X) = D.id (F.obj X)
  hom_inv : ∀ X, D.comp (hom X) (inv X) = D.id (G.obj X)
  nat : ∀ {X Y} (f : C.Hom X Y), D.comp (hom Y) (F.map f) = D.comp (G.map f) (hom X)

structure Adjunction {C D : SmallCat.{u}} (L : Functor C D) (R : Functor D C) where
  homEquiv : ∀ (X : C.Obj) (Y : D.Obj), D.Hom (L.obj X) Y ≃ C.Hom X (R.obj Y)
  nat_left : ∀ {X' X : C.Obj} {Y : D.Obj} (f : C.Hom X' X) (g : D.Hom (L.obj X) Y),
    homEquiv X' Y (D.comp g (L.map f)) = C.comp (homEquiv X Y g) f
  nat_right : ∀ {X : C.Obj} {Y Y' : D.Obj} (g : D.Hom (L.obj X) Y) (h : D.Hom Y Y'),
    homEquiv X Y' (D.comp h g) = C.comp (R.map h) (homEquiv X Y g)

def PreservesZero {C D : PointedCat.{u}} (F : Functor C.toSmallCat D.toSmallCat) : Prop :=
  Nonempty (CatIso (C := D.toSmallCat) (F.obj C.zero) D.zero)

-- ============================================================================
-- 2. Triangulated Categories, Exact Functors & Triangulated Recollements
-- ============================================================================

structure TriangulatedCat extends PointedCat.{u} where
  shift : Functor toSmallCat toSmallCat
  shiftInv : Functor toSmallCat toSmallCat
  shiftUnit : NatIso (Functor.idFun toSmallCat) (shiftInv.comp shift)
  shiftCounit : NatIso (shift.comp shiftInv) (Functor.idFun toSmallCat)
  shift_zero : PreservesZero shift
  DistTriangle : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom Z (shift.obj X) → Prop
  dist_id : ∀ X, DistTriangle (id X) (toZero X) (fromZero (shift.obj X))
  dist_rot : ∀ {X Y Z : Obj} {u : Hom X Y} {v : Hom Y Z} {w : Hom Z (shift.obj X)},
    DistTriangle u v w → DistTriangle v w (shift.map u)
  dist_iso : ∀ {X Y Z X' Y' Z' : Obj}
    {u : Hom X Y} {v : Hom Y Z} {w : Hom Z (shift.obj X)}
    {u' : Hom X' Y'} {v' : Hom Y' Z'} {w' : Hom Z' (shift.obj X')}
    (eX : CatIso (C := toSmallCat) X X') (eY : CatIso (C := toSmallCat) Y Y')
    (eZ : CatIso (C := toSmallCat) Z Z'),
    comp eY.hom u = comp u' eX.hom →
    comp eZ.hom v = comp v' eY.hom →
    comp (shift.map eX.hom) w = comp w' eZ.hom →
    DistTriangle u v w → DistTriangle u' v' w'

structure ExactFunctor (T T' : TriangulatedCat.{u}) where
  toFunctor : Functor T.toSmallCat T'.toSmallCat
  preservesZero : PreservesZero toFunctor
  shiftComm : NatIso (toFunctor.comp T.shift) (T'.shift.comp toFunctor)
  preservesDist : ∀ {X Y Z : T.Obj}
    {u : T.Hom X Y} {v : T.Hom Y Z} {w : T.Hom Z (T.shift.obj X)},
    T.DistTriangle u v w →
    T'.DistTriangle (toFunctor.map u) (toFunctor.map v)
      (T'.comp (shiftComm.hom X) (toFunctor.map w))

structure CatRecollement (C1 C2 C3 : PointedCat.{u}) where
  iL : Functor C2.toSmallCat C1.toSmallCat
  i : Functor C1.toSmallCat C2.toSmallCat
  iR : Functor C2.toSmallCat C1.toSmallCat
  jL : Functor C3.toSmallCat C2.toSmallCat
  j : Functor C2.toSmallCat C3.toSmallCat
  jR : Functor C3.toSmallCat C2.toSmallCat
  adj_iL_i : Adjunction iL i
  adj_i_iR : Adjunction i iR
  adj_jL_j : Adjunction jL j
  adj_j_jR : Adjunction j jR
  ff_iL_i : NatIso (iL.comp i) (Functor.idFun C1.toSmallCat)
  ff_iR_i : NatIso (iR.comp i) (Functor.idFun C1.toSmallCat)
  ff_j_jL : NatIso (j.comp jL) (Functor.idFun C3.toSmallCat)
  ff_j_jR : NatIso (j.comp jR) (Functor.idFun C3.toSmallCat)
  ji_zero : NatIso (j.comp i) (PointedCat.zeroFunctor C1 C3)

def CatRecollementCommutes {C1 C2 C3 C1' C2' C3' : PointedCat.{u}}
    (R : CatRecollement C1 C2 C3) (R' : CatRecollement C1' C2' C3')
    (f1 : Functor C1.toSmallCat C1'.toSmallCat)
    (f2 : Functor C2.toSmallCat C2'.toSmallCat)
    (f3 : Functor C3.toSmallCat C3'.toSmallCat) : Prop :=
  Nonempty (NatIso (f1.comp R.iL) (R'.iL.comp f2)) ∧
  Nonempty (NatIso (f2.comp R.i) (R'.i.comp f1)) ∧
  Nonempty (NatIso (f1.comp R.iR) (R'.iR.comp f2)) ∧
  Nonempty (NatIso (f2.comp R.jL) (R'.jL.comp f3)) ∧
  Nonempty (NatIso (f3.comp R.j) (R'.j.comp f2)) ∧
  Nonempty (NatIso (f2.comp R.jR) (R'.jR.comp f3))

structure TriangulatedRecollement (T1 T2 T3 : TriangulatedCat.{u}) where
  iL : ExactFunctor T2 T1
  i : ExactFunctor T1 T2
  iR : ExactFunctor T2 T1
  jL : ExactFunctor T3 T2
  j : ExactFunctor T2 T3
  jR : ExactFunctor T3 T2
  toCatRecollement : CatRecollement T1.toPointedCat T2.toPointedCat T3.toPointedCat
  eq_iL : toCatRecollement.iL = iL.toFunctor
  eq_i : toCatRecollement.i = i.toFunctor
  eq_iR : toCatRecollement.iR = iR.toFunctor
  eq_jL : toCatRecollement.jL = jL.toFunctor
  eq_j : toCatRecollement.j = j.toFunctor
  eq_jR : toCatRecollement.jR = jR.toFunctor
  tri_R : ∀ X : T2.Obj,
    ∃ (u : T2.Hom (i.toFunctor.obj (iR.toFunctor.obj X)) X)
      (v : T2.Hom X (jR.toFunctor.obj (j.toFunctor.obj X)))
      (w : T2.Hom (jR.toFunctor.obj (j.toFunctor.obj X))
                  (T2.shift.obj (i.toFunctor.obj (iR.toFunctor.obj X)))),
      T2.DistTriangle u v w
  tri_L : ∀ X : T2.Obj,
    ∃ (u : T2.Hom (jL.toFunctor.obj (j.toFunctor.obj X)) X)
      (v : T2.Hom X (i.toFunctor.obj (iL.toFunctor.obj X)))
      (w : T2.Hom (i.toFunctor.obj (iL.toFunctor.obj X))
                  (T2.shift.obj (jL.toFunctor.obj (j.toFunctor.obj X)))),
      T2.DistTriangle u v w

def TriangulatedRecollementCommutes {T1 T2 T3 T1' T2' T3' : TriangulatedCat.{u}}
    (R : TriangulatedRecollement T1 T2 T3) (R' : TriangulatedRecollement T1' T2' T3')
    (f1 : ExactFunctor T1 T1') (f2 : ExactFunctor T2 T2') (f3 : ExactFunctor T3 T3') : Prop :=
  CatRecollementCommutes R.toCatRecollement R'.toCatRecollement
    f1.toFunctor f2.toFunctor f3.toFunctor

-- ============================================================================
-- 3. Product of Triangulated Categories (Split Recollement)
-- ============================================================================

def ProdTriangulatedCat (T1 T3 : TriangulatedCat.{u}) : TriangulatedCat.{u} where
  Obj := T1.Obj × T3.Obj
  Hom := fun X Y => T1.Hom X.1 Y.1 × T3.Hom X.2 Y.2
  id := fun X => (T1.id X.1, T3.id X.2)
  comp := fun g f => (T1.comp g.1 f.1, T3.comp g.2 f.2)
  id_comp := fun f => Prod.ext (T1.id_comp f.1) (T3.id_comp f.2)
  comp_id := fun f => Prod.ext (T1.comp_id f.1) (T3.comp_id f.2)
  comp_assoc := fun h g f => Prod.ext (T1.comp_assoc h.1 g.1 f.1) (T3.comp_assoc h.2 g.2 f.2)
  zero := (T1.zero, T3.zero)
  toZero := fun X => (T1.toZero X.1, T3.toZero X.2)
  fromZero := fun X => (T1.fromZero X.1, T3.fromZero X.2)
  toZero_unique := fun f => Prod.ext (T1.toZero_unique f.1) (T3.toZero_unique f.2)
  fromZero_unique := fun f => Prod.ext (T1.fromZero_unique f.1) (T3.fromZero_unique f.2)
  shift :=
    { obj := fun X => (T1.shift.obj X.1, T3.shift.obj X.2)
      map := fun f => (T1.shift.map f.1, T3.shift.map f.2)
      map_id := fun X => Prod.ext (T1.shift.map_id X.1) (T3.shift.map_id X.2)
      map_comp := fun g f => Prod.ext (T1.shift.map_comp g.1 f.1) (T3.shift.map_comp g.2 f.2) }
  shiftInv :=
    { obj := fun X => (T1.shiftInv.obj X.1, T3.shiftInv.obj X.2)
      map := fun f => (T1.shiftInv.map f.1, T3.shiftInv.map f.2)
      map_id := fun X => Prod.ext (T1.shiftInv.map_id X.1) (T3.shiftInv.map_id X.2)
      map_comp := fun g f => Prod.ext (T1.shiftInv.map_comp g.1 f.1) (T3.shiftInv.map_comp g.2 f.2) }
  shiftUnit :=
    { hom := fun X => (T1.shiftUnit.hom X.1, T3.shiftUnit.hom X.2)
      inv := fun X => (T1.shiftUnit.inv X.1, T3.shiftUnit.inv X.2)
      inv_hom := fun X => Prod.ext (T1.shiftUnit.inv_hom X.1) (T3.shiftUnit.inv_hom X.2)
      hom_inv := fun X => Prod.ext (T1.shiftUnit.hom_inv X.1) (T3.shiftUnit.hom_inv X.2)
      nat := fun f => Prod.ext (T1.shiftUnit.nat f.1) (T3.shiftUnit.nat f.2) }
  shiftCounit :=
    { hom := fun X => (T1.shiftCounit.hom X.1, T3.shiftCounit.hom X.2)
      inv := fun X => (T1.shiftCounit.inv X.1, T3.shiftCounit.inv X.2)
      inv_hom := fun X => Prod.ext (T1.shiftCounit.inv_hom X.1) (T3.shiftCounit.inv_hom X.2)
      hom_inv := fun X => Prod.ext (T1.shiftCounit.hom_inv X.1) (T3.shiftCounit.hom_inv X.2)
      nat := fun f => Prod.ext (T1.shiftCounit.nat f.1) (T3.shiftCounit.nat f.2) }
  shift_zero := by
    rcases T1.shift_zero with ⟨e1⟩
    rcases T3.shift_zero with ⟨e3⟩
    exact ⟨{ hom := (e1.hom, e3.hom), inv := (e1.inv, e3.inv),
             inv_hom := Prod.ext e1.inv_hom e3.inv_hom,
             hom_inv := Prod.ext e1.hom_inv e3.hom_inv }⟩
  DistTriangle := fun u v w => T1.DistTriangle u.1 v.1 w.1 ∧ T3.DistTriangle u.2 v.2 w.2
  dist_id := fun X => ⟨T1.dist_id X.1, T3.dist_id X.2⟩
  dist_rot := fun h => ⟨T1.dist_rot h.1, T3.dist_rot h.2⟩
  dist_iso := fun eX eY eZ hu hv hw h =>
    ⟨T1.dist_iso
      { hom := eX.hom.1, inv := eX.inv.1,
        inv_hom := congrArg Prod.fst eX.inv_hom, hom_inv := congrArg Prod.fst eX.hom_inv }
      { hom := eY.hom.1, inv := eY.inv.1,
        inv_hom := congrArg Prod.fst eY.inv_hom, hom_inv := congrArg Prod.fst eY.hom_inv }
      { hom := eZ.hom.1, inv := eZ.inv.1,
        inv_hom := congrArg Prod.fst eZ.inv_hom, hom_inv := congrArg Prod.fst eZ.hom_inv }
      (congrArg Prod.fst hu) (congrArg Prod.fst hv) (congrArg Prod.fst hw) h.1,
     T3.dist_iso
      { hom := eX.hom.2, inv := eX.inv.2,
        inv_hom := congrArg Prod.snd eX.inv_hom, hom_inv := congrArg Prod.snd eX.hom_inv }
      { hom := eY.hom.2, inv := eY.inv.2,
        inv_hom := congrArg Prod.snd eY.inv_hom, hom_inv := congrArg Prod.snd eY.hom_inv }
      { hom := eZ.hom.2, inv := eZ.inv.2,
        inv_hom := congrArg Prod.snd eZ.inv_hom, hom_inv := congrArg Prod.snd eZ.hom_inv }
      (congrArg Prod.snd hu) (congrArg Prod.snd hv) (congrArg Prod.snd hw) h.2⟩

-- ============================================================================
-- 4. Pointed Categories with Cokernels & Comma-Glued Recollements GlueCat
-- ============================================================================

structure PointedCatWithCokers extends PointedCat.{u} where
  cokerObj : ∀ {X Y : Obj}, Hom X Y → Obj
  cokerPi : ∀ {X Y : Obj} (f : Hom X Y), Hom Y (cokerObj f)
  coker_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (cokerPi f) f = toPointedCat.zeroHom X (cokerObj f)
  cokerDesc : ∀ {X Y Z : Obj} (f : Hom X Y) (g : Hom Y Z),
    comp g f = toPointedCat.zeroHom X Z → Hom (cokerObj f) Z
  cokerDesc_comp : ∀ {X Y Z : Obj} (f : Hom X Y) (g : Hom Y Z)
    (hg : comp g f = toPointedCat.zeroHom X Z),
    comp (cokerDesc f g hg) (cokerPi f) = g
  cokerDesc_unique : ∀ {X Y Z : Obj} (f : Hom X Y) (h1 h2 : Hom (cokerObj f) Z),
    comp h1 (cokerPi f) = comp h2 (cokerPi f) → h1 = h2

def PreservesCokers {C D : PointedCatWithCokers.{u}}
    (F : Functor C.toSmallCat D.toSmallCat) : Prop :=
  PreservesZero F ∧
  ∀ {X Y : C.Obj} (f : C.Hom X Y),
    ∃ (e : CatIso (C := D.toSmallCat) (F.obj (C.cokerObj f)) (D.cokerObj (F.map f))),
      D.comp e.hom (F.map (C.cokerPi f)) = D.cokerPi (F.map f)

structure GlueObj (C : PointedCatWithCokers.{u}) (D : PointedCat.{u})
    (Φ : Functor D.toSmallCat C.toSmallCat) where
  left : C.Obj
  right : D.Obj
  glue : C.Hom (Φ.obj right) left

structure GlueHom {C : PointedCatWithCokers.{u}} {D : PointedCat.{u}}
    {Φ : Functor D.toSmallCat C.toSmallCat} (X Y : GlueObj C D Φ) where
  left : C.Hom X.left Y.left
  right : D.Hom X.right Y.right
  comm : C.comp left X.glue = C.comp Y.glue (Φ.map right)

def GlueCat (C : PointedCatWithCokers.{u}) (D : PointedCat.{u})
    (Φ : Functor D.toSmallCat C.toSmallCat) (hΦ0 : PreservesZero Φ) : PointedCat.{u} where
  Obj := GlueObj C D Φ
  Hom := GlueHom
  id := fun X =>
    { left := C.id X.left
      right := D.id X.right
      comm := by rw [C.id_comp, Φ.map_id, C.comp_id] }
  comp := fun g f =>
    { left := C.comp g.left f.left
      right := D.comp g.right f.right
      comm := by rw [C.comp_assoc, f.comm, ← C.comp_assoc, g.comm, C.comp_assoc, Φ.map_comp] }
  id_comp := fun f => by
    cases f; dsimp; congr 1
    · exact C.id_comp _
    · exact D.id_comp _
  comp_id := fun f => by
    cases f; dsimp; congr 1
    · exact C.comp_id _
    · exact D.comp_id _
  comp_assoc := fun h g f => by
    cases h; cases g; cases f; dsimp; congr 1
    · exact C.comp_assoc _ _ _
    · exact D.comp_assoc _ _ _
  zero := { left := C.zero, right := D.zero, glue := C.toZero (Φ.obj D.zero) }
  toZero := fun X =>
    { left := C.toZero X.left
      right := D.toZero X.right
      comm := by rw [C.toZero_unique (C.comp (C.toZero X.left) X.glue),
                     C.toZero_unique (C.comp (C.toZero (Φ.obj D.zero)) (Φ.map (D.toZero X.right)))] }
  fromZero := fun X =>
    { left := C.fromZero X.left
      right := D.fromZero X.right
      comm := Nonempty.elim hΦ0 (fun e => by
        have h1 : C.comp (C.fromZero X.left) (C.toZero (Φ.obj D.zero)) =
            C.comp (C.comp (C.fromZero X.left) (C.toZero (Φ.obj D.zero))) (C.comp e.inv e.hom) := by
          rw [e.inv_hom, C.comp_id]
        have h2 : C.comp X.glue (Φ.map (D.fromZero X.right)) =
            C.comp (C.comp X.glue (Φ.map (D.fromZero X.right))) (C.comp e.inv e.hom) := by
          rw [e.inv_hom, C.comp_id]
        rw [h1, h2, ← C.comp_assoc, ← C.comp_assoc]
        congr 1
        rw [C.fromZero_unique (C.comp (C.comp (C.fromZero X.left) (C.toZero (Φ.obj D.zero))) e.inv),
            C.fromZero_unique (C.comp (C.comp X.glue (Φ.map (D.fromZero X.right))) e.inv)]) }
  toZero_unique := fun f => by
    cases f; congr 1
    · exact C.toZero_unique _
    · exact D.toZero_unique _
  fromZero_unique := fun f => by
    cases f; congr 1
    · exact C.fromZero_unique _
    · exact D.fromZero_unique _

-- ============================================================================
-- 5. Concrete Non-Degenerate Models: F2Space (Triangulated) & PointedSet (Cokers)
-- ============================================================================

structure F2Space where
  carrier : Type 0
  zero : carrier
  add : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero

structure F2Linear (V W : F2Space) where
  toFun : V.carrier → W.carrier
  map_zero : toFun V.zero = W.zero
  map_add : ∀ a b, toFun (V.add a b) = W.add (toFun a) (toFun b)

def F2Zero : F2Space where
  carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_self := fun _ => rfl

def F2One : F2Space where
  carrier := Bool
  zero := false
  add := xor
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_self := fun a => by cases a <;> rfl

def F2SmallCat : SmallCat.{1} where
  Obj := F2Space
  Hom := fun V W => ULift.{1} (F2Linear V W)
  id := fun _ => ⟨{ toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl }⟩
  comp := fun g f =>
    ⟨{ toFun := fun x => g.down.toFun (f.down.toFun x)
       map_zero := by rw [f.down.map_zero, g.down.map_zero]
       map_add := fun a b => by rw [f.down.map_add, g.down.map_add] }⟩
  id_comp := fun f => by rcases f with ⟨⟨_, _, _⟩⟩; rfl
  comp_id := fun f => by rcases f with ⟨⟨_, _, _⟩⟩; rfl
  comp_assoc := fun h g f => by rcases h with ⟨⟨_, _, _⟩⟩; rcases g with ⟨⟨_, _, _⟩⟩; rcases f with ⟨⟨_, _, _⟩⟩; rfl

def F2TriangulatedCat : TriangulatedCat.{1} where
  toSmallCat := F2SmallCat
  zero := F2Zero
  toZero := fun _ => ⟨{ toFun := fun _ => PUnit.unit, map_zero := rfl, map_add := fun _ _ => rfl }⟩
  fromZero := fun V =>
    ⟨{ toFun := fun _ => V.zero
       map_zero := rfl
       map_add := fun _ _ => (V.zero_add V.zero).symm }⟩
  toZero_unique := fun f => by rcases f with ⟨⟨_, _, _⟩⟩; rfl
  fromZero_unique := fun f => by
    rcases f with ⟨⟨tf, mz, _⟩⟩
    congr 1; congr 1; funext x; cases x; exact mz
  shift := Functor.idFun F2SmallCat
  shiftInv := Functor.idFun F2SmallCat
  shiftUnit :=
    { hom := fun _ => ⟨{ toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl }⟩
      inv := fun _ => ⟨{ toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl }⟩
      inv_hom := fun _ => rfl
      hom_inv := fun _ => rfl
      nat := fun _ => rfl }
  shiftCounit :=
    { hom := fun _ => ⟨{ toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl }⟩
      inv := fun _ => ⟨{ toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl }⟩
      inv_hom := fun _ => rfl
      hom_inv := fun _ => rfl
      nat := fun _ => rfl }
  shift_zero := ⟨{ hom := ⟨{ toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl }⟩,
                   inv := ⟨{ toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl }⟩,
                   inv_hom := rfl, hom_inv := rfl }⟩
  DistTriangle := fun {X Y Z} u v w =>
    ((∀ x, v.down.toFun (u.down.toFun x) = Z.zero) ∧ (∀ y, v.down.toFun y = Z.zero → ∃ x, u.down.toFun x = y)) ∧
    ((∀ y, w.down.toFun (v.down.toFun y) = X.zero) ∧ (∀ z, w.down.toFun z = X.zero → ∃ y, v.down.toFun y = z)) ∧
    ((∀ z, u.down.toFun (w.down.toFun z) = Y.zero) ∧ (∀ x, u.down.toFun x = Y.zero → ∃ z, w.down.toFun z = x))
  dist_id := fun X =>
    ⟨⟨fun _ => rfl, fun y _ => ⟨y, rfl⟩⟩,
     ⟨fun _ => rfl, fun z _ => ⟨X.zero, rfl⟩⟩,
     ⟨fun _ => rfl, fun x hx => ⟨PUnit.unit, hx.symm⟩⟩⟩
  dist_rot := fun h => ⟨h.2.1, h.2.2, h.1⟩
  dist_iso := fun {X Y Z _ _ _ u v w u' v' w'} eX eY eZ hu hv hw h => by
    have hX1 : ∀ x, eX.inv.down.toFun (eX.hom.down.toFun x) = x := fun x =>
      congrArg (fun m : ULift (F2Linear _ _) => m.down.toFun x) eX.inv_hom
    have hX2 : ∀ x, eX.hom.down.toFun (eX.inv.down.toFun x) = x := fun x =>
      congrArg (fun m : ULift (F2Linear _ _) => m.down.toFun x) eX.hom_inv
    have hY1 : ∀ y, eY.inv.down.toFun (eY.hom.down.toFun y) = y := fun y =>
      congrArg (fun m : ULift (F2Linear _ _) => m.down.toFun y) eY.inv_hom
    have hY2 : ∀ y, eY.hom.down.toFun (eY.inv.down.toFun y) = y := fun y =>
      congrArg (fun m : ULift (F2Linear _ _) => m.down.toFun y) eY.hom_inv
    have hZ1 : ∀ z, eZ.inv.down.toFun (eZ.hom.down.toFun z) = z := fun z =>
      congrArg (fun m : ULift (F2Linear _ _) => m.down.toFun z) eZ.inv_hom
    have hZ2 : ∀ z, eZ.hom.down.toFun (eZ.inv.down.toFun z) = z := fun z =>
      congrArg (fun m : ULift (F2Linear _ _) => m.down.toFun z) eZ.hom_inv
    have cu : ∀ x, eY.hom.down.toFun (u.down.toFun x) = u'.down.toFun (eX.hom.down.toFun x) := fun x =>
      congrArg (fun m : ULift (F2Linear _ _) => m.down.toFun x) hu
    have cv : ∀ y, eZ.hom.down.toFun (v.down.toFun y) = v'.down.toFun (eY.hom.down.toFun y) := fun y =>
      congrArg (fun m : ULift (F2Linear _ _) => m.down.toFun y) hv
    have cw : ∀ z, eX.hom.down.toFun (w.down.toFun z) = w'.down.toFun (eZ.hom.down.toFun z) := fun z =>
      congrArg (fun m : ULift (F2Linear _ _) => m.down.toFun z) hw
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro x'
      rw [← hX2 x', ← cu, ← cv, h.1.1, eZ.hom.down.map_zero]
    · intro y' hy'
      have hy0 : v.down.toFun (eY.inv.down.toFun y') = Z.zero := by
        rw [← hZ1 (v.down.toFun _), cv, hY2, hy', eZ.inv.down.map_zero]
      rcases h.1.2 (eY.inv.down.toFun y') hy0 with ⟨x, hx⟩
      exact ⟨eX.hom.down.toFun x, by rw [← cu, hx, hY2]⟩
    · intro y'
      rw [← hY2 y', ← cv, ← cw, h.2.1.1, eX.hom.down.map_zero]
    · intro z' hz'
      have hz0 : w.down.toFun (eZ.inv.down.toFun z') = X.zero := by
        rw [← hX1 (w.down.toFun _), cw, hZ2, hz', eX.inv.down.map_zero]
      rcases h.2.1.2 (eZ.inv.down.toFun z') hz0 with ⟨y, hy⟩
      exact ⟨eY.hom.down.toFun y, by rw [← cv, hy, hZ2]⟩
    · intro z'
      calc u'.down.toFun (w'.down.toFun z')
        _ = u'.down.toFun (w'.down.toFun (eZ.hom.down.toFun (eZ.inv.down.toFun z'))) := by rw [hZ2]
        _ = u'.down.toFun (eX.hom.down.toFun (w.down.toFun (eZ.inv.down.toFun z'))) := by rw [← cw]
        _ = eY.hom.down.toFun (u.down.toFun (w.down.toFun (eZ.inv.down.toFun z'))) := (cu _).symm
        _ = eY.hom.down.toFun Y.zero := by rw [h.2.2.1]
        _ = _ := eY.hom.down.map_zero
    · intro x' hx'
      have hx0 : u.down.toFun (eX.inv.down.toFun x') = Y.zero := by
        rw [← hY1 (u.down.toFun _), cu, hX2, hx', eY.inv.down.map_zero]
      rcases h.2.2.2 (eX.inv.down.toFun x') hx0 with ⟨z, hz⟩
      exact ⟨eZ.hom.down.toFun z, by rw [← cw, hz, hX2]⟩

structure PtdSet where
  carrier : Type 0
  pt : carrier

structure PtdHom (X Y : PtdSet) where
  toFun : X.carrier → Y.carrier
  map_pt : toFun X.pt = Y.pt

inductive PtdCokerRel {X Y : PtdSet} (f : PtdHom X Y) : Y.carrier → Y.carrier → Prop
  | collapse (x : X.carrier) : PtdCokerRel f (f.toFun x) Y.pt

def PointedSetCat : PointedCatWithCokers.{1} where
  Obj := PtdSet
  Hom := fun X Y => ULift.{1} (PtdHom X Y)
  id := fun _ => ⟨{ toFun := fun x => x, map_pt := rfl }⟩
  comp := fun g f =>
    ⟨{ toFun := fun x => g.down.toFun (f.down.toFun x)
       map_pt := by rw [f.down.map_pt, g.down.map_pt] }⟩
  id_comp := fun f => by rcases f with ⟨⟨_, _⟩⟩; rfl
  comp_id := fun f => by rcases f with ⟨⟨_, _⟩⟩; rfl
  comp_assoc := fun h g f => by rcases h with ⟨⟨_, _⟩⟩; rcases g with ⟨⟨_, _⟩⟩; rcases f with ⟨⟨_, _⟩⟩; rfl
  zero := { carrier := PUnit, pt := PUnit.unit }
  toZero := fun _ => ⟨{ toFun := fun _ => PUnit.unit, map_pt := rfl }⟩
  fromZero := fun Y => ⟨{ toFun := fun _ => Y.pt, map_pt := rfl }⟩
  toZero_unique := fun f => by rcases f with ⟨⟨_, _⟩⟩; rfl
  fromZero_unique := fun f => by
    rcases f with ⟨⟨tf, mp⟩⟩
    congr 1; congr 1; funext x; cases x; exact mp
  cokerObj := fun f => { carrier := Quot (PtdCokerRel f.down), pt := Quot.mk _ _ }
  cokerPi := fun f => ⟨{ toFun := Quot.mk (PtdCokerRel f.down), map_pt := rfl }⟩
  coker_comp := fun f => by
    congr 1; congr 1; funext x; exact Quot.sound (PtdCokerRel.collapse x)
  cokerDesc := fun f g hg =>
    ⟨{ toFun := Quot.lift g.down.toFun (fun a b hr => by
         cases hr with
         | collapse x =>
           have hx := congrArg (fun m : ULift (PtdHom _ _) => m.down.toFun x) hg
           exact hx.trans g.down.map_pt.symm)
       map_pt := g.down.map_pt }⟩
  cokerDesc_comp := fun _ g _ => by rcases g with ⟨⟨_, _⟩⟩; rfl
  cokerDesc_unique := fun _ h1 h2 heq => by
    rcases h1 with ⟨⟨t1, m1⟩⟩
    rcases h2 with ⟨⟨t2, m2⟩⟩
    congr 1; congr 1; funext q
    exact Quot.ind (β := fun q => t1 q = t2 q) (fun y => congrArg (fun m : ULift (PtdHom _ _) => m.down.toFun y) heq) q

-- ============================================================================
-- 6. Main Theorem: Gluing Outer Functors Between Two Recollements (mo-473166)
-- ============================================================================

theorem main :
    -- (1) General Necessity for Any Two Triangulated Recollements:
    --     Any exact f2 commuting with all 6 recollement functors forces compatibility
    --     with both gluing functors (iL ∘ jR and iR ∘ jL).
    (∀ {T1 T2 T3 T1' T2' T3' : TriangulatedCat.{u}}
       (R : TriangulatedRecollement T1 T2 T3) (R' : TriangulatedRecollement T1' T2' T3')
       (f1 : ExactFunctor T1 T1') (f2 : ExactFunctor T2 T2') (f3 : ExactFunctor T3 T3'),
       TriangulatedRecollementCommutes R R' f1 f2 f3 →
       Nonempty (NatIso (f1.toFunctor.comp (R.iL.toFunctor.comp R.jR.toFunctor))
                        ((R'.iL.toFunctor.comp R'.jR.toFunctor).comp f3.toFunctor)) ∧
       Nonempty (NatIso (f1.toFunctor.comp (R.iR.toFunctor.comp R.jL.toFunctor))
                        ((R'.iR.toFunctor.comp R'.jL.toFunctor).comp f3.toFunctor))) ∧
    -- (2) Split Triangulated Recollement Existence & Universal Sufficiency:
    --     Every pair (T1, T3) forms a split triangulated recollement on T1 × T3,
    --     and every pair of exact outer functors (f1, f3) glues to an exact f2
    --     commuting with all 6 recollement functors.
    (∀ (T1 T3 T1' T3' : TriangulatedCat.{u}),
       ∃ (R : TriangulatedRecollement T1 (ProdTriangulatedCat T1 T3) T3)
         (R' : TriangulatedRecollement T1' (ProdTriangulatedCat T1' T3') T3'),
         Nonempty (NatIso (R.iL.toFunctor.comp R.jR.toFunctor)
                          (PointedCat.zeroFunctor T3.toPointedCat T1.toPointedCat)) ∧
         Nonempty (NatIso (R.iR.toFunctor.comp R.jL.toFunctor)
                          (PointedCat.zeroFunctor T3.toPointedCat T1.toPointedCat)) ∧
         ∀ (f1 : ExactFunctor T1 T1') (f3 : ExactFunctor T3 T3'),
           ∃ (f2 : ExactFunctor (ProdTriangulatedCat T1 T3) (ProdTriangulatedCat T1' T3')),
             TriangulatedRecollementCommutes R R' f1 f2 f3) ∧
    -- (3) Exact Necessary & Sufficient Criterion for Comma-Glued Recollements:
    --     For any pointed categories with cokernels and zero-preserving gluing functors Φ, Φ',
    --     GlueCat carries a 6-functor recollement with gluing functor iR ∘ jL ≅ Φ,
    --     and outer cokernel-preserving functors (f1, f3) glue to a 6-commuting f2
    --     if and only if f1 ∘ Φ ≅ Φ' ∘ f3.
    (∀ (C C' : PointedCatWithCokers.{u}) (D D' : PointedCat.{u})
       (Φ : Functor D.toSmallCat C.toSmallCat) (hΦ0 : PreservesZero Φ)
       (Φ' : Functor D'.toSmallCat C'.toSmallCat) (hΦ'0 : PreservesZero Φ'),
       ∃ (R : CatRecollement C.toPointedCat (GlueCat C D Φ hΦ0) D)
         (R' : CatRecollement C'.toPointedCat (GlueCat C' D' Φ' hΦ'0) D'),
         Nonempty (NatIso (R.iR.comp R.jL) Φ) ∧
         Nonempty (NatIso (R'.iR.comp R'.jL) Φ') ∧
         ∀ (f1 : Functor C.toSmallCat C'.toSmallCat) (hf1 : PreservesCokers f1)
           (f3 : Functor D.toSmallCat D'.toSmallCat) (hf3 : PreservesZero f3),
           (∃ (f2 : Functor (GlueCat C D Φ hΦ0).toSmallCat (GlueCat C' D' Φ' hΦ'0).toSmallCat),
              CatRecollementCommutes R R' f1 f2 f3) ↔
           Nonempty (NatIso (f1.comp Φ) (Φ'.comp f3))) ∧
    -- (4) Concrete Non-Degenerate Positive & Negative Witnesses:
    --     (a) F2TriangulatedCat is non-trivial (F2One ≇ F2Zero) and supports a split
    --         triangulated recollement with glued identity functor;
    --     (b) On PointedSetCat, GlueCat(Id) is genuinely non-split (iR ∘ jL ≇ 0) and
    --         (Id, Id) glues to a 6-commuting f2;
    --     (c) Between split GlueCat(0) and non-split GlueCat(Id), outer functors (Id, Id)
    --         admit NO 6-commuting f2 (gluing compatibility is strictly necessary).
    ((¬ Nonempty (CatIso (C := F2TriangulatedCat.toSmallCat) F2One F2Zero)) ∧
     (∃ (R0 : CatRecollement PointedSetCat.toPointedCat
                (GlueCat PointedSetCat PointedSetCat.toPointedCat
                  (PointedCat.zeroFunctor PointedSetCat.toPointedCat PointedSetCat.toPointedCat)
                  ⟨{ hom := PointedSetCat.id _, inv := PointedSetCat.id _,
                     inv_hom := rfl, hom_inv := rfl }⟩)
                PointedSetCat.toPointedCat)
        (R1 : CatRecollement PointedSetCat.toPointedCat
                (GlueCat PointedSetCat PointedSetCat.toPointedCat
                  (Functor.idFun PointedSetCat.toSmallCat)
                  ⟨{ hom := PointedSetCat.id _, inv := PointedSetCat.id _,
                     inv_hom := rfl, hom_inv := rfl }⟩)
                PointedSetCat.toPointedCat),
        (¬ Nonempty (NatIso (R1.iR.comp R1.jL)
              (PointedCat.zeroFunctor PointedSetCat.toPointedCat PointedSetCat.toPointedCat))) ∧
        (∃ f2, CatRecollementCommutes R1 R1
              (Functor.idFun PointedSetCat.toSmallCat) f2
              (Functor.idFun PointedSetCat.toSmallCat)) ∧
        (¬ ∃ f2, CatRecollementCommutes R0 R1
              (Functor.idFun PointedSetCat.toSmallCat) f2
              (Functor.idFun PointedSetCat.toSmallCat)))) := by
  sorry

end OMA.S_mo_473166
