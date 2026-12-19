import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_242915

/-!
# MathOverflow 242915: Criterion for an equalizer to be a homotopy equalizer in spaces

Working in the canonical model structure on Cat (the 1-truncated model of spaces
cited in the MathOverflow discussion, where weak equivalences are equivalences of
categories, fibrations are isofibrations, strict equalizers are strict equalizers
in Cat, and homotopy equalizers are iso-inserters hEq(F, G)):

1. Exact necessary and sufficient criterion: the canonical comparison functor
   iota : Eq(F, G) -> hEq(F, G) is an equivalence of categories iff (F, G) admits
   cloven equalizer iso-lifting (weakening the pairing fibration condition).
2. Pairing fibration criterion: if <F, G> : X -> Y x Y is a cloven isofibration,
   then iota : Eq(F, G) -> hEq(F, G) is an equivalence.
3. Pullback-as-equalizer criterion (OP observation): for k : Z -> Y and l : W -> Y,
   if k alone is a cloven isofibration, then iota for (k o pi_1, l o pi_2) is an
   equivalence, together with a concrete witness where k x l is NOT an isofibration.
4. Both-fibrations counterexample (MO answer): on the walking isomorphism I with
   F = Id_I and G = swap_I, both F and G are category isomorphisms (hence acyclic
   cloven isofibrations), hEq(F, G) is equivalent to the terminal category 1,
   Eq(F, G) is empty, and iota is NOT an equivalence.
5. Neither-fibration positive witness: concrete F, G : 1 -> I where neither F nor G
   is an isofibration, yet iota : Eq(F, G) -> hEq(F, G) IS an equivalence.
-/

/-- A small category (living in Type 0). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom x y → Hom y z → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id y) = f
  comp_assoc : ∀ {w x y z : Obj} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)

/-- An isomorphism in a small category. -/
structure CatIso (C : SmallCat) (x y : C.Obj) where
  hom : C.Hom x y
  inv : C.Hom y x
  hom_inv : C.comp hom inv = C.id x
  inv_hom : C.comp inv hom = C.id y

def catIsoRefl (C : SmallCat) (x : C.Obj) : CatIso C x x where
  hom := C.id x
  inv := C.id x
  hom_inv := C.id_comp (C.id x)
  inv_hom := C.id_comp (C.id x)

def catIsoSymm {C : SmallCat} {x y : C.Obj} (e : CatIso C x y) : CatIso C y x where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

def catIsoTrans {C : SmallCat} {x y z : C.Obj}
    (e1 : CatIso C x y) (e2 : CatIso C y z) : CatIso C x z where
  hom := C.comp e1.hom e2.hom
  inv := C.comp e2.inv e1.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e2.hom e2.inv e1.inv, e2.hom_inv, C.id_comp, e1.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e1.inv e1.hom e2.hom, e1.inv_hom, C.id_comp, e2.inv_hom]

def eqToIso {C : SmallCat} {x y : C.Obj} (h : x = y) : CatIso C x y :=
  h ▸ catIsoRefl C x

/-- A functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : {x y : C.Obj} → C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x : C.Obj, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z : C.Obj} (f : C.Hom x y) (g : C.Hom y z),
    map (C.comp f g) = D.comp (map f) (map g)

def idFunctor (C : SmallCat) : CatFunctor C C where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def compFunctor {C D E : SmallCat} (F : CatFunctor C D) (G : CatFunctor D E) :
    CatFunctor C E where
  obj := fun x => G.obj (F.obj x)
  map := fun f => G.map (F.map f)
  map_id := fun x => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

def mapIso {C D : SmallCat} (F : CatFunctor C D) {x y : C.Obj} (e : CatIso C x y) :
    CatIso D (F.obj x) (F.obj y) where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]

/-- A natural isomorphism between two functors. -/
structure NatIso {C D : SmallCat} (F G : CatFunctor C D) where
  app : (x : C.Obj) → CatIso D (F.obj x) (G.obj x)
  naturality : ∀ {x y : C.Obj} (f : C.Hom x y),
    D.comp (F.map f) (app y).hom = D.comp (app x).hom (G.map f)

/-- Witness that a specific functor F : C -> D is an equivalence of categories
    (a weak equivalence in the canonical model structure on Cat). -/
structure IsCatEquiv {C D : SmallCat} (F : CatFunctor C D) where
  inv : CatFunctor D C
  unit : NatIso (idFunctor C) (compFunctor F inv)
  counit : NatIso (compFunctor inv F) (idFunctor D)

/-- Witness that a functor F : C -> D is a strict isomorphism of categories. -/
structure IsCatIso {C D : SmallCat} (F : CatFunctor C D) where
  inv : CatFunctor D C
  left_inv_obj : ∀ x, inv.obj (F.obj x) = x
  right_inv_obj : ∀ y, F.obj (inv.obj y) = y
  left_inv_hom : ∀ {x y} (f : C.Hom x y),
    C.comp (eqToIso (left_inv_obj x)).inv (C.comp (inv.map (F.map f)) (eqToIso (left_inv_obj y)).hom) = f
  right_inv_hom : ∀ {x y} (g : D.Hom x y),
    D.comp (eqToIso (right_inv_obj x)).inv (D.comp (F.map (inv.map g)) (eqToIso (right_inv_obj y)).hom) = g

/-- Cloven isofibration in Cat: every isomorphism P(x) ~= b in D lifts to an
    isomorphism x ~= x' in C with P(x') = b and P(lift) = alpha. -/
structure ClovenIsofibration {C D : SmallCat} (P : CatFunctor C D) where
  liftObj : (x : C.Obj) → (b : D.Obj) → CatIso D (P.obj x) b → C.Obj
  liftObj_eq : ∀ (x : C.Obj) (b : D.Obj) (α : CatIso D (P.obj x) b),
    P.obj (liftObj x b α) = b
  liftIso : ∀ (x : C.Obj) (b : D.Obj) (α : CatIso D (P.obj x) b),
    CatIso C x (liftObj x b α)
  liftIso_map : ∀ (x : C.Obj) (b : D.Obj) (α : CatIso D (P.obj x) b),
    D.comp (P.map (liftIso x b α).hom) (eqToIso (liftObj_eq x b α)).hom = α.hom

/-- Product category C x D. -/
def prodCat (C D : SmallCat) : SmallCat where
  Obj := C.Obj × D.Obj
  Hom := fun x y => C.Hom x.1 y.1 × D.Hom x.2 y.2
  id := fun x => (C.id x.1, D.id x.2)
  comp := fun f g => (C.comp f.1 g.1, D.comp f.2 g.2)
  id_comp := fun f => Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_id := fun f => Prod.ext (C.comp_id f.1) (D.comp_id f.2)
  comp_assoc := fun f g h => Prod.ext (C.comp_assoc f.1 g.1 h.1) (D.comp_assoc f.2 g.2 h.2)

def fstFunctor (C D : SmallCat) : CatFunctor (prodCat C D) C where
  obj := Prod.fst
  map := Prod.fst
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def sndFunctor (C D : SmallCat) : CatFunctor (prodCat C D) D where
  obj := Prod.snd
  map := Prod.snd
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Pairing functor <F, G> : X -> Y x Y. -/
def pairFunctor {X Y : SmallCat} (F G : CatFunctor X Y) :
    CatFunctor X (prodCat Y Y) where
  obj := fun x => (F.obj x, G.obj x)
  map := fun u => (F.map u, G.map u)
  map_id := fun x => Prod.ext (F.map_id x) (G.map_id x)
  map_comp := fun u v => Prod.ext (F.map_comp u v) (G.map_comp u v)

/-- Product functor k x l : Z x W -> Y x Y. -/
def prodMapFunctor {Z W Y : SmallCat} (k : CatFunctor Z Y) (l : CatFunctor W Y) :
    CatFunctor (prodCat Z W) (prodCat Y Y) :=
  pairFunctor (compFunctor (fstFunctor Z W) k) (compFunctor (sndFunctor Z W) l)

/-! ## Strict Equalizer Eq(F, G) and Homotopy Equalizer (Iso-Inserter) hEq(F, G) -/

/-- Objects of the strict equalizer Eq(F, G). -/
structure StrictEqObj {X Y : SmallCat} (F G : CatFunctor X Y) where
  val : X.Obj
  eq : F.obj val = G.obj val

/-- Morphisms of the strict equalizer Eq(F, G): morphisms u in X such that
    F(u) and G(u) agree along the object equalities. -/
structure StrictEqHom {X Y : SmallCat} {F G : CatFunctor X Y}
    (a b : StrictEqObj F G) where
  hom : X.Hom a.val b.val
  comm : Y.comp (F.map hom) (eqToIso b.eq).hom = Y.comp (eqToIso a.eq).hom (G.map hom)

def strictEqCat {X Y : SmallCat} (F G : CatFunctor X Y) : SmallCat where
  Obj := StrictEqObj F G
  Hom := StrictEqHom
  id := fun a => ⟨X.id a.val, by
    rw [F.map_id, G.map_id, Y.id_comp, Y.comp_id]⟩
  comp := fun u v => ⟨X.comp u.hom v.hom, by
    rw [F.map_comp, G.map_comp, Y.comp_assoc, v.comm, ← Y.comp_assoc, u.comm, Y.comp_assoc]⟩
  id_comp := fun u => by cases u; simp [X.id_comp]
  comp_id := fun u => by cases u; simp [X.comp_id]
  comp_assoc := fun u v w => by cases u; cases v; cases w; simp [X.comp_assoc]

/-- Objects of the homotopy equalizer (iso-inserter) hEq(F, G). -/
structure HomotopyEqObj {X Y : SmallCat} (F G : CatFunctor X Y) where
  val : X.Obj
  iso : CatIso Y (F.obj val) (G.obj val)

/-- Morphisms of the homotopy equalizer hEq(F, G). -/
structure HomotopyEqHom {X Y : SmallCat} {F G : CatFunctor X Y}
    (a b : HomotopyEqObj F G) where
  hom : X.Hom a.val b.val
  comm : Y.comp (F.map hom) b.iso.hom = Y.comp a.iso.hom (G.map hom)

def homotopyEqCat {X Y : SmallCat} (F G : CatFunctor X Y) : SmallCat where
  Obj := HomotopyEqObj F G
  Hom := HomotopyEqHom
  id := fun a => ⟨X.id a.val, by
    rw [F.map_id, G.map_id, Y.id_comp, Y.comp_id]⟩
  comp := fun u v => ⟨X.comp u.hom v.hom, by
    rw [F.map_comp, G.map_comp, Y.comp_assoc, v.comm, ← Y.comp_assoc, u.comm, Y.comp_assoc]⟩
  id_comp := fun u => by cases u; simp [X.id_comp]
  comp_id := fun u => by cases u; simp [X.comp_id]
  comp_assoc := fun u v w => by cases u; cases v; cases w; simp [X.comp_assoc]

/-- The canonical comparison functor iota : Eq(F, G) -> hEq(F, G). -/
def eqToHomotopyEq {X Y : SmallCat} (F G : CatFunctor X Y) :
    CatFunctor (strictEqCat F G) (homotopyEqCat F G) where
  obj := fun a => ⟨a.val, eqToIso a.eq⟩
  map := fun u => ⟨u.hom, u.comm⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The exact weaker lifting criterion (cloven equalizer iso-lifting):
    every object (x, alpha : F x ~= G x) of hEq(F, G) is isomorphic in hEq(F, G)
    to an object in the strict equalizer Eq(F, G). -/
structure ClovenEqIsoLifting {X Y : SmallCat} (F G : CatFunctor X Y) where
  liftObj : (a : HomotopyEqObj F G) → StrictEqObj F G
  liftIso : (a : HomotopyEqObj F G) → CatIso X a.val (liftObj a).val
  liftComm : ∀ (a : HomotopyEqObj F G),
    Y.comp (F.map (liftIso a).hom) (eqToIso (liftObj a).eq).hom =
    Y.comp a.iso.hom (G.map (liftIso a).hom)

/-! ## Concrete categories: terminal category 1 and walking isomorphism I -/

/-- Terminal category 1 (contractible). -/
def unitCat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The walking isomorphism I: two objects (false, true) with a unique isomorphism
    between any two objects (contractible, equivalent to 1). -/
def walkingIsoCat : SmallCat where
  Obj := Bool
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The non-trivial automorphism swap : I -> I exchanging false and true. -/
def swapWalkingIso : CatFunctor walkingIsoCat walkingIsoCat where
  obj := Bool.not
  map := fun _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The constant functor 1 -> I picking false. -/
def falsePoint : CatFunctor unitCat walkingIsoCat where
  obj := fun _ => false
  map := fun _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-! ## The five core theorems bound into main -/

/-- 1. Exact necessary and sufficient criterion:
       iota : Eq(F, G) -> hEq(F, G) is an equivalence of categories iff (F, G)
       satisfies cloven equalizer iso-lifting. -/
def ExactCriterion : Prop :=
  ∀ (X Y : SmallCat) (F G : CatFunctor X Y),
    Nonempty (IsCatEquiv (eqToHomotopyEq F G)) ↔ Nonempty (ClovenEqIsoLifting F G)

/-- 2. OP pairing criterion:
       If <F, G> : X -> Y x Y is a cloven isofibration, then iota : Eq(F, G) -> hEq(F, G)
       is an equivalence of categories. -/
def PairingFibrationCriterion : Prop :=
  ∀ (X Y : SmallCat) (F G : CatFunctor X Y),
    Nonempty (ClovenIsofibration (pairFunctor F G)) →
    Nonempty (IsCatEquiv (eqToHomotopyEq F G))

/-- 3. OP pullback-as-equalizer criterion + strict separation from pairing fibration:
       (a) For k : Z -> Y and l : W -> Y, if k alone is a cloven isofibration,
           then iota for (k o pi_1, l o pi_2) is an equivalence of categories.
       (b) There exist concrete k, l where k is a cloven isofibration and iota is
           an equivalence, yet k x l is NOT a cloven isofibration. -/
def PullbackOneFibrationTheorem : Prop :=
  (∀ (Z W Y : SmallCat) (k : CatFunctor Z Y) (l : CatFunctor W Y),
    Nonempty (ClovenIsofibration k) →
    Nonempty (IsCatEquiv (eqToHomotopyEq
      (compFunctor (fstFunctor Z W) k) (compFunctor (sndFunctor Z W) l)))) ∧
  (∃ (Z W Y : SmallCat) (k : CatFunctor Z Y) (l : CatFunctor W Y),
    Nonempty (ClovenIsofibration k) ∧
    IsEmpty (ClovenIsofibration (prodMapFunctor k l)) ∧
    Nonempty (IsCatEquiv (eqToHomotopyEq
      (compFunctor (fstFunctor Z W) k) (compFunctor (sndFunctor Z W) l))))

/-- 4. MO answer counterexample (both F and G being acyclic fibrations / isomorphisms
       is NOT sufficient):
       On the walking isomorphism I with F = Id_I and G = swap_I:
       - Both F and G are strict category isomorphisms and cloven isofibrations,
       - hEq(F, G) is contractible (equivalent to 1),
       - Eq(F, G) is empty, and
       - iota : Eq(F, G) -> hEq(F, G) is NOT an equivalence of categories. -/
def BothAcyclicFibrationsCounterexample : Prop :=
  let F := idFunctor walkingIsoCat
  let G := swapWalkingIso
  Nonempty (IsCatIso F) ∧
  Nonempty (IsCatIso G) ∧
  Nonempty (ClovenIsofibration F) ∧
  Nonempty (ClovenIsofibration G) ∧
  (∃ E : CatFunctor (homotopyEqCat F G) unitCat, Nonempty (IsCatEquiv E)) ∧
  IsEmpty (strictEqCat F G).Obj ∧
  IsEmpty (IsCatEquiv (eqToHomotopyEq F G))

/-- 5. Neither-fibration positive witness:
       There exist F, G : X -> Y such that NEITHER F NOR G is a cloven isofibration,
       yet iota : Eq(F, G) -> hEq(F, G) IS an equivalence of categories. -/
def NeitherFibrationPositiveWitness : Prop :=
  ∃ (X Y : SmallCat) (F G : CatFunctor X Y),
    IsEmpty (ClovenIsofibration F) ∧
    IsEmpty (ClovenIsofibration G) ∧
    Nonempty (IsCatEquiv (eqToHomotopyEq F G))

/-- Main theorem for MathOverflow 242915 combining all five results. -/
theorem main :
    ExactCriterion ∧
    PairingFibrationCriterion ∧
    PullbackOneFibrationTheorem ∧
    BothAcyclicFibrationsCounterexample ∧
    NeitherFibrationPositiveWitness := by
  sorry

end OMA.S_mo_242915
