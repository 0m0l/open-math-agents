import Mathlib.Logic.Equiv.Defs

/-!
# Cubical Model Categories (MO-243323)

Formalizes the theory of model categories enriched, tensored, and cotensored over a
monoidal/presheaf model category (such as cubical sets), Hirschhorn axioms M6 and M7,
and the geometric obstruction distinguishing the Cartesian product from the Day
geometric product on cubical sets:

1. Constructive canonical equivalences of lifting problems under Hirschhorn M6
   (pushout-product vs. pullback-hom vs. pullback-cotensor).
2. Three-way equivalence of Hirschhorn axiom M7 in its pushout-product, pullback-hom,
   and pullback-cotensor forms.
3. Fibrancy and homotopy invariance of enriched homotopy function spaces
   `homObj X Y` for cofibrant `X` and fibrant `Y` directly from M6 and M7.
4. Explicit box category `boxCat` and cubical sets `CubicalSet`, proving that
   `stdCube 1 x stdCube 1` has 9 one-cubes whereas `stdCube 2` has 8 one-cubes, so
   the Cartesian product is not isomorphic to the geometric 2-cube.
5. Non-degenerate positive and negative model category witnesses verifying M6 + M7
   consistency and the necessity of M7 for fibrant enriched homs.
-/

namespace OMA.S_mo_243323

structure SmallCat where
  Obj : Type
  Hom : Obj -> Obj -> Type
  id : (A : Obj) -> Hom A A
  comp : {A B C : Obj} -> Hom B C -> Hom A B -> Hom A C
  id_comp : {A B : Obj} -> (f : Hom A B) -> comp (id B) f = f
  comp_id : {A B : Obj} -> (f : Hom A B) -> comp f (id A) = f
  comp_assoc : {A B C D : Obj} -> (h : Hom C D) -> (g : Hom B C) -> (f : Hom A B) ->
    comp h (comp g f) = comp (comp h g) f

structure IsInitial (C : SmallCat) (I : C.Obj) where
  fromInit : (A : C.Obj) -> C.Hom I A
  uniq : {A : C.Obj} -> (f : C.Hom I A) -> f = fromInit A

structure HasInitial (C : SmallCat) where
  obj : C.Obj
  isInitial : IsInitial C obj

structure IsTerminal (C : SmallCat) (T : C.Obj) where
  toTerm : (A : C.Obj) -> C.Hom A T
  uniq : {A : C.Obj} -> (f : C.Hom A T) -> f = toTerm A

structure HasTerminal (C : SmallCat) where
  obj : C.Obj
  isTerminal : IsTerminal C obj

structure IsPushout (C : SmallCat) {A B D P : C.Obj}
    (f : C.Hom A B) (g : C.Hom A D) (i1 : C.Hom B P) (i2 : C.Hom D P) where
  comm : C.comp i1 f = C.comp i2 g
  desc : {Z : C.Obj} -> (u : C.Hom B Z) -> (v : C.Hom D Z) ->
    C.comp u f = C.comp v g -> C.Hom P Z
  desc_left : {Z : C.Obj} -> (u : C.Hom B Z) -> (v : C.Hom D Z) ->
    (h : C.comp u f = C.comp v g) -> C.comp (desc u v h) i1 = u
  desc_right : {Z : C.Obj} -> (u : C.Hom B Z) -> (v : C.Hom D Z) ->
    (h : C.comp u f = C.comp v g) -> C.comp (desc u v h) i2 = v
  uniq : {Z : C.Obj} -> (u : C.Hom B Z) -> (v : C.Hom D Z) ->
    (h : C.comp u f = C.comp v g) -> (m : C.Hom P Z) ->
    C.comp m i1 = u -> C.comp m i2 = v -> m = desc u v h

structure PushoutSquare (C : SmallCat) {A B D : C.Obj}
    (f : C.Hom A B) (g : C.Hom A D) where
  apex : C.Obj
  inl : C.Hom B apex
  inr : C.Hom D apex
  isPushout : IsPushout C f g inl inr

structure IsPullback (C : SmallCat) {A B D Q : C.Obj}
    (f : C.Hom A D) (g : C.Hom B D) (p1 : C.Hom Q A) (p2 : C.Hom Q B) where
  comm : C.comp f p1 = C.comp g p2
  lift : {Z : C.Obj} -> (u : C.Hom Z A) -> (v : C.Hom Z B) ->
    C.comp f u = C.comp g v -> C.Hom Z Q
  lift_left : {Z : C.Obj} -> (u : C.Hom Z A) -> (v : C.Hom Z B) ->
    (h : C.comp f u = C.comp g v) -> C.comp p1 (lift u v h) = u
  lift_right : {Z : C.Obj} -> (u : C.Hom Z A) -> (v : C.Hom Z B) ->
    (h : C.comp f u = C.comp g v) -> C.comp p2 (lift u v h) = v
  uniq : {Z : C.Obj} -> (u : C.Hom Z A) -> (v : C.Hom Z B) ->
    (h : C.comp f u = C.comp g v) -> (m : C.Hom Z Q) ->
    C.comp p1 m = u -> C.comp p2 m = v -> m = lift u v h

structure PullbackSquare (C : SmallCat) {A B D : C.Obj}
    (f : C.Hom A D) (g : C.Hom B D) where
  apex : C.Obj
  fst : C.Hom apex A
  snd : C.Hom apex B
  isPullback : IsPullback C f g fst snd

def HasPushouts (C : SmallCat) : Prop :=
  ∀ {A B D : C.Obj} (f : C.Hom A B) (g : C.Hom A D), Nonempty (PushoutSquare C f g)

def HasPullbacks (C : SmallCat) : Prop :=
  ∀ {A B D : C.Obj} (f : C.Hom A D) (g : C.Hom B D), Nonempty (PullbackSquare C f g)

structure LiftingProblem (C : SmallCat) {A B X Y : C.Obj}
    (f : C.Hom A B) (g : C.Hom X Y) where
  top : C.Hom A X
  bot : C.Hom B Y
  comm : C.comp g top = C.comp bot f

structure LiftSolution (C : SmallCat) {A B X Y : C.Obj}
    {f : C.Hom A B} {g : C.Hom X Y} (prob : LiftingProblem C f g) where
  diag : C.Hom B X
  top_comm : C.comp diag f = prob.top
  bot_comm : C.comp g diag = prob.bot

def HasLLP (C : SmallCat) {A B X Y : C.Obj} (f : C.Hom A B) (g : C.Hom X Y) : Prop :=
  ∀ (prob : LiftingProblem C f g), Nonempty (LiftSolution C prob)

structure WFS (C : SmallCat) where
  L : {A B : C.Obj} -> C.Hom A B -> Prop
  R : {A B : C.Obj} -> C.Hom A B -> Prop
  left_char : ∀ {A B : C.Obj} (f : C.Hom A B),
    L f ↔ (∀ {X Y : C.Obj} (g : C.Hom X Y), R g -> HasLLP C f g)
  right_char : ∀ {X Y : C.Obj} (g : C.Hom X Y),
    R g ↔ (∀ {A B : C.Obj} (f : C.Hom A B), L f -> HasLLP C f g)
  factor : ∀ {A B : C.Obj} (f : C.Hom A B),
    ∃ (Z : C.Obj) (l : C.Hom A Z) (r : C.Hom Z B), L l ∧ R r ∧ C.comp r l = f

structure ModelCat (C : SmallCat) where
  Cof : {A B : C.Obj} -> C.Hom A B -> Prop
  Fib : {A B : C.Obj} -> C.Hom A B -> Prop
  WE : {A B : C.Obj} -> C.Hom A B -> Prop
  init : HasInitial C
  term : HasTerminal C
  wfs_cof_tfib : WFS C
  wfs_tcof_fib : WFS C
  cof_eq : ∀ {A B : C.Obj} (f : C.Hom A B), wfs_cof_tfib.L f ↔ Cof f
  tfib_eq : ∀ {A B : C.Obj} (f : C.Hom A B), wfs_cof_tfib.R f ↔ (Fib f ∧ WE f)
  tcof_eq : ∀ {A B : C.Obj} (f : C.Hom A B), wfs_tcof_fib.L f ↔ (Cof f ∧ WE f)
  fib_eq : ∀ {A B : C.Obj} (f : C.Hom A B), wfs_tcof_fib.R f ↔ Fib f
  we_id : ∀ (A : C.Obj), WE (C.id A)
  we_comp : ∀ {A B D : C.Obj} (g : C.Hom B D) (f : C.Hom A B),
    WE f -> WE g -> WE (C.comp g f)
  we_left_cancel : ∀ {A B D : C.Obj} (g : C.Hom B D) (f : C.Hom A B),
    WE g -> WE (C.comp g f) -> WE f
  we_right_cancel : ∀ {A B D : C.Obj} (g : C.Hom B D) (f : C.Hom A B),
    WE f -> WE (C.comp g f) -> WE g

def IsCofibrant {C : SmallCat} (M : ModelCat C) (X : C.Obj) : Prop :=
  M.Cof (M.init.isInitial.fromInit X)

def IsFibrant {C : SmallCat} (M : ModelCat C) (Y : C.Obj) : Prop :=
  M.Fib (M.term.isTerminal.toTerm Y)

/-- Hirschhorn axiom M6: two-variable adjunction relating tensor, enriched hom,
    and cotensor over a category `V`. -/
structure EnrichedM6 (V M : SmallCat) where
  tensObj : M.Obj -> V.Obj -> M.Obj
  tensMapL : {A B : M.Obj} -> M.Hom A B -> (K : V.Obj) -> M.Hom (tensObj A K) (tensObj B K)
  tensMapR : (A : M.Obj) -> {K L : V.Obj} -> V.Hom K L -> M.Hom (tensObj A K) (tensObj A L)
  tens_id_L : ∀ (A : M.Obj) (K : V.Obj), tensMapL (M.id A) K = M.id (tensObj A K)
  tens_comp_L : ∀ {A B C : M.Obj} (g : M.Hom B C) (f : M.Hom A B) (K : V.Obj),
    tensMapL (M.comp g f) K = M.comp (tensMapL g K) (tensMapL f K)
  tens_id_R : ∀ (A : M.Obj) (K : V.Obj), tensMapR A (V.id K) = M.id (tensObj A K)
  tens_comp_R : ∀ (A : M.Obj) {K L N : V.Obj} (g : V.Hom L N) (f : V.Hom K L),
    tensMapR A (V.comp g f) = M.comp (tensMapR A g) (tensMapR A f)
  tens_interchange : ∀ {A B : M.Obj} (f : M.Hom A B) {K L : V.Obj} (g : V.Hom K L),
    M.comp (tensMapL f L) (tensMapR A g) = M.comp (tensMapR B g) (tensMapL f K)

  homObj : M.Obj -> M.Obj -> V.Obj
  homMapL : {A B : M.Obj} -> M.Hom A B -> (X : M.Obj) -> V.Hom (homObj B X) (homObj A X)
  homMapR : (A : M.Obj) -> {X Y : M.Obj} -> M.Hom X Y -> V.Hom (homObj A X) (homObj A Y)
  hom_id_L : ∀ (A X : M.Obj), homMapL (M.id A) X = V.id (homObj A X)
  hom_comp_L : ∀ {A B C : M.Obj} (g : M.Hom B C) (f : M.Hom A B) (X : M.Obj),
    homMapL (M.comp g f) X = V.comp (homMapL f X) (homMapL g X)
  hom_id_R : ∀ (A X : M.Obj), homMapR A (M.id X) = V.id (homObj A X)
  hom_comp_R : ∀ (A : M.Obj) {X Y Z : M.Obj} (g : M.Hom Y Z) (f : M.Hom X Y),
    homMapR A (M.comp g f) = V.comp (homMapR A g) (homMapR A f)
  hom_interchange : ∀ {A B : M.Obj} (f : M.Hom A B) {X Y : M.Obj} (g : M.Hom X Y),
    V.comp (homMapL f Y) (homMapR B g) = V.comp (homMapR A g) (homMapL f X)

  cotObj : M.Obj -> V.Obj -> M.Obj
  cotMapL : {X Y : M.Obj} -> M.Hom X Y -> (K : V.Obj) -> M.Hom (cotObj X K) (cotObj Y K)
  cotMapR : (X : M.Obj) -> {K L : V.Obj} -> V.Hom K L -> M.Hom (cotObj X L) (cotObj X K)
  cot_id_L : ∀ (X : M.Obj) (K : V.Obj), cotMapL (M.id X) K = M.id (cotObj X K)
  cot_comp_L : ∀ {X Y Z : M.Obj} (g : M.Hom Y Z) (f : M.Hom X Y) (K : V.Obj),
    cotMapL (M.comp g f) K = M.comp (cotMapL g K) (cotMapL f K)
  cot_id_R : ∀ (X : M.Obj) (K : V.Obj), cotMapR X (V.id K) = M.id (cotObj X K)
  cot_comp_R : ∀ (X : M.Obj) {K L N : V.Obj} (g : V.Hom L N) (f : V.Hom K L),
    cotMapR X (V.comp g f) = M.comp (cotMapR X f) (cotMapR X g)
  cot_interchange : ∀ {X Y : M.Obj} (f : M.Hom X Y) {K L : V.Obj} (g : V.Hom K L),
    M.comp (cotMapL f K) (cotMapR X g) = M.comp (cotMapR Y g) (cotMapL f L)

  adjTensHom : (X Y : M.Obj) -> (K : V.Obj) ->
    M.Hom (tensObj X K) Y ≃ V.Hom K (homObj X Y)
  adjTensHom_nat_X : ∀ {X X' Y : M.Obj} {K : V.Obj} (f : M.Hom X X') (u : M.Hom (tensObj X' K) Y),
    adjTensHom X Y K (M.comp u (tensMapL f K)) = V.comp (homMapL f Y) (adjTensHom X' Y K u)
  adjTensHom_nat_Y : ∀ {X Y Y' : M.Obj} {K : V.Obj} (g : M.Hom Y Y') (u : M.Hom (tensObj X K) Y),
    adjTensHom X Y' K (M.comp g u) = V.comp (homMapR X g) (adjTensHom X Y K u)
  adjTensHom_nat_K : ∀ {X Y : M.Obj} {K K' : V.Obj} (h : V.Hom K K') (u : M.Hom (tensObj X K') Y),
    adjTensHom X Y K (M.comp u (tensMapR X h)) = V.comp (adjTensHom X Y K' u) h

  adjTensCot : (X Y : M.Obj) -> (K : V.Obj) ->
    M.Hom (tensObj X K) Y ≃ M.Hom X (cotObj Y K)
  adjTensCot_nat_X : ∀ {X X' Y : M.Obj} {K : V.Obj} (f : M.Hom X X') (u : M.Hom (tensObj X' K) Y),
    adjTensCot X Y K (M.comp u (tensMapL f K)) = M.comp (adjTensCot X' Y K u) f
  adjTensCot_nat_Y : ∀ {X Y Y' : M.Obj} {K : V.Obj} (g : M.Hom Y Y') (u : M.Hom (tensObj X K) Y),
    adjTensCot X Y' K (M.comp g u) = M.comp (cotMapL g K) (adjTensCot X Y K u)
  adjTensCot_nat_K : ∀ {X Y : M.Obj} {K K' : V.Obj} (h : V.Hom K K') (u : M.Hom (tensObj X K') Y),
    adjTensCot X Y K (M.comp u (tensMapR X h)) = M.comp (cotMapR Y h) (adjTensCot X Y K' u)

def pushoutProdMap {V M : SmallCat} (E : EnrichedM6 V M)
    {A B : M.Obj} (i : M.Hom A B) {K L : V.Obj} (j : V.Hom K L)
    (po : PushoutSquare M (E.tensMapR A j) (E.tensMapL i K)) :
    M.Hom po.apex (E.tensObj B L) :=
  po.isPushout.desc (E.tensMapL i L) (E.tensMapR B j) (E.tens_interchange i j)

def pullbackHomMap {V M : SmallCat} (E : EnrichedM6 V M)
    {A B X Y : M.Obj} (i : M.Hom A B) (p : M.Hom X Y)
    (pb : PullbackSquare V (E.homMapR A p) (E.homMapL i Y)) :
    V.Hom (E.homObj B X) pb.apex :=
  pb.isPullback.lift (E.homMapL i X) (E.homMapR B p) (E.hom_interchange i p).symm

def pullbackCotMap {V M : SmallCat} (E : EnrichedM6 V M)
    {K L : V.Obj} (j : V.Hom K L) {X Y : M.Obj} (p : M.Hom X Y)
    (pb : PullbackSquare M (E.cotMapL p K) (E.cotMapR Y j)) :
    M.Hom (E.cotObj X L) pb.apex :=
  pb.isPullback.lift (E.cotMapR X j) (E.cotMapL p L) (E.cot_interchange p j)

def SatisfiesM7_PushoutProd {V M : SmallCat} (MV : ModelCat V) (MM : ModelCat M)
    (E : EnrichedM6 V M) : Prop :=
  ∀ {A B : M.Obj} (i : M.Hom A B) {K L : V.Obj} (j : V.Hom K L)
    (po : PushoutSquare M (E.tensMapR A j) (E.tensMapL i K)),
    MM.Cof i -> MV.Cof j ->
    MM.Cof (pushoutProdMap E i j po) ∧
    ((MM.WE i ∨ MV.WE j) -> MM.WE (pushoutProdMap E i j po))

def SatisfiesM7_PullbackHom {V M : SmallCat} (MV : ModelCat V) (MM : ModelCat M)
    (E : EnrichedM6 V M) : Prop :=
  ∀ {A B X Y : M.Obj} (i : M.Hom A B) (p : M.Hom X Y)
    (pb : PullbackSquare V (E.homMapR A p) (E.homMapL i Y)),
    MM.Cof i -> MM.Fib p ->
    MV.Fib (pullbackHomMap E i p pb) ∧
    ((MM.WE i ∨ MM.WE p) -> MV.WE (pullbackHomMap E i p pb))

def SatisfiesM7_PullbackCot {V M : SmallCat} (MV : ModelCat V) (MM : ModelCat M)
    (E : EnrichedM6 V M) : Prop :=
  ∀ {K L : V.Obj} (j : V.Hom K L) {X Y : M.Obj} (p : M.Hom X Y)
    (pb : PullbackSquare M (E.cotMapL p K) (E.cotMapR Y j)),
    MV.Cof j -> MM.Fib p ->
    MM.Fib (pullbackCotMap E j p pb) ∧
    ((MV.WE j ∨ MM.WE p) -> MM.WE (pullbackCotMap E j p pb))

/-! ## The Box Category and Cubical Sets -/

/-- Morphisms in the standard minimal box category (faces and degeneracies,
    strictly order-preserving on non-constant coordinates, no diagonals or symmetries). -/
structure BoxHom (m n : Nat) where
  coord : Fin n -> Sum Bool (Fin m)
  mono : ∀ (k1 k2 : Fin n) (i1 i2 : Fin m),
    k1.val < k2.val -> coord k1 = Sum.inr i1 -> coord k2 = Sum.inr i2 -> i1.val < i2.val

def boxId (n : Nat) : BoxHom n n where
  coord := fun k => Sum.inr k
  mono := fun _ _ _ _ hlt h1 h2 => by
    cases h1; cases h2; exact hlt

def boxComp {l m n : Nat} (f : BoxHom m n) (g : BoxHom l m) : BoxHom l n where
  coord := fun k =>
    match f.coord k with
    | Sum.inl b => Sum.inl b
    | Sum.inr i => g.coord i
  mono := fun k1 k2 a1 a2 hlt h1 h2 => by
    cases hf1 : f.coord k1 with
    | inl b1 =>
      rw [hf1] at h1
      cases h1
    | inr i1 =>
      cases hf2 : f.coord k2 with
      | inl b2 =>
        rw [hf2] at h2
        cases h2
      | inr i2 =>
        rw [hf1] at h1
        rw [hf2] at h2
        exact g.mono i1 i2 a1 a2 (f.mono k1 k2 i1 i2 hlt hf1 hf2) h1 h2

def boxCat : SmallCat where
  Obj := Nat
  Hom := BoxHom
  id := boxId
  comp := fun f g => boxComp f g
  id_comp := fun f => by
    cases f
    rfl
  comp_id := fun f => by
    cases f with
    | mk coord mono =>
      dsimp only [boxComp, boxId]
      congr
      funext k
      cases coord k <;> rfl
  comp_assoc := fun h g f => by
    cases h with
    | mk ch mh =>
      cases g with
      | mk cg mg =>
        cases f with
        | mk cf mf =>
          dsimp only [boxComp]
          congr
          funext k
          cases ch k with
          | inl b => rfl
          | inr i => cases cg i <;> rfl

structure CubicalSet where
  obj : Nat -> Type
  map : {m n : Nat} -> BoxHom m n -> obj n -> obj m
  map_id : ∀ (n : Nat) (x : obj n), map (boxId n) x = x
  map_comp : ∀ {l m n : Nat} (f : BoxHom m n) (g : BoxHom l m) (x : obj n),
    map (boxComp f g) x = map g (map f x)

structure CubicalHom (X Y : CubicalSet) where
  app : (n : Nat) -> X.obj n -> Y.obj n
  naturality : ∀ {m n : Nat} (f : BoxHom m n) (x : X.obj n),
    app m (X.map f x) = Y.map f (app n x)

structure CubicalIso (X Y : CubicalSet) where
  hom : CubicalHom X Y
  inv : CubicalHom Y X
  hom_inv : ∀ (n : Nat) (x : X.obj n), inv.app n (hom.app n x) = x
  inv_hom : ∀ (n : Nat) (y : Y.obj n), hom.app n (inv.app n y) = y

def stdCube (d : Nat) : CubicalSet where
  obj := fun m => BoxHom m d
  map := fun f x => boxComp x f
  map_id := fun _ x => boxCat.comp_id x
  map_comp := fun f g x => boxCat.comp_assoc x f g

def cubicalProd (X Y : CubicalSet) : CubicalSet where
  obj := fun m => X.obj m × Y.obj m
  map := fun f p => (X.map f p.1, Y.map f p.2)
  map_id := fun n p => by
    cases p
    simp [X.map_id, Y.map_id]
  map_comp := fun f g p => by
    cases p
    simp [X.map_comp, Y.map_comp]

/-! ## Concrete Non-Degenerate Positive and Negative Witnesses -/

def twoLe : Bool -> Bool -> Prop
  | false, _ => True
  | true, true => True
  | true, false => False

def twoCat : SmallCat where
  Obj := Bool
  Hom := fun a b => PLift (twoLe a b)
  id := fun a => by cases a <;> exact ⟨trivial⟩
  comp := fun {a b c} g f => by
    cases a <;> cases b <;> cases c
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact False.elim f.down
    · exact False.elim f.down
    · exact False.elim g.down
    · exact ⟨trivial⟩
  id_comp := fun {a b} f => by cases f; exact congrArg PLift.up (Subsingleton.elim _ _)
  comp_id := fun {a b} f => by cases f; exact congrArg PLift.up (Subsingleton.elim _ _)
  comp_assoc := fun {a b c d} h g f => congrArg PLift.up (Subsingleton.elim _ _)

def twoStep : twoCat.Hom false true := ⟨trivial⟩

def twoImp : Bool -> Bool -> Bool
  | true, false => false
  | _, _ => true

def twoEnriched : EnrichedM6 twoCat twoCat where
  tensObj := fun x k => x && k
  tensMapL := fun {a b} f k => by
    cases a <;> cases b <;> cases k
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact False.elim f.down
    · exact False.elim f.down
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
  tensMapR := fun a {k l} g => by
    cases a <;> cases k <;> cases l
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact False.elim g.down
    · exact ⟨trivial⟩
  tens_id_L := fun _ _ => by exact congrArg PLift.up (Subsingleton.elim _ _)
  tens_comp_L := fun _ _ _ => by exact congrArg PLift.up (Subsingleton.elim _ _)
  tens_id_R := fun _ _ => by exact congrArg PLift.up (Subsingleton.elim _ _)
  tens_comp_R := by intros; exact congrArg PLift.up (Subsingleton.elim _ _)
  tens_interchange := by intros; exact congrArg PLift.up (Subsingleton.elim _ _)
  homObj := fun x y => twoImp x y
  homMapL := fun {a b} f x => by
    cases a <;> cases b <;> cases x
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact False.elim f.down
    · exact False.elim f.down
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
  homMapR := fun a {x y} g => by
    cases a <;> cases x <;> cases y
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact False.elim g.down
    · exact ⟨trivial⟩
  hom_id_L := fun _ _ => by exact congrArg PLift.up (Subsingleton.elim _ _)
  hom_comp_L := fun _ _ _ => by exact congrArg PLift.up (Subsingleton.elim _ _)
  hom_id_R := fun _ _ => by exact congrArg PLift.up (Subsingleton.elim _ _)
  hom_comp_R := by intros; exact congrArg PLift.up (Subsingleton.elim _ _)
  hom_interchange := by intros; exact congrArg PLift.up (Subsingleton.elim _ _)
  cotObj := fun x k => twoImp k x
  cotMapL := fun {x y} f k => by
    cases k <;> cases x <;> cases y
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact False.elim f.down
    · exact ⟨trivial⟩
  cotMapR := fun x {k l} g => by
    cases k <;> cases l <;> cases x
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
    · exact False.elim g.down
    · exact False.elim g.down
    · exact ⟨trivial⟩
    · exact ⟨trivial⟩
  cot_id_L := fun _ _ => by exact congrArg PLift.up (Subsingleton.elim _ _)
  cot_comp_L := fun _ _ _ => by exact congrArg PLift.up (Subsingleton.elim _ _)
  cot_id_R := fun _ _ => by exact congrArg PLift.up (Subsingleton.elim _ _)
  cot_comp_R := by intros; exact congrArg PLift.up (Subsingleton.elim _ _)
  cot_interchange := by intros; exact congrArg PLift.up (Subsingleton.elim _ _)
  adjTensHom := fun x y k =>
    { toFun := fun h => by
        cases x <;> cases y <;> cases k
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact False.elim h.down
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
      invFun := fun h => by
        cases x <;> cases y <;> cases k
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact False.elim h.down
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
      left_inv := fun _ => by cases ‹_› <;> exact congrArg PLift.up (Subsingleton.elim _ _)
      right_inv := fun _ => by cases ‹_› <;> exact congrArg PLift.up (Subsingleton.elim _ _) }
  adjTensHom_nat_X := fun _ _ => by exact congrArg PLift.up (Subsingleton.elim _ _)
  adjTensHom_nat_Y := fun _ _ => by exact congrArg PLift.up (Subsingleton.elim _ _)
  adjTensHom_nat_K := fun _ _ => by exact congrArg PLift.up (Subsingleton.elim _ _)
  adjTensCot := fun x y k =>
    { toFun := fun h => by
        cases x <;> cases y <;> cases k
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact False.elim h.down
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
      invFun := fun h => by
        cases x <;> cases y <;> cases k
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
        · exact False.elim h.down
        · exact ⟨trivial⟩
        · exact ⟨trivial⟩
      left_inv := fun _ => by cases ‹_› <;> exact congrArg PLift.up (Subsingleton.elim _ _)
      right_inv := fun _ => by cases ‹_› <;> exact congrArg PLift.up (Subsingleton.elim _ _) }
  adjTensCot_nat_X := fun _ _ => by exact congrArg PLift.up (Subsingleton.elim _ _)
  adjTensCot_nat_Y := fun _ _ => by exact congrArg PLift.up (Subsingleton.elim _ _)
  adjTensCot_nat_K := fun _ _ => by exact congrArg PLift.up (Subsingleton.elim _ _)

/-- Main theorem for MO-243323 (Cubical model categories):
    1. Canonical lifting-problem equivalences under Hirschhorn M6.
    2. Three-way equivalence of Hirschhorn M7 (pushout-product, pullback-hom, pullback-cotensor).
    3. Fibrancy and trivial-fibration preservation of enriched homotopy function spaces.
    4. Exact cubical obstruction: `stdCube 1 x stdCube 1` has 9 one-cubes vs. 8 in `stdCube 2`,
       so the Cartesian product is not isomorphic to the geometric 2-cube.
    5. Non-degenerate positive and negative model category witnesses over `twoCat`. -/
theorem main :
    (∀ {V M : SmallCat} (E : EnrichedM6 V M)
      {A B X Y : M.Obj} (i : M.Hom A B) {K L : V.Obj} (j : V.Hom K L) (p : M.Hom X Y)
      (po : PushoutSquare M (E.tensMapR A j) (E.tensMapL i K))
      (pbH : PullbackSquare V (E.homMapR A p) (E.homMapL i Y))
      (pbC : PullbackSquare M (E.cotMapL p K) (E.cotMapR Y j)),
      (HasLLP M (pushoutProdMap E i j po) p ↔ HasLLP V j (pullbackHomMap E i p pbH)) ∧
      (HasLLP M (pushoutProdMap E i j po) p ↔ HasLLP M i (pullbackCotMap E j p pbC))) ∧
    (∀ {V M : SmallCat} (MV : ModelCat V) (MM : ModelCat M) (E : EnrichedM6 V M),
      HasPushouts M -> HasPullbacks V -> HasPullbacks M ->
      (SatisfiesM7_PushoutProd MV MM E ↔ SatisfiesM7_PullbackHom MV MM E) ∧
      (SatisfiesM7_PushoutProd MV MM E ↔ SatisfiesM7_PullbackCot MV MM E)) ∧
    (∀ {V M : SmallCat} (MV : ModelCat V) (MM : ModelCat M) (E : EnrichedM6 V M),
      SatisfiesM7_PullbackHom MV MM E ->
      (∀ (X Y : M.Obj), IsCofibrant MM X -> IsFibrant MM Y ->
        IsFibrant MV (E.homObj X Y)) ∧
      (∀ {X X' : M.Obj} (f : M.Hom X X') (Y : M.Obj),
        MM.Cof f -> MM.WE f -> IsFibrant MM Y ->
        MV.Fib (E.homMapL f Y) ∧ MV.WE (E.homMapL f Y)) ∧
      (∀ (X : M.Obj) {Y Y' : M.Obj} (p : M.Hom Y Y'),
        IsCofibrant MM X -> MM.Fib p -> MM.WE p ->
        MV.Fib (E.homMapR X p) ∧ MV.WE (E.homMapR X p))) ∧
    (Nonempty ((cubicalProd (stdCube 1) (stdCube 1)).obj 1 ≃ Fin 9) ∧
      Nonempty ((stdCube 2).obj 1 ≃ Fin 8) ∧
      IsEmpty (CubicalIso (cubicalProd (stdCube 1) (stdCube 1)) (stdCube 2))) ∧
    (∃ (posModel negVModel : ModelCat twoCat),
      (¬ posModel.WE twoStep) ∧
      SatisfiesM7_PushoutProd posModel posModel twoEnriched ∧
      SatisfiesM7_PullbackHom posModel posModel twoEnriched ∧
      SatisfiesM7_PullbackCot posModel posModel twoEnriched ∧
      IsCofibrant posModel true ∧ IsFibrant posModel false ∧
      IsFibrant posModel (twoEnriched.homObj true false) ∧
      (¬ SatisfiesM7_PushoutProd negVModel posModel twoEnriched) ∧
      (¬ SatisfiesM7_PullbackHom negVModel posModel twoEnriched) ∧
      (¬ IsFibrant negVModel (twoEnriched.homObj true false))) := by
  sorry

end OMA.S_mo_243323
