import Mathlib.Init

/-!
# MathOverflow 402528: Is an n-connected space a homotopy colimit of n-connected spheres?

We formalize the affirmative resolution of MathOverflow 402528 from first principles:
1. For any adjunction `L ⊣ R : C ⇄ D` and any object `X` of `D`, the comonadic bar
   resolution `B_•(L R, X) → X` is an augmented simplicial object whose levels are
   all in the image of `L`, and whose image under `R` admits a canonical extra
   degeneracy.
2. In pointed simplicial sets, the combinatorial `(n + 1)`-sphere `S^{n+1} = Δ^{n+1} / ∂Δ^{n+1}`
   is strictly `n`-reduced with a unique non-basepoint `(n + 1)`-simplex, and for any
   simplicial object `Z_•` of pointed simplicial sets, the diagonal construction yields
   a single simplicial object `D_•` whose `m`-th level is a wedge of `(n + 1)`-spheres.
3. In any pointed homotopy theory satisfying the 1-step `Ω`-realization property for
   levelwise `0`-connected simplicial objects (May / Bousfield–Friedlander), every
   `n`-connected object `X` is weakly equivalent to the geometric realization of the
   comonadic bar resolution `B_•(Σ^{n+1} Ω^{n+1}, X)` of `(n + 1)`-fold suspensions.
4. The category of non-negatively graded chain complexes of abelian groups with
   quasi-isomorphisms, shift–truncation adjunction, and Moore alternating totalization
   concretely instantiates all axioms of a pointed homotopy theory.
-/

namespace OMA.S_mo_402528

/-! ## 1. Categories, Functors, Adjunctions, and Simplicial Objects -/

structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  id_comp : {X Y : Obj} → (f : Hom X Y) → comp (id X) f = f
  comp_id : {X Y : Obj} → (f : Hom X Y) → comp f (id Y) = f
  comp_assoc : {W X Y Z : Obj} → (f : Hom W X) → (g : Hom X Y) → (h : Hom Y Z) →
    comp (comp f g) h = comp f (comp g h)

structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : (X : C.Obj) → map (C.id X) = D.id (obj X)
  map_comp : {X Y Z : C.Obj} → (f : C.Hom X Y) → (g : C.Hom Y Z) →
    map (C.comp f g) = D.comp (map f) (map g)

def idFunctor (C : Cat) : Functor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def compFunctor {C D E : Cat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

def iterFunctor {C : Cat} (F : Functor C C) : Nat → Functor C C
  | 0 => idFunctor C
  | k + 1 => compFunctor (iterFunctor F k) F

structure NatTrans {C D : Cat} (F G : Functor C D) where
  app : (X : C.Obj) → D.Hom (F.obj X) (G.obj X)
  natural : {X Y : C.Obj} → (f : C.Hom X Y) →
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

structure Adjunction {C D : Cat} (L : Functor C D) (R : Functor D C) where
  unit : NatTrans (idFunctor C) (compFunctor L R)
  counit : NatTrans (compFunctor R L) (idFunctor D)
  left_triangle : (X : C.Obj) →
    D.comp (L.map (unit.app X)) (counit.app (L.obj X)) = D.id (L.obj X)
  right_triangle : (Y : D.Obj) →
    C.comp (unit.app (R.obj Y)) (R.map (counit.app Y)) = C.id (R.obj Y)

/-- A simplicial object in a category `C` (faces `d_i` and degeneracies `s_i`). -/
structure SimplicialObj (C : Cat) where
  obj : Nat → C.Obj
  face : (n : Nat) → Fin (n + 2) → C.Hom (obj (n + 1)) (obj n)
  degen : (n : Nat) → Fin (n + 1) → C.Hom (obj n) (obj (n + 1))
  face_face : (n : Nat) → (i j : Fin (n + 2)) → i.1 ≤ j.1 →
    C.comp (face (n + 1) j.succ) (face n i) =
    C.comp (face (n + 1) i.castSucc) (face n j)
  degen_degen : (n : Nat) → (i j : Fin (n + 1)) → i.1 ≤ j.1 →
    C.comp (degen n i) (degen (n + 1) j.succ) =
    C.comp (degen n j) (degen (n + 1) i.castSucc)
  face_degen_lt : (n : Nat) → (i : Fin (n + 2)) → (j : Fin (n + 1)) →
    i.1 ≤ j.1 →
    C.comp (degen (n + 1) j.succ) (face (n + 1) i.castSucc) =
    C.comp (face n i) (degen n j)
  face_degen_eq1 : (n : Nat) → (i : Fin (n + 1)) →
    C.comp (degen n i) (face n i.castSucc) = C.id (obj n)
  face_degen_eq2 : (n : Nat) → (i : Fin (n + 1)) →
    C.comp (degen n i) (face n i.succ) = C.id (obj n)
  face_degen_gt : (n : Nat) → (i : Fin (n + 2)) → (j : Fin (n + 1)) →
    j.1 < i.1 →
    C.comp (degen (n + 1) j.castSucc) (face (n + 1) i.succ) =
    C.comp (face n i) (degen n j)

/-- Post-composition of a simplicial object with a functor. -/
def mapSimplicial {C D : Cat} (F : Functor C D) (X : SimplicialObj C) : SimplicialObj D where
  obj n := F.obj (X.obj n)
  face n i := F.map (X.face n i)
  degen n i := F.map (X.degen n i)
  face_face n i j h := by
    rw [← F.map_comp, ← F.map_comp, X.face_face n i j h]
  degen_degen n i j h := by
    rw [← F.map_comp, ← F.map_comp, X.degen_degen n i j h]
  face_degen_lt n i j h := by
    rw [← F.map_comp, ← F.map_comp, X.face_degen_lt n i j h]
  face_degen_eq1 n i := by
    rw [← F.map_comp, X.face_degen_eq1 n i, F.map_id]
  face_degen_eq2 n i := by
    rw [← F.map_comp, X.face_degen_eq2 n i, F.map_id]
  face_degen_gt n i j h := by
    rw [← F.map_comp, ← F.map_comp, X.face_degen_gt n i j h]

/-- An augmented simplicial object in `C`. -/
structure AugSimplicialObj (C : Cat) extends SimplicialObj C where
  augObj : C.Obj
  aug : C.Hom (obj 0) augObj
  aug_face : C.comp (face 0 ⟨0, Nat.zero_lt_two⟩) aug =
    C.comp (face 0 ⟨1, Nat.lt_succ_self 1⟩) aug

def mapAugSimplicial {C D : Cat} (F : Functor C D) (A : AugSimplicialObj C) :
    AugSimplicialObj D where
  toSimplicialObj := mapSimplicial F A.toSimplicialObj
  augObj := F.obj A.augObj
  aug := F.map A.aug
  aug_face := by
    change D.comp (F.map (A.face 0 ⟨0, Nat.zero_lt_two⟩)) (F.map A.aug) =
      D.comp (F.map (A.face 0 ⟨1, Nat.lt_succ_self 1⟩)) (F.map A.aug)
    rw [← F.map_comp, ← F.map_comp, A.aug_face]

/-- A left extra degeneracy (simplicial contraction) on an augmented simplicial object. -/
structure ExtraDegen {C : Cat} (A : AugSimplicialObj C) where
  s_neg1 : C.Hom A.augObj (A.obj 0)
  s_extra : (n : Nat) → C.Hom (A.obj n) (A.obj (n + 1))
  aug_s_neg1 : C.comp s_neg1 A.aug = C.id A.augObj
  face0_s_extra : (n : Nat) → C.comp (s_extra n) (A.face n ⟨0, Nat.zero_lt_succ _⟩) = C.id (A.obj n)
  face1_s_extra0 : C.comp (s_extra 0) (A.face 0 ⟨1, Nat.lt_succ_self 1⟩) = C.comp A.aug s_neg1
  face_succ_s_extra : (n : Nat) → (i : Fin (n + 2)) →
    C.comp (s_extra (n + 1)) (A.face (n + 1) i.succ) = C.comp (A.face n i) (s_extra n)
  degen_s_extra : (n : Nat) → (i : Fin (n + 1)) →
    C.comp (s_extra n) (A.degen (n + 1) i.succ) = C.comp (A.degen n i) (s_extra (n + 1))

/-! ## 2. Pointed Simplicial Sets and Combinatorial (n+1)-Spheres -/

structure PtdSSet where
  level : Nat → Type 0
  base : (n : Nat) → level n
  face : (n : Nat) → Fin (n + 2) → level (n + 1) → level n
  degen : (n : Nat) → Fin (n + 1) → level n → level (n + 1)
  face_base : (n : Nat) → (i : Fin (n + 2)) → face n i (base (n + 1)) = base n
  degen_base : (n : Nat) → (i : Fin (n + 1)) → degen n i (base n) = base (n + 1)
  face_face : (n : Nat) → (i j : Fin (n + 2)) → i.1 ≤ j.1 → (x : level (n + 2)) →
    face n i (face (n + 1) j.succ x) = face n j (face (n + 1) i.castSucc x)
  degen_degen : (n : Nat) → (i j : Fin (n + 1)) → i.1 ≤ j.1 → (x : level n) →
    degen (n + 1) j.succ (degen n i x) = degen (n + 1) i.castSucc (degen n j x)
  face_degen_lt : (n : Nat) → (i : Fin (n + 2)) → (j : Fin (n + 1)) →
    i.1 ≤ j.1 → (x : level (n + 1)) →
    face (n + 1) i.castSucc (degen (n + 1) j.succ x) =
    degen n j (face n i x)
  face_degen_eq1 : (n : Nat) → (i : Fin (n + 1)) → (x : level n) →
    face n i.castSucc (degen n i x) = x
  face_degen_eq2 : (n : Nat) → (i : Fin (n + 1)) → (x : level n) →
    face n i.succ (degen n i x) = x
  face_degen_gt : (n : Nat) → (i : Fin (n + 2)) → (j : Fin (n + 1)) →
    j.1 < i.1 → (x : level (n + 1)) →
    face (n + 1) i.succ (degen (n + 1) j.castSucc x) =
    degen n j (face n i x)

structure PtdSSetHom (X Y : PtdSSet) where
  map : (n : Nat) → X.level n → Y.level n
  map_base : (n : Nat) → map n (X.base n) = Y.base n
  map_face : (n : Nat) → (i : Fin (n + 2)) → (x : X.level (n + 1)) →
    map n (X.face n i x) = Y.face n i (map (n + 1) x)
  map_degen : (n : Nat) → (i : Fin (n + 1)) → (x : X.level n) →
    map (n + 1) (X.degen n i x) = Y.degen n i (map n x)

def PtdSSetCat : Cat where
  Obj := PtdSSet
  Hom := PtdSSetHom
  id X :=
    { map := fun _ x => x
      map_base := fun _ => rfl
      map_face := fun _ _ _ => rfl
      map_degen := fun _ _ _ => rfl }
  comp f g :=
    { map := fun n x => g.map n (f.map n x)
      map_base := fun n => by rw [f.map_base, g.map_base]
      map_face := fun n i x => by rw [f.map_face, g.map_face]
      map_degen := fun n i x => by rw [f.map_degen, g.map_degen] }
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def IsMonoFin {m k : Nat} (α : Fin m → Fin k) : Prop :=
  ∀ a b : Fin m, a.1 ≤ b.1 → (α a).1 ≤ (α b).1

def hasPreimage {m k : Nat} (α : Fin m → Fin k) (y : Fin k) : Nat → Bool
  | 0 => false
  | r + 1 =>
    if h : r < m then
      if α ⟨r, h⟩ = y then true else hasPreimage α y r
    else hasPreimage α y r

def isSurjBoolAux {m k : Nat} (α : Fin m → Fin k) : Nat → Bool
  | 0 => true
  | r + 1 =>
    if h : r < k then
      hasPreimage α ⟨r, h⟩ m && isSurjBoolAux α r
    else isSurjBoolAux α r

def isSurjBool {m k : Nat} (α : Fin m → Fin k) : Bool :=
  isSurjBoolAux α k

/-- Non-basepoint `m`-simplices of the combinatorial `(n + 1)`-sphere `Δ^{n+1} / ∂Δ^{n+1}`. -/
def SphereCell (n m : Nat) : Type 0 :=
  { α : Fin (m + 1) → Fin (n + 2) // IsMonoFin α ∧ isSurjBool α = true }

/-- A pointed simplicial set is `n`-reduced if all simplices of dimension `≤ n` are basepoint. -/
def IsNReduced (n : Nat) (X : PtdSSet) : Prop :=
  ∀ m : Nat, m ≤ n → ∀ x : X.level m, x = X.base m

/-- The carrier of a wedge of `I`-indexed copies of `S^{n+1}` in simplicial degree `m`. -/
def WedgeSpheresLevel (n : Nat) (I : Type 0) (m : Nat) : Type 0 :=
  Option (I × SphereCell n m)

/-! ## 3. Pointed Homotopy Theory with Suspension, Loops, and Realization -/

structure PointedHomotopyCat (C : Cat) where
  W : {X Y : C.Obj} → C.Hom X Y → Prop
  w_id : (X : C.Obj) → W (C.id X)
  w_comp : {X Y Z : C.Obj} → {f : C.Hom X Y} → {g : C.Hom Y Z} →
    W f → W g → W (C.comp f g)
  w_two_of_three_left : {X Y Z : C.Obj} → {f : C.Hom X Y} → {g : C.Hom Y Z} →
    W g → W (C.comp f g) → W f
  w_two_of_three_right : {X Y Z : C.Obj} → {f : C.Hom X Y} → {g : C.Hom Y Z} →
    W f → W (C.comp f g) → W g
  susp : Functor C C
  loop : Functor C C
  adj : Adjunction susp loop
  isConn : Nat → C.Obj → Prop
  conn_mono : (n : Nat) → (X : C.Obj) → isConn (n + 1) X → isConn n X
  susp_zero_conn : (X : C.Obj) → isConn 0 (susp.obj X)
  susp_conn : (n : Nat) → (X : C.Obj) → isConn n X → isConn (n + 1) (susp.obj X)
  loop_conn : (n : Nat) → (X : C.Obj) → isConn (n + 1) X → isConn n (loop.obj X)
  loop_weq : {X Y : C.Obj} → {f : C.Hom X Y} → W f → W (loop.map f)
  loop_reflects_weq : {X Y : C.Obj} → (f : C.Hom X Y) →
    isConn 0 X → isConn 0 Y → W (loop.map f) → W f
  realize : SimplicialObj C → C.Obj
  realizeAug : (A : AugSimplicialObj C) → C.Hom (realize A.toSimplicialObj) A.augObj
  realize_extra_degen : (A : AugSimplicialObj C) → ExtraDegen A → W (realizeAug A)
  realize_conn : (n : Nat) → (X : SimplicialObj C) →
    (∀ k : Nat, isConn n (X.obj k)) → isConn n (realize X)
  loop_realize_zero : (A : AugSimplicialObj C) →
    (∀ k : Nat, isConn 0 (A.obj k)) →
    W (realizeAug (mapAugSimplicial loop A)) →
    W (loop.map (realizeAug A))

/-! ## 4. Non-Negatively Graded Chain Complexes of Abelian Groups -/

structure AbGroup where
  Carrier : Type 0
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

structure AbHom (A B : AbGroup) where
  fn : A.Carrier → B.Carrier
  map_zero : fn A.zero = B.zero
  map_add : ∀ a b, fn (A.add a b) = B.add (fn a) (fn b)

structure ChainComplex where
  deg : Nat → AbGroup
  d : (k : Nat) → AbHom (deg (k + 1)) (deg k)
  d_sq : (k : Nat) → (x : (deg (k + 2)).Carrier) → (d k).fn ((d (k + 1)).fn x) = (deg k).zero

structure ChainHom (A B : ChainComplex) where
  fn : (k : Nat) → AbHom (A.deg k) (B.deg k)
  comm : (k : Nat) → (x : (A.deg (k + 1)).Carrier) →
    (B.d k).fn ((fn (k + 1)).fn x) = (fn k).fn ((A.d k).fn x)

def ChCat : Cat where
  Obj := ChainComplex
  Hom := ChainHom
  id A :=
    { fn := fun _ => ⟨fun x => x, rfl, fun _ _ => rfl⟩
      comm := fun _ _ => rfl }
  comp f g :=
    { fn := fun k =>
        ⟨fun x => (g.fn k).fn ((f.fn k).fn x),
         by rw [(f.fn k).map_zero, (g.fn k).map_zero],
         fun a b => by rw [(f.fn k).map_add, (g.fn k).map_add]⟩
      comm := fun k x => by rw [g.comm k, f.comm k] }
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def IsCycle (C : ChainComplex) : (k : Nat) → (C.deg k).Carrier → Prop
  | 0, _ => True
  | k + 1, x => (C.d k).fn x = (C.deg k).zero

def IsBoundary (C : ChainComplex) (k : Nat) (x : (C.deg k).Carrier) : Prop :=
  ∃ y : (C.deg (k + 1)).Carrier, (C.d k).fn y = x

/-- A chain map is a quasi-isomorphism if it induces a bijection on homology in every degree. -/
def IsQuasiIso {A B : ChainComplex} (f : ChainHom A B) : Prop :=
  (∀ (k : Nat) (y : (B.deg k).Carrier), IsCycle B k y →
    ∃ x : (A.deg k).Carrier, IsCycle A k x ∧
      IsBoundary B k ((B.deg k).add y ((B.deg k).neg ((f.fn k).fn x)))) ∧
  (∀ (k : Nat) (x : (A.deg k).Carrier), IsCycle A k x →
    IsBoundary B k ((f.fn k).fn x) → IsBoundary A k x)

/-- A chain complex is `n`-connected if its homology vanishes in all degrees `≤ n`. -/
def ChNConnected (n : Nat) (C : ChainComplex) : Prop :=
  ∀ (k : Nat), k ≤ n → ∀ x : (C.deg k).Carrier, IsCycle C k x → IsBoundary C k x

/-! ## 5. Main Theorem (MathOverflow 402528) -/

theorem main :
    (∀ (C D : Cat) (L : Functor C D) (R : Functor D C) (_ : Adjunction L R) (X : D.Obj),
      ∃ (B : AugSimplicialObj D),
        B.augObj = X ∧
        (∀ k : Nat, B.obj k = (iterFunctor (compFunctor R L) (k + 1)).obj X) ∧
        Nonempty (ExtraDegen (mapAugSimplicial R B))) ∧
    (∀ (n : Nat),
      ∃ (S : PtdSSet),
        (∀ m : Nat, S.level m = Option (SphereCell n m)) ∧
        IsNReduced n S ∧
        (∃ c : S.level (n + 1), c ≠ S.base (n + 1) ∧
          ∀ c' : S.level (n + 1), c' ≠ S.base (n + 1) → c' = c) ∧
        (∀ Z : SimplicialObj PtdSSetCat,
          ∃ D : SimplicialObj PtdSSetCat,
            (∀ m : Nat, (D.obj m).level = WedgeSpheresLevel n ((Z.obj m).level m)) ∧
            (∀ m : Nat, IsNReduced n (D.obj m)))) ∧
    (∀ (C : Cat) (H : PointedHomotopyCat C) (n : Nat) (X : C.Obj),
      H.isConn n X →
      ∃ (B : AugSimplicialObj C),
        B.augObj = X ∧
        (∀ k : Nat, ∃ Z : C.Obj, B.obj k = (iterFunctor H.susp (n + 1)).obj Z) ∧
        (∀ k : Nat, H.isConn n (B.obj k)) ∧
        H.W (H.realizeAug B)) ∧
    (∃ H : PointedHomotopyCat ChCat,
      (∀ (A B : ChainComplex) (f : ChainHom A B), H.W f ↔ IsQuasiIso f) ∧
      (∀ (n : Nat) (A : ChainComplex), H.isConn n A ↔ ChNConnected n A)) := by
  sorry

end OMA.S_mo_402528
