import Mathlib.Init

/-!
# Compact Objects in Categories of Categories (MO-468629)

In MathOverflow 468629, the question asks to characterize the compact objects of
`Cat^{small, stable}` (and more generally presentable compactly generated categories
of categories receiving a left adjoint from `Cat^{small}` whose right adjoint preserves
filtered colimits, such as `Perf : Cat^{small} -> Cat^{small, stable}` sending the
`n`-simplex `Delta^n` to `Perf(A_{n+1})`). Specifically:
1. Does a left adjoint `L : C -> D` preserve compact objects whenever its right adjoint
   `R : D -> C` preserves filtered colimits? (Yes — Lurie, HTT Prop. 5.5.7.2.)
2. Are compact objects closed under all finite colimits (initial objects, binary
   coproducts, coequalizers, pushouts) and retracts? (Yes — Lurie, HTT Cor. 5.3.4.15.)
3. When `D` is generated under filtered colimits by the finite-colimit closure of the
   image `L(S)` of a compact generating family `S` in `C`, are the compact objects of `D`
   **precisely** the retracts of finite colimits of `{L(G) | G in S}`?
   (Yes — confirming the exact characterization `IsCompact D X <-> IsRetractOfClass D (FinColimClosure D (ImagePred L S)) X`.)
4. Non-vacuous concrete realization: on the concrete adjunction `Free -| Forget` between
   `setCat` (`Type 0`) and `monCat` (monoids), `Forget` preserves all filtered colimits,
   `PUnit` is compact in `setCat`, hence `List PUnit` is compact in `monCat`, while `Nat`
   is non-compact in `setCat` and `List Nat` is non-compact in `monCat`.
-/

namespace OMA.S_mo_468629

/-! ### Part A: Categories, Directed Colimits, and Compact Objects -/

/-- A locally small category with objects in `Type 1` and hom-sets in `Type 0`. -/
structure SmallCat where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f

/-- A nonempty directed preorder (indexing category for filtered/directed colimits). -/
structure DirectedPoset where
  Idx : Type 0
  le : Idx → Idx → Prop
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  base : Idx
  directed : ∀ i j, ∃ k, le i k ∧ le j k

/-- A directed diagram in a category `C`. -/
structure DirDiag (C : SmallCat) where
  I : DirectedPoset
  obj : I.Idx → C.Obj
  map : ∀ {i j}, I.le i j → C.Hom (obj i) (obj j)
  map_id : ∀ i, map (I.le_refl i) = C.id (obj i)
  map_comp : ∀ {i j k} (hij : I.le i j) (hjk : I.le j k),
    map (I.le_trans hij hjk) = C.comp (map hjk) (map hij)

/-- A cocone over a directed diagram `F` in `C`. -/
structure Cocone (C : SmallCat) (F : DirDiag C) where
  apex : C.Obj
  ι : ∀ i : F.I.Idx, C.Hom (F.obj i) apex
  comm : ∀ {i j} (h : F.I.le i j), C.comp (ι j) (F.map h) = ι i

/-- Universal property of a colimit cocone over a directed diagram `F`. -/
def IsColimit (C : SmallCat) (F : DirDiag C) (c : Cocone C F) : Prop :=
  ∀ d : Cocone C F,
    ∃ m : C.Hom c.apex d.apex,
      (∀ i, C.comp m (c.ι i) = d.ι i) ∧
      (∀ m' : C.Hom c.apex d.apex, (∀ i, C.comp m' (c.ι i) = d.ι i) → m' = m)

/-- An object `X` of `C` is compact (finitely presentable) iff `Hom(X, -)` preserves
directed colimits: for every directed colimit `c`, every morphism `X -> c.apex` factors
through some stage `F.obj i`, and any two factorizations equalize at a later stage `k`. -/
def IsCompact (C : SmallCat) (X : C.Obj) : Prop :=
  ∀ (F : DirDiag C) (c : Cocone C F), IsColimit C F c →
    (∀ f : C.Hom X c.apex, ∃ (i : F.I.Idx) (g : C.Hom X (F.obj i)), C.comp (c.ι i) g = f) ∧
    (∀ (i j : F.I.Idx) (g1 : C.Hom X (F.obj i)) (g2 : C.Hom X (F.obj j)),
      C.comp (c.ι i) g1 = C.comp (c.ι j) g2 →
      ∃ (k : F.I.Idx) (hi : F.I.le i k) (hj : F.I.le j k),
        C.comp (F.map hi) g1 = C.comp (F.map hj) g2)

/-! ### Part B: Functors, Adjunctions, and Filtered-Colimit Preservation -/

/-- A functor between categories `C` and `D`. -/
structure FunctorData (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Post-composition of a directed diagram with a functor `R`. -/
def mapDirDiag {C D : SmallCat} (R : FunctorData D C) (F : DirDiag D) : DirDiag C where
  I := F.I
  obj := fun i => R.obj (F.obj i)
  map := fun h => R.map (F.map h)
  map_id := fun i => by rw [F.map_id, R.map_id]
  map_comp := fun hij hjk => by rw [F.map_comp, R.map_comp]

/-- Image of a cocone under a functor `R`. -/
def mapCocone {C D : SmallCat} (R : FunctorData D C) (F : DirDiag D) (c : Cocone D F) :
    Cocone C (mapDirDiag R F) where
  apex := R.obj c.apex
  ι := fun i => R.map (c.ι i)
  comm := fun {_ j} h =>
    Eq.trans (R.map_comp (c.ι j) (F.map h)).symm (congrArg R.map (c.comm h))

/-- A functor `R : D -> C` preserves filtered (directed) colimits. -/
def PreservesFilteredColimits {C D : SmallCat} (R : FunctorData D C) : Prop :=
  ∀ (F : DirDiag D) (c : Cocone D F),
    IsColimit D F c → IsColimit C (mapDirDiag R F) (mapCocone R F c)

/-- An adjunction `L -| R` between categories `C` and `D`, given by a natural bijection
`Hom_D(L X, Y) ≃ Hom_C(X, R Y)`. -/
structure Adjunction (C D : SmallCat) where
  L : FunctorData C D
  R : FunctorData D C
  toRight : ∀ {X Y}, D.Hom (L.obj X) Y → C.Hom X (R.obj Y)
  toLeft : ∀ {X Y}, C.Hom X (R.obj Y) → D.Hom (L.obj X) Y
  left_inv : ∀ {X Y} (f : D.Hom (L.obj X) Y), toLeft (toRight f) = f
  right_inv : ∀ {X Y} (g : C.Hom X (R.obj Y)), toRight (toLeft g) = g
  nat_right : ∀ {X Y Z} (f : D.Hom (L.obj X) Y) (k : D.Hom Y Z),
    toRight (D.comp k f) = C.comp (R.map k) (toRight f)

/-! ### Part C: Finite Colimits, Retracts, and Compact Generation -/

/-- `I` is an initial object of `C`. -/
def IsInitial (C : SmallCat) (I : C.Obj) : Prop :=
  ∀ Y : C.Obj, ∃ f : C.Hom I Y, ∀ g : C.Hom I Y, g = f

/-- `S` is a binary coproduct of `A` and `B` in `C`. -/
def IsBinaryCoproduct (C : SmallCat) (A B S : C.Obj) : Prop :=
  ∃ (inl : C.Hom A S) (inr : C.Hom B S),
    ∀ (Y : C.Obj) (f : C.Hom A Y) (g : C.Hom B Y),
      ∃ h : C.Hom S Y,
        (C.comp h inl = f ∧ C.comp h inr = g) ∧
        (∀ h' : C.Hom S Y, C.comp h' inl = f → C.comp h' inr = g → h' = h)

/-- `Q` is a coequalizer of parallel morphisms `u, v : A -> B` in `C`. -/
def IsCoequalizer (C : SmallCat) (A B Q : C.Obj) (u v : C.Hom A B) : Prop :=
  ∃ π : C.Hom B Q,
    C.comp π u = C.comp π v ∧
    ∀ (Y : C.Obj) (f : C.Hom B Y),
      C.comp f u = C.comp f v →
      ∃ h : C.Hom Q Y,
        C.comp h π = f ∧
        (∀ h' : C.Hom Q Y, C.comp h' π = f → h' = h)

/-- `P` is a pushout of `f : K -> A` and `g : K -> B` in `C`. -/
def IsPushout (C : SmallCat) (A B K P : C.Obj) (f : C.Hom K A) (g : C.Hom K B) : Prop :=
  ∃ (iA : C.Hom A P) (iB : C.Hom B P),
    C.comp iA f = C.comp iB g ∧
    ∀ (Y : C.Obj) (hA : C.Hom A Y) (hB : C.Hom B Y),
      C.comp hA f = C.comp hB g →
      ∃ h : C.Hom P Y,
        (C.comp h iA = hA ∧ C.comp h iB = hB) ∧
        (∀ h' : C.Hom P Y, C.comp h' iA = hA → C.comp h' iB = hB → h' = h)

/-- `X` is a retract of `Y` in `C`. -/
def IsRetract (C : SmallCat) (X Y : C.Obj) : Prop :=
  ∃ (s : C.Hom X Y) (r : C.Hom Y X), C.comp r s = C.id X

/-- Closure of a class of objects `S` under all finite colimits (built inductively from
generators, initial objects, binary coproducts, coequalizers, and pushouts). -/
inductive FinColimClosure (C : SmallCat) (S : C.Obj → Prop) : C.Obj → Prop where
  | of_gen {X : C.Obj} : S X → FinColimClosure C S X
  | initial {I : C.Obj} : IsInitial C I → FinColimClosure C S I
  | coprod {A B P : C.Obj} :
      FinColimClosure C S A → FinColimClosure C S B →
      IsBinaryCoproduct C A B P → FinColimClosure C S P
  | coeq {A B Q : C.Obj} {u v : C.Hom A B} :
      FinColimClosure C S A → FinColimClosure C S B →
      IsCoequalizer C A B Q u v → FinColimClosure C S Q
  | pushout {A B K P : C.Obj} {f : C.Hom K A} {g : C.Hom K B} :
      FinColimClosure C S A → FinColimClosure C S B → FinColimClosure C S K →
      IsPushout C A B K P f g → FinColimClosure C S P

/-- Image of a class of objects `S` under a functor `F`. -/
def ImagePred {C D : SmallCat} (F : FunctorData C D) (S : C.Obj → Prop) (Y : D.Obj) : Prop :=
  ∃ X : C.Obj, S X ∧ F.obj X = Y

/-- `C` is generated under filtered (directed) colimits by objects in `P`. -/
def GeneratedByFilteredColimits (C : SmallCat) (P : C.Obj → Prop) : Prop :=
  ∀ X : C.Obj,
    ∃ (F : DirDiag C) (c : Cocone C F),
      (∀ i, P (F.obj i)) ∧ c.apex = X ∧ IsColimit C F c

/-- `X` is a retract of some object in `P`. -/
def IsRetractOfClass (C : SmallCat) (P : C.Obj → Prop) (X : C.Obj) : Prop :=
  ∃ Y : C.Obj, P Y ∧ IsRetract C X Y

/-! ### Part D: Concrete Non-Vacuous Realization (`setCat` ⇄ `monCat`) -/

/-- The category of sets (`Type 0`) and functions. -/
def setCat : SmallCat where
  Obj := Type 0
  Hom := fun X Y => X → Y
  id := fun _ x => x
  comp := fun g f x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- A first-principles monoid. -/
structure MonoidData : Type 1 where
  Carrier : Type 0
  one : Carrier
  mul : Carrier → Carrier → Carrier
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)

/-- A monoid homomorphism. -/
structure MonHom (M N : MonoidData) : Type 0 where
  toFun : M.Carrier → N.Carrier
  map_one : toFun M.one = N.one
  map_mul : ∀ a b, toFun (M.mul a b) = N.mul (toFun a) (toFun b)

/-- The category of monoids and monoid homomorphisms. -/
def monCat : SmallCat where
  Obj := MonoidData
  Hom := MonHom
  id := fun _ => ⟨fun x => x, rfl, fun _ _ => rfl⟩
  comp := fun g f =>
    ⟨fun x => g.toFun (f.toFun x),
     Eq.trans (congrArg g.toFun f.map_one) g.map_one,
     fun a b => Eq.trans (congrArg g.toFun (f.map_mul a b)) (g.map_mul (f.toFun a) (f.toFun b))⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Free monoid on a set `X` (`List X` with `[]` and `++`). -/
def freeMonObj (X : Type 0) : MonoidData where
  Carrier := List X
  one := []
  mul := List.append
  one_mul := List.nil_append
  mul_one := List.append_nil
  mul_assoc := List.append_assoc

/-- Extension of `g : X -> M.Carrier` to a monoid homomorphism `List X -> M`. -/
def listEval {X : Type 0} {M : MonoidData} (g : X → M.Carrier) : List X → M.Carrier
  | [] => M.one
  | a :: xs => M.mul (g a) (listEval g xs)

/-- The concrete free-forgetful adjunction `Free -| Forget : setCat ⇄ monCat`. -/
def freeMonAdj : Adjunction setCat monCat where
  L := {
    obj := freeMonObj
    map := fun f =>
      ⟨List.map f, rfl, fun a b => List.map_append⟩
    map_id := fun _ => by
      congr
      funext xs
      exact List.map_id xs
    map_comp := fun g f => by
      congr
      funext xs
      induction xs with
      | nil => rfl
      | cons x xs ih => exact congrArg (List.cons (g (f x))) ih
  }
  R := {
    obj := MonoidData.Carrier
    map := MonHom.toFun
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  toRight := fun f x => f.toFun [x]
  toLeft := fun {_ M} g =>
    ⟨listEval g, rfl, fun a b => by
      induction a with
      | nil =>
        exact (M.one_mul (listEval g b)).symm
      | cons x xs ih =>
        exact Eq.trans (congrArg (M.mul (g x)) ih) (M.mul_assoc (g x) (listEval g xs) (listEval g b)).symm⟩
  left_inv := fun {_ M} f => by
    cases f with
    | mk toFun map_one map_mul =>
      congr
      funext xs
      induction xs with
      | nil => exact map_one.symm
      | cons x xs ih =>
        exact Eq.trans (congrArg (M.mul (toFun [x])) ih) (map_mul [x] xs).symm
  right_inv := fun {_ M} g => by
    funext x
    exact M.mul_one (g x)
  nat_right := fun _ _ => rfl

/--
Main theorem resolving MO-468629 (*Compact objects in categories of categories*):

1. **Left Adjoints Preserve Compactness (Lurie, HTT Prop. 5.5.7.2)**:
   For any adjunction `L -| R : C ⇄ D`, if `R` preserves filtered colimits, then `L` sends
   every compact object of `C` to a compact object of `D`.
2. **Closure Under Finite Colimits and Retracts (Lurie, HTT Cor. 5.3.4.15)**:
   In any category `C`, compact objects are closed under initial objects, binary coproducts,
   coequalizers, pushouts, and retracts; hence every object in `FinColimClosure C S` is
   compact whenever every generator in `S` is compact.
3. **Exact Characterization of Compact Objects (Lurie, HTT Prop. 5.3.4.17 & Cor. 5.5.7.4)**:
   Given an adjunction `L -| R : C ⇄ D` with `R` preserving filtered colimits, a family `S`
   of compact objects in `C` (e.g. `{Delta^n}` in `Cat^{small}`), and assuming `D` is
   generated under filtered colimits by `FinColimClosure D (ImagePred L S)` (as for
   `Cat^{small, stable}` with `Perf(Delta^n)`), an object `X` of `D` is compact **if and
   only if** `X` is a retract of a finite colimit of generators `L(G)` (`G in S`).
4. **Non-Vacuous Concrete Realization (`Free -| Forget : setCat ⇄ monCat`)**:
   - `freeMonAdj.R` (`Forget`) preserves all filtered colimits;
   - `PUnit` is compact in `setCat`, hence `freeMonAdj.L.obj PUnit` (`List PUnit`) is
     compact in `monCat`;
   - `Nat` is **not** compact in `setCat`, and `freeMonAdj.L.obj Nat` (`List Nat`) is
     **not** compact in `monCat`.
-/
theorem main :
    (∀ (C D : SmallCat) (adj : Adjunction C D),
      PreservesFilteredColimits adj.R →
      ∀ X : C.Obj, IsCompact C X → IsCompact D (adj.L.obj X)) ∧
    (∀ (C : SmallCat),
      (∀ I : C.Obj, IsInitial C I → IsCompact C I) ∧
      (∀ A B S : C.Obj, IsCompact C A → IsCompact C B →
        IsBinaryCoproduct C A B S → IsCompact C S) ∧
      (∀ (A B Q : C.Obj) (u v : C.Hom A B), IsCompact C A → IsCompact C B →
        IsCoequalizer C A B Q u v → IsCompact C Q) ∧
      (∀ (A B K P : C.Obj) (f : C.Hom K A) (g : C.Hom K B),
        IsCompact C A → IsCompact C B → IsCompact C K →
        IsPushout C A B K P f g → IsCompact C P) ∧
      (∀ X Y : C.Obj, IsCompact C Y → IsRetract C X Y → IsCompact C X)) ∧
    (∀ (C D : SmallCat) (adj : Adjunction C D) (S : C.Obj → Prop),
      PreservesFilteredColimits adj.R →
      (∀ G : C.Obj, S G → IsCompact C G) →
      GeneratedByFilteredColimits D (FinColimClosure D (ImagePred adj.L S)) →
      ∀ X : D.Obj,
        IsCompact D X ↔ IsRetractOfClass D (FinColimClosure D (ImagePred adj.L S)) X) ∧
    (PreservesFilteredColimits freeMonAdj.R ∧
     IsCompact setCat PUnit ∧
     IsCompact monCat (freeMonAdj.L.obj PUnit) ∧
     ¬ IsCompact setCat Nat ∧
     ¬ IsCompact monCat (freeMonAdj.L.obj Nat)) := by
  sorry

end OMA.S_mo_468629
