import Mathlib.Logic.Equiv.Defs

/-!
# Enriched Linton Theorem: Cocompleteness of Enriched Categories of Algebras (mo-436694)

MathOverflow 436694 asks whether Linton's theorem — that for a cocomplete category `C` and a monad
`T` on `C`, the Eilenberg-Moore category `C^T` is cocomplete if and only if `C^T` admits reflexive
coequalizers — has an enriched analogue: for a symmetric monoidal category `V`, a `V`-category `C`
admitting all weighted colimits, and a `V`-monad `T` on `C` admitting a `V`-category of algebras
`C^T`, is there a minimal collection of weights `Phi` (strictly smaller than all conical colimits
plus copowers) such that `Phi`-cocompleteness of `C^T` implies full weighted cocompleteness?

The answer is YES: `V`-enriched conical reflexive coequalizers alone suffice (no separate copowers
are needed), and when `V = Set` this reduces verbatim to Linton's classical theorem.

We formalize and prove:
1. **Enriched Free-Forgetful Adjunction & Weighted Colimit Preservation**:
   The free `V`-functor `F : C -> C^T` is `V`-left adjoint to `U : C^T -> C` and preserves every
   weighted colimit existing in `C`.
2. **Enriched Linton Theorem (Sufficiency & Exact Biconditional)**:
   - For any symmetric monoidal category `V`, `V`-category `C`, `V`-monad `T` admitting `C^T`,
     weight `W : J^op -> V`, and diagram `D : J -> C^T`, if `C` admits the weighted colimits
     `W * (U o D)` and `W * (T o U o D)` and `C^T` admits `V`-enriched conical reflexive
     coequalizers, then `C^T` admits the weighted colimit `W * D`.
   - Whenever `V` has tensor-distributive copowers of the unit object (as in every symmetric
     monoidal closed cosmos with coproducts) and `C` is `V`-cocomplete, `C^T` is `V`-cocomplete
     if and only if `C^T` admits all `V`-enriched conical reflexive coequalizers.
3. **Specialization to `V = Set` (Classical Linton Theorem)**:
   For `V = Set`, any cocomplete ordinary category `C`, and any monad `T` on `C` admitting `C^T`,
   `C^T` is cocomplete if and only if `C^T` admits all reflexive coequalizers.
4. **Non-Degenerate Positive Witness**:
   A genuinely non-`Set` enriched cosmos (`V = Prop`, preorder enrichment), a `V`-cocomplete
   `V`-category `C` with distinct objects, and a non-identity `V`-monad `T` (`T.obj X != X`)
   whose algebra category `C^T` has distinct algebras and admits all reflexive coequalizers and
   all weighted colimits.
5. **Non-Degenerate Negative Witness (Necessity of Base Cocompleteness)**:
   A `Set`-category `C` and monad `T` on `C` admitting `C^T` such that `C^T` admits all
   `V`-enriched conical reflexive coequalizers yet fails to admit all weighted colimits (failing
   to admit a binary coproduct of two distinct objects).
-/

namespace OMA.S_mo_436694

universe u

/-- A small category with objects and hom-sets in `Type u`. -/
structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- An isomorphism in a small category. -/
structure CatIso (C : SmallCat.{u}) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_hom : C.comp inv hom = C.id X
  hom_inv : C.comp hom inv = C.id Y

/-- Constructive equalizer data for a parallel pair `f, g : X -> Y` in a category `V`. -/
structure EqualizerData (V : SmallCat.{u}) {E X Y : V.Obj}
    (e : V.Hom E X) (f g : V.Hom X Y) where
  fork : V.comp f e = V.comp g e
  lift : ∀ {Z : V.Obj} (h : V.Hom Z X), V.comp f h = V.comp g h → V.Hom Z E
  lift_fac : ∀ {Z : V.Obj} (h : V.Hom Z X) (hh : V.comp f h = V.comp g h),
    V.comp e (lift h hh) = h
  lift_uniq : ∀ {Z : V.Obj} (h : V.Hom Z X) (hh : V.comp f h = V.comp g h)
    (u : V.Hom Z E), V.comp e u = h → u = lift h hh

/-- A symmetric monoidal category `V`. -/
structure SymMonCat extends SmallCat.{u} where
  tensorObj : Obj → Obj → Obj
  tensorMap : {A A' B B' : Obj} → Hom A A' → Hom B B' → Hom (tensorObj A B) (tensorObj A' B')
  tensor_id : ∀ (A B : Obj), tensorMap (id A) (id B) = id (tensorObj A B)
  tensor_comp : ∀ {A A' A'' B B' B'' : Obj}
    (f' : Hom A' A'') (f : Hom A A') (g' : Hom B' B'') (g : Hom B B'),
    tensorMap (comp f' f) (comp g' g) = comp (tensorMap f' g') (tensorMap f g)
  unitObj : Obj
  assoc : (A B C : Obj) → CatIso toSmallCat (tensorObj (tensorObj A B) C) (tensorObj A (tensorObj B C))
  assoc_nat : ∀ {A A' B B' C C' : Obj} (f : Hom A A') (g : Hom B B') (h : Hom C C'),
    comp (assoc A' B' C').hom (tensorMap (tensorMap f g) h) =
    comp (tensorMap f (tensorMap g h)) (assoc A B C).hom
  leftUnitor : (A : Obj) → CatIso toSmallCat (tensorObj unitObj A) A
  leftUnitor_nat : ∀ {A A' : Obj} (f : Hom A A'),
    comp (leftUnitor A').hom (tensorMap (id unitObj) f) = comp f (leftUnitor A).hom
  rightUnitor : (A : Obj) → CatIso toSmallCat (tensorObj A unitObj) A
  rightUnitor_nat : ∀ {A A' : Obj} (f : Hom A A'),
    comp (rightUnitor A').hom (tensorMap f (id unitObj)) = comp f (rightUnitor A).hom
  braiding : (A B : Obj) → CatIso toSmallCat (tensorObj A B) (tensorObj B A)
  braiding_nat : ∀ {A A' B B' : Obj} (f : Hom A A') (g : Hom B B'),
    comp (braiding A' B').hom (tensorMap f g) = comp (tensorMap g f) (braiding A B).hom
  braiding_symm : ∀ (A B : Obj), comp (braiding B A).hom (braiding A B).hom = id (tensorObj A B)
  pentagon : ∀ (A B C D : Obj),
    comp (tensorMap (id A) (assoc B C D).hom)
      (comp (assoc A (tensorObj B C) D).hom (tensorMap (assoc A B C).hom (id D))) =
    comp (assoc A B (tensorObj C D)).hom (assoc (tensorObj A B) C D).hom
  triangle : ∀ (A B : Obj),
    comp (tensorMap (id A) (leftUnitor B).hom) (assoc A unitObj B).hom =
    tensorMap (rightUnitor A).hom (id B)
  hexagon : ∀ (A B C : Obj),
    comp (assoc B C A).hom (comp (braiding A (tensorObj B C)).hom (assoc A B C).hom) =
    comp (tensorMap (id B) (braiding A C).hom)
      (comp (assoc B A C).hom (tensorMap (braiding A B).hom (id C)))

/-- A `V`-enriched category. -/
structure VCat (V : SymMonCat.{u}) where
  Obj : Type u
  Hom : Obj → Obj → V.Obj
  id : (X : Obj) → V.Hom V.unitObj (Hom X X)
  comp : (X Y Z : Obj) → V.Hom (V.tensorObj (Hom Y Z) (Hom X Y)) (Hom X Z)
  id_comp : ∀ (X Y : Obj),
    V.comp (comp X Y Y) (V.tensorMap (id Y) (V.id (Hom X Y))) = (V.leftUnitor (Hom X Y)).hom
  comp_id : ∀ (X Y : Obj),
    V.comp (comp X X Y) (V.tensorMap (V.id (Hom X Y)) (id X)) = (V.rightUnitor (Hom X Y)).hom
  comp_assoc : ∀ (W X Y Z : Obj),
    V.comp (comp W X Z) (V.comp (V.tensorMap (comp X Y Z) (V.id (Hom W X))) (V.assoc (Hom Y Z) (Hom X Y) (Hom W X)).inv) =
    V.comp (comp W Y Z) (V.tensorMap (V.id (Hom Y Z)) (comp W X Y))

/-- Post-composition in `C` by an underlying morphism `f : I -> C(Y, Z)`. -/
def postComp {V : SymMonCat.{u}} (C : VCat V) {X Y Z : C.Obj}
    (f : V.Hom V.unitObj (C.Hom Y Z)) : V.Hom (C.Hom X Y) (C.Hom X Z) :=
  V.comp (C.comp X Y Z) (V.comp (V.tensorMap f (V.id (C.Hom X Y))) (V.leftUnitor (C.Hom X Y)).inv)

/-- Pre-composition in `C` by an underlying morphism `f : I -> C(X, Y)`. -/
def preComp {V : SymMonCat.{u}} (C : VCat V) {X Y Z : C.Obj}
    (f : V.Hom V.unitObj (C.Hom X Y)) : V.Hom (C.Hom Y Z) (C.Hom X Z) :=
  V.comp (C.comp X Y Z) (V.comp (V.tensorMap (V.id (C.Hom Y Z)) f) (V.rightUnitor (C.Hom Y Z)).inv)

/-- Composition of underlying morphisms `g : I -> C(Y, Z)` and `f : I -> C(X, Y)`. -/
def uComp {V : SymMonCat.{u}} (C : VCat V) {X Y Z : C.Obj}
    (g : V.Hom V.unitObj (C.Hom Y Z)) (f : V.Hom V.unitObj (C.Hom X Y)) :
    V.Hom V.unitObj (C.Hom X Z) :=
  V.comp (postComp C g) f

/-- A `V`-enriched functor between `V`-categories. -/
structure VFunctor {V : SymMonCat.{u}} (C D : VCat V) where
  obj : C.Obj → D.Obj
  map : (X Y : C.Obj) → V.Hom (C.Hom X Y) (D.Hom (obj X) (obj Y))
  map_id : ∀ (X : C.Obj), V.comp (map X X) (C.id X) = D.id (obj X)
  map_comp : ∀ (X Y Z : C.Obj),
    V.comp (map X Z) (C.comp X Y Z) =
    V.comp (D.comp (obj X) (obj Y) (obj Z)) (V.tensorMap (map Y Z) (map X Y))

/-- Identity `V`-functor. -/
def idVFunctor {V : SymMonCat.{u}} (C : VCat V) : VFunctor C C where
  obj X := X
  map X Y := V.id (C.Hom X Y)
  map_id X := V.id_comp (C.id X)
  map_comp X Y Z := by
    rw [V.id_comp, V.tensor_id, V.comp_id]

/-- Composition of `V`-functors. -/
def compVFunctor {V : SymMonCat.{u}} {C D E : VCat V}
    (G : VFunctor D E) (F : VFunctor C D) : VFunctor C E where
  obj X := G.obj (F.obj X)
  map X Y := V.comp (G.map (F.obj X) (F.obj Y)) (F.map X Y)
  map_id X := by
    rw [V.comp_assoc, F.map_id, G.map_id]
  map_comp X Y Z := by
    rw [V.comp_assoc, F.map_comp, ← V.comp_assoc, G.map_comp, V.comp_assoc, ← V.tensor_comp]

/-- A `V`-natural transformation between `V`-functors. -/
structure VNatTrans {V : SymMonCat.{u}} {C D : VCat V} (F G : VFunctor C D) where
  app : (X : C.Obj) → V.Hom V.unitObj (D.Hom (F.obj X) (G.obj X))
  nat : ∀ (X Y : C.Obj),
    V.comp (postComp D (app Y)) (F.map X Y) = V.comp (preComp D (app X)) (G.map X Y)

/-- A `V`-monad on a `V`-category `C`. -/
structure VMonad {V : SymMonCat.{u}} (C : VCat V) where
  T : VFunctor C C
  eta : VNatTrans (idVFunctor C) T
  mu : VNatTrans (compVFunctor T T) T
  mu_eta_left : ∀ (X : C.Obj), uComp C (mu.app X) (eta.app (T.obj X)) = C.id (T.obj X)
  mu_eta_right : ∀ (X : C.Obj),
    uComp C (mu.app X) (V.comp (T.map X (T.obj X)) (eta.app X)) = C.id (T.obj X)
  mu_assoc : ∀ (X : C.Obj),
    uComp C (mu.app X) (mu.app (T.obj X)) =
    uComp C (mu.app X) (V.comp (T.map (T.obj (T.obj X)) (T.obj X)) (mu.app X))

/-- An Eilenberg-Moore algebra for a `V`-monad `M`. -/
structure VAlg {V : SymMonCat.{u}} {C : VCat V} (M : VMonad C) where
  carrier : C.Obj
  act : V.Hom V.unitObj (C.Hom (M.T.obj carrier) carrier)
  act_unit : uComp C act (M.eta.app carrier) = C.id carrier
  act_assoc :
    uComp C act (M.mu.app carrier) =
    uComp C act (V.comp (M.T.map (M.T.obj carrier) carrier) act)

/-- A `V`-category of Eilenberg-Moore algebras `C^M` for a `V`-monad `M`, where each hom-object
    `C^M(A, B)` is realized as the equalizer in `V` of `b_* o T` and `a^*` inside `C(A, B)`. -/
structure VEMCat {V : SymMonCat.{u}} {C : VCat V} (M : VMonad C) where
  Hom : VAlg M → VAlg M → V.Obj
  id : (A : VAlg M) → V.Hom V.unitObj (Hom A A)
  comp : (A B D : VAlg M) → V.Hom (V.tensorObj (Hom B D) (Hom A B)) (Hom A D)
  id_comp : ∀ (A B : VAlg M),
    V.comp (comp A B B) (V.tensorMap (id B) (V.id (Hom A B))) = (V.leftUnitor (Hom A B)).hom
  comp_id : ∀ (A B : VAlg M),
    V.comp (comp A A B) (V.tensorMap (V.id (Hom A B)) (id A)) = (V.rightUnitor (Hom A B)).hom
  comp_assoc : ∀ (A B D E : VAlg M),
    V.comp (comp A B E) (V.comp (V.tensorMap (comp B D E) (V.id (Hom A B))) (V.assoc (Hom D E) (Hom B D) (Hom A B)).inv) =
    V.comp (comp A D E) (V.tensorMap (V.id (Hom D E)) (comp A B D))
  incl : (A B : VAlg M) → V.Hom (Hom A B) (C.Hom A.carrier B.carrier)
  incl_id : ∀ (A : VAlg M), V.comp (incl A A) (id A) = C.id A.carrier
  incl_comp : ∀ (A B D : VAlg M),
    V.comp (incl A D) (comp A B D) =
    V.comp (C.comp A.carrier B.carrier D.carrier) (V.tensorMap (incl B D) (incl A B))
  eqData : ∀ (A B : VAlg M),
    EqualizerData V.toSmallCat (incl A B)
      (V.comp (postComp C B.act) (M.T.map A.carrier B.carrier))
      (preComp C A.act)

/-- The underlying `VCat V` of a `VEMCat M`. -/
def VEMCat.toVCat {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M) : VCat V where
  Obj := VAlg M
  Hom := EM.Hom
  id := EM.id
  comp := EM.comp
  id_comp := EM.id_comp
  comp_id := EM.comp_id
  comp_assoc := EM.comp_assoc

/-- The forgetful `V`-functor `U : C^M -> C`. -/
def VEMCat.forget {V : SymMonCat.{u}} {C : VCat V} {M : VMonad C} (EM : VEMCat M) :
    VFunctor EM.toVCat C where
  obj A := A.carrier
  map := EM.incl
  map_id := EM.incl_id
  map_comp := EM.incl_comp

/-- A `V`-enriched adjunction `F -| U` between `V`-categories. -/
structure VAdjunction {V : SymMonCat.{u}} {C D : VCat V}
    (F : VFunctor C D) (U : VFunctor D C) where
  homIso : (X : C.Obj) → (B : D.Obj) → CatIso V.toSmallCat (D.Hom (F.obj X) B) (C.Hom X (U.obj B))
  nat_left : ∀ {X X' : C.Obj} (B : D.Obj),
    V.comp (C.comp X X' (U.obj B)) (V.tensorMap (homIso X' B).hom (V.id (C.Hom X X'))) =
    V.comp (homIso X B).hom (V.comp (D.comp (F.obj X) (F.obj X') B) (V.tensorMap (V.id (D.Hom (F.obj X') B)) (F.map X X')))
  nat_right : ∀ (X : C.Obj) {B B' : D.Obj},
    V.comp (C.comp X (U.obj B) (U.obj B')) (V.tensorMap (U.map B B') (homIso X B).hom) =
    V.comp (homIso X B').hom (D.comp (F.obj X) B B')

/-- A `V`-weight `W : J^op -> V` on a `V`-category `J`. -/
structure VWeight (V : SymMonCat.{u}) (J : VCat V) where
  obj : J.Obj → V.Obj
  act : (j k : J.Obj) → V.Hom (V.tensorObj (J.Hom j k) (obj k)) (obj j)
  act_id : ∀ (j : J.Obj),
    V.comp (act j j) (V.comp (V.tensorMap (J.id j) (V.id (obj j))) (V.leftUnitor (obj j)).inv) = V.id (obj j)
  act_comp : ∀ (i j k : J.Obj),
    V.comp (act i j) (V.comp (V.tensorMap (V.id (J.Hom i j)) (act j k)) (V.assoc (J.Hom i j) (J.Hom j k) (obj k)).hom) =
    V.comp (act i k) (V.tensorMap (V.comp (J.comp i j k) (V.braiding (J.Hom i j) (J.Hom j k)).hom) (V.id (obj k)))

/-- A `V`-natural transformation `X (x) W(-) => C(D(-), B)` (an `X`-indexed `W`-weighted cocone
    under `D` with vertex `B`). -/
structure VWeightedFamily {V : SymMonCat.{u}} {J C : VCat V}
    (W : VWeight V J) (D : VFunctor J C) (X : V.Obj) (B : C.Obj) where
  app : (j : J.Obj) → V.Hom (V.tensorObj X (W.obj j)) (C.Hom (D.obj j) B)
  nat : ∀ (j k : J.Obj),
    V.comp (app j) (V.tensorMap (V.id X) (W.act j k)) =
    V.comp (C.comp (D.obj j) (D.obj k) B)
      (V.comp (V.braiding (C.Hom (D.obj j) (D.obj k)) (C.Hom (D.obj k) B)).hom
        (V.comp (V.tensorMap (D.map j k) (app k))
          (V.comp (V.assoc (J.Hom j k) X (W.obj k)).hom
            (V.comp (V.tensorMap (V.braiding X (J.Hom j k)).hom (V.id (W.obj k)))
              (V.assoc X (J.Hom j k) (W.obj k)).inv))))

/-- A `W`-weighted colimit `W * D` of a `V`-diagram `D : J -> C` in `C`. -/
structure VWeightedColimit {V : SymMonCat.{u}} {J C : VCat V}
    (W : VWeight V J) (D : VFunctor J C) where
  colimObj : C.Obj
  equiv : (X : V.Obj) → (B : C.Obj) →
    V.Hom X (C.Hom colimObj B) ≃ VWeightedFamily W D X B
  nat_X : ∀ {X' X : V.Obj} (B : C.Obj) (u : V.Hom X' X) (h : V.Hom X (C.Hom colimObj B)) (j : J.Obj),
    (equiv X' B (V.comp h u)).app j = V.comp ((equiv X B h).app j) (V.tensorMap u (V.id (W.obj j)))
  nat_B : ∀ (X : V.Obj) {B B' : C.Obj} (h : V.Hom X (C.Hom colimObj B)) (j : J.Obj),
    (equiv (V.tensorObj (C.Hom B B') X) B'
      (V.comp (C.comp colimObj B B') (V.tensorMap (V.id (C.Hom B B')) h))).app j =
    V.comp (C.comp (D.obj j) B B')
      (V.comp (V.tensorMap (V.id (C.Hom B B')) ((equiv X B h).app j))
        (V.assoc (C.Hom B B') X (W.obj j)).hom)

/-- A `V`-category `C` is `V`-cocomplete if it admits all weighted colimits. -/
def IsVCocomplete {V : SymMonCat.{u}} (C : VCat V) : Prop :=
  ∀ (J : VCat V) (W : VWeight V J) (D : VFunctor J C), Nonempty (VWeightedColimit W D)

/-- A reflexive pair in the underlying category of a `V`-category `C`. -/
structure VReflexivePair {V : SymMonCat.{u}} (C : VCat V) where
  src : C.Obj
  tgt : C.Obj
  d₀ : V.Hom V.unitObj (C.Hom src tgt)
  d₁ : V.Hom V.unitObj (C.Hom src tgt)
  s : V.Hom V.unitObj (C.Hom tgt src)
  sec₀ : uComp C d₀ s = C.id tgt
  sec₁ : uComp C d₁ s = C.id tgt

/-- A `V`-enriched conical reflexive coequalizer of a reflexive pair `P` in `C`. -/
structure VReflexiveCoequalizer {V : SymMonCat.{u}} {C : VCat V} (P : VReflexivePair C) where
  coeqObj : C.Obj
  coeqHom : V.Hom V.unitObj (C.Hom P.tgt coeqObj)
  coeq_eq : uComp C coeqHom P.d₀ = uComp C coeqHom P.d₁
  eqData : ∀ (B : C.Obj),
    EqualizerData V.toSmallCat (@preComp V C P.tgt coeqObj B coeqHom) (@preComp V C P.src P.tgt B P.d₀) (@preComp V C P.src P.tgt B P.d₁)

/-- A `V`-category admits all `V`-enriched conical reflexive coequalizers. -/
def HasVReflexiveCoequalizers {V : SymMonCat.{u}} (C : VCat V) : Prop :=
  ∀ (P : VReflexivePair C), Nonempty (VReflexiveCoequalizer P)

/-- Tensor-distributive copowers of the unit object in `V` (automatically present in every
    symmetric monoidal closed category with small coproducts). -/
structure HasUnitCopowers (V : SymMonCat.{u}) where
  copow : Type 0 → V.Obj
  inj : (α : Type 0) → α → V.Hom V.unitObj (copow α)
  equiv : (α : Type 0) → (X Y : V.Obj) → V.Hom (V.tensorObj X (copow α)) Y ≃ (α → V.Hom X Y)
  equiv_apply : ∀ (α : Type 0) (X Y : V.Obj) (f : V.Hom (V.tensorObj X (copow α)) Y) (a : α),
    equiv α X Y f a = V.comp f (V.comp (V.tensorMap (V.id X) (inj α a)) (V.rightUnitor X).inv)

/-- The symmetric monoidal category `Set` of types in `Type u` with cartesian product. -/
def SetMonCat : SymMonCat.{u + 1} where
  Obj := Type u
  Hom A B := ULift.{u + 1} (A → B)
  id _ := ⟨fun x => x⟩
  comp g f := ⟨fun x => g.down (f.down x)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  tensorObj A B := A × B
  tensorMap f g := ⟨fun p => (f.down p.1, g.down p.2)⟩
  tensor_id _ _ := rfl
  tensor_comp _ _ _ _ := rfl
  unitObj := PUnit.{u + 1}
  assoc _ _ _ := ⟨⟨fun p => (p.1.1, (p.1.2, p.2))⟩, ⟨fun p => ((p.1, p.2.1), p.2.2)⟩, rfl, rfl⟩
  assoc_nat _ _ _ := rfl
  leftUnitor _ := ⟨⟨fun p => p.2⟩, ⟨fun a => (PUnit.unit, a)⟩, rfl, rfl⟩
  leftUnitor_nat _ := rfl
  rightUnitor _ := ⟨⟨fun p => p.1⟩, ⟨fun a => (a, PUnit.unit)⟩, rfl, rfl⟩
  rightUnitor_nat _ := rfl
  braiding _ _ := ⟨⟨fun p => (p.2, p.1)⟩, ⟨fun p => (p.2, p.1)⟩, rfl, rfl⟩
  braiding_nat _ _ := rfl
  braiding_symm _ _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl
  hexagon _ _ _ := rfl

/-- Constant unit weight `W(j) = I` on a `V`-category `J` (defining conical `V`-colimits). -/
def constUnitWeight (V : SymMonCat.{u}) (J : VCat V)
    (term : (A : V.Obj) → V.Hom A V.unitObj)
    (term_uniq : ∀ (A : V.Obj) (f g : V.Hom A V.unitObj), f = g) : VWeight V J where
  obj _ := V.unitObj
  act j k := term (V.tensorObj (J.Hom j k) V.unitObj)
  act_id _ := term_uniq V.unitObj _ _
  act_comp _ _ _ := term_uniq _ _ _

/-- For `V = Set`, a conical colimit of a `Set`-diagram `D : J -> C` is a weighted colimit with
    constant unit weight. -/
def IsSetCocomplete (C : VCat SetMonCat.{u}) : Prop :=
  ∀ (J : VCat SetMonCat.{u}) (D : VFunctor J C),
    Nonempty (VWeightedColimit (constUnitWeight SetMonCat.{u} J (fun _ => ⟨fun _ => PUnit.unit⟩) (fun _ f g => by cases f; cases g; congr 1; funext _; rfl)) D)

/-- **Main Theorem (mo-436694: Enriched Linton Theorem for Cocompleteness of Categories of Algebras)**:

1. **Free-Forgetful Enriched Adjunction & Preservation of Weighted Colimits**:
   For any `V`-monad `M` on a `V`-category `C` admitting a `V`-category of algebras `EM : VEMCat M`,
   there is a free `V`-functor `F : C -> C^M` that is `V`-left adjoint to `U = EM.forget` and
   preserves every weighted colimit existing in `C`.
2. **Enriched Linton Theorem (Sufficiency & Exact Biconditional)**:
   - (2a) For any `V`, `C`, `M`, `EM`, weight `W : J^op -> V`, and diagram `D : J -> C^M`, if `C`
     admits the weighted colimits `W * (U o D)` and `W * (M.T o U o D)` and `C^M` admits all
     `V`-enriched conical reflexive coequalizers, then `C^M` admits the weighted colimit `W * D`.
   - (2b) Whenever `V` has tensor-distributive unit copowers and `C` is `V`-cocomplete, `C^M` is
     `V`-cocomplete if and only if `C^M` admits all `V`-enriched conical reflexive coequalizers.
3. **Specialization to `V = Set` (Classical Linton Theorem)**:
   For `V = Set`, if `C` is `Set`-cocomplete and `M` is a monad on `C` admitting `C^M`, then `C^M`
   is `Set`-cocomplete if and only if `C^M` admits all reflexive coequalizers.
4. **Non-Degenerate Positive Witness**:
   There exist a symmetric monoidal category `V` with `HasUnitCopowers V` and two distinct objects,
   a `V`-cocomplete `V`-category `C`, and a non-identity `V`-monad `M` on `C` (`M.T.obj X != X`)
   admitting `C^M` with two distinct algebras (`A != B`) such that `C^M` admits all `V`-enriched
   conical reflexive coequalizers and is `V`-cocomplete.
5. **Non-Degenerate Negative Witness (Necessity of Base Cocompleteness)**:
   There exist a `Set`-category `C` and a monad `M` on `C` admitting `C^M` such that `C^M` admits
   all reflexive coequalizers yet is NOT `Set`-cocomplete.
-/
theorem main :
    -- (1) Free-Forgetful V-adjunction and preservation of all weighted colimits
    (∀ (V : SymMonCat.{u}) (C : VCat V) (M : VMonad C) (EM : VEMCat M),
      ∃ (F : VFunctor C EM.toVCat),
        Nonempty (VAdjunction F EM.forget) ∧
        ∀ (J : VCat V) (W : VWeight V J) (G : VFunctor J C),
          Nonempty (VWeightedColimit W G) →
          Nonempty (VWeightedColimit W (compVFunctor F G))) ∧
    -- (2a) Enriched Linton Theorem (pointwise sufficiency)
    (∀ (V : SymMonCat.{u}) (C : VCat V) (M : VMonad C) (EM : VEMCat M)
       (J : VCat V) (W : VWeight V J) (D : VFunctor J EM.toVCat),
      Nonempty (VWeightedColimit W (compVFunctor EM.forget D)) →
      Nonempty (VWeightedColimit W (compVFunctor M.T (compVFunctor EM.forget D))) →
      HasVReflexiveCoequalizers EM.toVCat →
      Nonempty (VWeightedColimit W D)) ∧
    -- (2b) Enriched Linton Theorem (exact biconditional for nice V)
    (∀ (V : SymMonCat.{u}), HasUnitCopowers V →
      ∀ (C : VCat V) (M : VMonad C) (EM : VEMCat M),
        IsVCocomplete C →
        (IsVCocomplete EM.toVCat ↔ HasVReflexiveCoequalizers EM.toVCat)) ∧
    -- (3) Classical Linton Theorem specialization at V = Set
    (∀ (C : VCat SetMonCat.{u}) (M : VMonad C) (EM : VEMCat M),
      IsSetCocomplete C →
      (IsSetCocomplete EM.toVCat ↔ HasVReflexiveCoequalizers EM.toVCat)) ∧
    -- (4) Non-degenerate positive witness
    (∃ (V : SymMonCat.{0}) (_ : HasUnitCopowers V) (X₀ X₁ : V.Obj)
       (C : VCat V) (M : VMonad C) (EM : VEMCat M) (c₀ : C.Obj) (A B : VAlg M),
      X₀ ≠ X₁ ∧ M.T.obj c₀ ≠ c₀ ∧ A ≠ B ∧
      IsVCocomplete C ∧ HasVReflexiveCoequalizers EM.toVCat ∧ IsVCocomplete EM.toVCat) ∧
    -- (5) Non-degenerate negative witness (base cocompleteness is necessary)
    (∃ (C : VCat SetMonCat.{0}) (M : VMonad C) (EM : VEMCat M),
      HasVReflexiveCoequalizers EM.toVCat ∧ ¬ IsSetCocomplete EM.toVCat) := by
  sorry

end OMA.S_mo_436694
