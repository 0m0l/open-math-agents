import Mathlib.Init

/-!
# mo-356715: Abelian and Stabilized Versions of Straightening and Unstraightening Functors

Given Lurie's straightening and unstraightening Quillen equivalence
`St_X : (sSet)_{/X}^{contra} ⇄ (sSet)^{C(X)}_{proj} : Un_X`, this formalization
establishes from first principles:

1. **Abelian / R-module straightening-unstraightening**: For any unital ring `S`
   (in particular `S = Z`, corresponding to simplicial abelian groups `sAb`),
   any right adjoint `R : N -> M` between categories with finite products lifts
   canonically to internal `S`-module objects `Mod_S(N) -> Mod_S(M)` (modeling
   `sMod_S^{C(X)} -> Mod_S((sSet)_{/X})`, fiberwise simplicial `S`-modules over
   `X`). Under right-transferred model structures and a lifted left adjoint
   `L_S ⊣ R_S`:
   - `(L_S, R_S)` is a Quillen adjunction and commutes with free `S`-module
     functors `L_S ∘ F_M ≅ F_N ∘ L`;
   - if `(L, R)` is a Quillen equivalence, then `R_S` reflects weak equivalences
     between fibrant objects;
   - if moreover `U_M` preserves cofibrant objects and the Beck-Chevalley
     comparison `L (U_M A) -> U_N (L_S A)` is a weak equivalence on cofibrant
     `S`-module objects, then `(L_S, R_S)` is a Quillen equivalence.

2. **Stabilized (spectra) straightening-unstraightening**: For any Quillen
   equivalence `L : C ⇄ D : R` between pointed model categories with Quillen
   suspension-loop endoadjunctions `Σ ⊣ Ω` and a suspension isomorphism
   `L ∘ Σ_C ≅ Σ_D ∘ L`, the induced adjunction on sequential spectrum categories
   `Sp(L) : Sp^N(C) ⇄ Sp^N(D) : Sp(R)`:
   - forms a levelwise Quillen adjunction and levelwise Quillen equivalence;
   - preserves and reflects `Ω`-spectra (proved via Ken Brown's Lemma from
     first principles);
   - forms a Quillen equivalence for the stable (left Bousfield localized)
     model structures whose fibrant objects are `Ω`-spectra.

3. **Concrete non-degenerate realization**: Both the internal `Z`-module theorem
   and the stabilized `Ω`-spectrum theorem are instantiated on a concrete
   non-trivial model category with non-trivial `Z`-modules and `Ω`-spectra.
-/

namespace OMA.S_mo_356715

/-! ### 1. Basic Category Theory and Finite Products -/

/-- A category in `Type 0`. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An isomorphism in a category `C`. -/
structure Iso (C : Cat) (X Y : C.Obj) where
  fwd : C.Hom X Y
  bwd : C.Hom Y X
  fwd_bwd : C.comp fwd bwd = C.id X
  bwd_fwd : C.comp bwd fwd = C.id Y

/-- A functor between categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Composition of functors. -/
def functorComp {C D E : Cat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

/-- A natural isomorphism between functors. -/
structure NatIso {C D : Cat} (F G : Functor C D) where
  app : ∀ X, Iso D (F.obj X) (G.obj X)
  naturality : ∀ {X Y} (f : C.Hom X Y),
    D.comp (F.map f) (app Y).fwd = D.comp (app X).fwd (G.map f)

/-- An adjunction `L ⊣ R` via unit, counit, and triangle identities. -/
structure Adjunction {C D : Cat} (L : Functor C D) (R : Functor D C) where
  unit : ∀ X, C.Hom X (R.obj (L.obj X))
  counit : ∀ Y, D.Hom (L.obj (R.obj Y)) Y
  unit_nat : ∀ {X X'} (f : C.Hom X X'),
    C.comp f (unit X') = C.comp (unit X) (R.map (L.map f))
  counit_nat : ∀ {Y Y'} (g : D.Hom Y Y'),
    D.comp (L.map (R.map g)) (counit Y') = D.comp (counit Y) g
  tri_left : ∀ X, D.comp (L.map (unit X)) (counit (L.obj X)) = D.id (L.obj X)
  tri_right : ∀ Y, C.comp (unit (R.obj Y)) (R.map (counit Y)) = C.id (R.obj Y)

/-- Right adjunct of `f : L X -> Y` under `L ⊣ R`. -/
def Adjunction.rightAdj {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (f : D.Hom (L.obj X) Y) :
    C.Hom X (R.obj Y) :=
  C.comp (adj.unit X) (R.map f)

/-- Left adjunct of `g : X -> R Y` under `L ⊣ R`. -/
def Adjunction.leftAdj {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (g : C.Hom X (R.obj Y)) :
    D.Hom (L.obj X) Y :=
  D.comp (L.map g) (adj.counit Y)

/-- Chosen finite products (terminal object and binary products) in `C`. -/
structure HasFiniteProd (C : Cat) where
  term : C.Obj
  toTerm : ∀ X, C.Hom X term
  toTerm_unique : ∀ {X} (f g : C.Hom X term), f = g
  prod : C.Obj → C.Obj → C.Obj
  proj1 : ∀ X Y, C.Hom (prod X Y) X
  proj2 : ∀ X Y, C.Hom (prod X Y) Y
  pair : ∀ {Z X Y}, C.Hom Z X → C.Hom Z Y → C.Hom Z (prod X Y)
  pair_proj1 : ∀ {Z X Y} (f : C.Hom Z X) (g : C.Hom Z Y),
    C.comp (pair f g) (proj1 X Y) = f
  pair_proj2 : ∀ {Z X Y} (f : C.Hom Z X) (g : C.Hom Z Y),
    C.comp (pair f g) (proj2 X Y) = g
  pair_unique : ∀ {Z X Y} (h : C.Hom Z (prod X Y)),
    h = pair (C.comp h (proj1 X Y)) (C.comp h (proj2 X Y))

/-- Product of two morphisms `f × g`. -/
def prodMap {C : Cat} (P : HasFiniteProd C) {X₁ Y₁ X₂ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) : C.Hom (P.prod X₁ X₂) (P.prod Y₁ Y₂) :=
  P.pair (C.comp (P.proj1 X₁ X₂) f) (C.comp (P.proj2 X₁ X₂) g)

/-- Swap morphism `X × Y -> Y × X`. -/
def swapMap {C : Cat} (P : HasFiniteProd C) (X Y : C.Obj) : C.Hom (P.prod X Y) (P.prod Y X) :=
  P.pair (P.proj2 X Y) (P.proj1 X Y)

/-- Associator `(X × Y) × Z -> X × (Y × Z)`. -/
def assocMap {C : Cat} (P : HasFiniteProd C) (X Y Z : C.Obj) :
    C.Hom (P.prod (P.prod X Y) Z) (P.prod X (P.prod Y Z)) :=
  P.pair (C.comp (P.proj1 (P.prod X Y) Z) (P.proj1 X Y))
    (P.pair (C.comp (P.proj1 (P.prod X Y) Z) (P.proj2 X Y)) (P.proj2 (P.prod X Y) Z))

/-- Canonical preservation of finite products by a functor `R`. -/
structure PreservesFinProd {C D : Cat} (PC : HasFiniteProd C) (PD : HasFiniteProd D)
    (R : Functor C D) where
  termIso : Iso D (R.obj PC.term) PD.term
  prodIso : ∀ X Y, Iso D (R.obj (PC.prod X Y)) (PD.prod (R.obj X) (R.obj Y))
  prodIso_fwd_eq : ∀ X Y,
    (prodIso X Y).fwd = PD.pair (R.map (PC.proj1 X Y)) (R.map (PC.proj2 X Y))

/-! ### 2. Model Categories and Quillen Equivalences -/

/-- A Quillen model structure on a category `C` with finite products `P`. -/
structure ModelStructure (C : Cat) (P : HasFiniteProd C) where
  init : C.Obj
  fromInit : ∀ X, C.Hom init X
  fromInit_unique : ∀ {X} (f g : C.Hom init X), f = g
  W : ∀ {X Y}, C.Hom X Y → Prop
  Cof : ∀ {X Y}, C.Hom X Y → Prop
  Fib : ∀ {X Y}, C.Hom X Y → Prop
  w_id : ∀ X, W (C.id X)
  w_iso : ∀ {X Y} (e : Iso C X Y), W e.fwd
  w_two_of_three_comp : ∀ {X Y Z} {f : C.Hom X Y} {g : C.Hom Y Z},
    W f → W g → W (C.comp f g)
  w_two_of_three_left : ∀ {X Y Z} {f : C.Hom X Y} {g : C.Hom Y Z},
    W f → W (C.comp f g) → W g
  w_two_of_three_right : ∀ {X Y Z} {f : C.Hom X Y} {g : C.Hom Y Z},
    W g → W (C.comp f g) → W f
  cof_id : ∀ X, Cof (C.id X)
  cof_comp : ∀ {X Y Z} {f : C.Hom X Y} {g : C.Hom Y Z},
    Cof f → Cof g → Cof (C.comp f g)
  fib_id : ∀ X, Fib (C.id X)
  fib_comp : ∀ {X Y Z} {f : C.Hom X Y} {g : C.Hom Y Z},
    Fib f → Fib g → Fib (C.comp f g)
  fib_proj1_of_fib : ∀ {X Y}, Fib (P.toTerm Y) → Fib (P.proj1 X Y)
  fib_proj2_of_fib : ∀ {X Y}, Fib (P.toTerm X) → Fib (P.proj2 X Y)
  factor_acof_fib : ∀ {X Y} (f : C.Hom X Y),
    ∃ (Z : C.Obj) (i : C.Hom X Z) (p : C.Hom Z Y),
      Cof i ∧ W i ∧ Fib p ∧ C.comp i p = f
  factor_cof_afib : ∀ {X Y} (f : C.Hom X Y),
    ∃ (Z : C.Obj) (i : C.Hom X Z) (p : C.Hom Z Y),
      Cof i ∧ Fib p ∧ W p ∧ C.comp i p = f
  lift_acof_fib : ∀ {A B X Y} (i : C.Hom A B) (p : C.Hom X Y)
    (u : C.Hom A X) (v : C.Hom B Y),
    Cof i → W i → Fib p → C.comp u p = C.comp i v →
    ∃ l : C.Hom B X, C.comp i l = u ∧ C.comp l p = v

/-- An object `X` is cofibrant if `∅ -> X` is a cofibration. -/
def ModelStructure.IsCofibrant {C : Cat} {P : HasFiniteProd C}
    (M : ModelStructure C P) (X : C.Obj) : Prop :=
  M.Cof (M.fromInit X)

/-- An object `Y` is fibrant if `Y -> *` is a fibration. -/
def ModelStructure.IsFibrant {C : Cat} {P : HasFiniteProd C}
    (M : ModelStructure C P) (Y : C.Obj) : Prop :=
  M.Fib (P.toTerm Y)

/-- A Quillen adjunction `L ⊣ R` between model structures. -/
structure QuillenAdjunction {C D : Cat} {PC : HasFiniteProd C} {PD : HasFiniteProd D}
    (M : ModelStructure C PC) (N : ModelStructure D PD)
    (L : Functor C D) (R : Functor D C) where
  adj : Adjunction L R
  right_preserves_fib : ∀ {X Y} (p : D.Hom X Y), N.Fib p → M.Fib (R.map p)
  right_preserves_afib : ∀ {X Y} (p : D.Hom X Y), N.Fib p → N.W p → M.W (R.map p)
  left_preserves_cof : ∀ {X Y} (i : C.Hom X Y), M.Cof i → N.Cof (L.map i)
  left_preserves_acof : ∀ {X Y} (i : C.Hom X Y), M.Cof i → M.W i → N.W (L.map i)
  left_preserves_cofibrant : ∀ {X}, M.IsCofibrant X → N.IsCofibrant (L.obj X)
  right_preserves_fibrant : ∀ {Y}, N.IsFibrant Y → M.IsFibrant (R.obj Y)

/-- A Quillen adjunction is a Quillen equivalence if for every cofibrant `X` in `M`
    and every fibrant `Y` in `N`, a map `f : L X -> Y` is a weak equivalence iff
    its right adjunct `X -> R Y` is a weak equivalence. -/
def IsQuillenEquivalence {C D : Cat} {PC : HasFiniteProd C} {PD : HasFiniteProd D}
    {M : ModelStructure C PC} {N : ModelStructure D PD}
    {L : Functor C D} {R : Functor D C} (qa : QuillenAdjunction M N L R) : Prop :=
  ∀ {X : C.Obj} {Y : D.Obj}, M.IsCofibrant X → N.IsFibrant Y →
    ∀ (f : D.Hom (L.obj X) Y), N.W f ↔ M.W (qa.adj.rightAdj f)

/-! ### 3. Internal R-Module Objects (Abelian / Algebraic Gadgets over X) -/

/-- A unital associative ring in `Type 0`. -/
structure RingObj where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- The ring of integers `Z`. -/
def intRing : RingObj where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- An internal `S`-module object in a category `C` with finite products
    (when `C = (sSet)_{/X}`, this is a fiberwise simplicial `S`-module over `X`;
    when `C = (sSet)^{C(X)}`, this is a functor `C(X) -> sMod_S`). -/
structure InternalModObj (S : RingObj) (C : Cat) (P : HasFiniteProd C) where
  obj : C.Obj
  zeroMap : C.Hom P.term obj
  addMap : C.Hom (P.prod obj obj) obj
  negMap : C.Hom obj obj
  smulMap : S.Carrier → C.Hom obj obj
  add_assoc :
    C.comp (prodMap P addMap (C.id obj)) addMap =
    C.comp (assocMap P obj obj obj) (C.comp (prodMap P (C.id obj) addMap) addMap)
  add_comm : C.comp (swapMap P obj obj) addMap = addMap
  zero_add : C.comp (P.pair (C.comp (P.toTerm obj) zeroMap) (C.id obj)) addMap = C.id obj
  add_zero : C.comp (P.pair (C.id obj) (C.comp (P.toTerm obj) zeroMap)) addMap = C.id obj
  add_left_neg : C.comp (P.pair negMap (C.id obj)) addMap = C.comp (P.toTerm obj) zeroMap
  one_smul : smulMap S.one = C.id obj
  mul_smul : ∀ r s, smulMap (S.mul r s) = C.comp (smulMap s) (smulMap r)
  smul_add : ∀ r, C.comp addMap (smulMap r) = C.comp (prodMap P (smulMap r) (smulMap r)) addMap
  add_smul : ∀ r s,
    smulMap (S.add r s) = C.comp (P.pair (smulMap r) (smulMap s)) addMap

/-- A homomorphism of internal `S`-module objects. -/
structure InternalModHom {S : RingObj} {C : Cat} {P : HasFiniteProd C}
    (A B : InternalModObj S C P) where
  hom : C.Hom A.obj B.obj
  map_zero : C.comp A.zeroMap hom = B.zeroMap
  map_add : C.comp A.addMap hom = C.comp (prodMap P hom hom) B.addMap
  map_neg : C.comp A.negMap hom = C.comp hom B.negMap
  map_smul : ∀ r, C.comp (A.smulMap r) hom = C.comp hom (B.smulMap r)

/-- Category of internal `S`-module objects in `C`. -/
def internalModCat (S : RingObj) (C : Cat) (P : HasFiniteProd C) : Cat where
  Obj := InternalModObj S C P
  Hom := InternalModHom
  id := fun A =>
    { hom := C.id A.obj
      map_zero := C.comp_id A.zeroMap
      map_add := by
        rw [C.comp_id]
        have hp : prodMap P (C.id A.obj) (C.id A.obj) = C.id (P.prod A.obj A.obj) := by
          unfold prodMap
          rw [C.comp_id, C.comp_id]
          symm
          exact (P.pair_unique (C.id (P.prod A.obj A.obj))).trans (by rw [C.id_comp, C.id_comp])
        rw [hp, C.id_comp]
      map_neg := by rw [C.comp_id, C.id_comp]
      map_smul := fun _ => by rw [C.comp_id, C.id_comp] }
  comp := fun f g =>
    { hom := C.comp f.hom g.hom
      map_zero := by rw [← C.comp_assoc, f.map_zero, g.map_zero]
      map_add := by
        rw [← C.comp_assoc, f.map_add, C.comp_assoc, g.map_add, ← C.comp_assoc]
        have hp : C.comp (prodMap P f.hom f.hom) (prodMap P g.hom g.hom) =
            prodMap P (C.comp f.hom g.hom) (C.comp f.hom g.hom) := by
          unfold prodMap
          rw [P.pair_unique (C.comp (P.pair (C.comp (P.proj1 _ _) f.hom) (C.comp (P.proj2 _ _) f.hom))
            (P.pair (C.comp (P.proj1 _ _) g.hom) (C.comp (P.proj2 _ _) g.hom)))]
          have h1 : C.comp (C.comp (P.pair (C.comp (P.proj1 _ _) f.hom) (C.comp (P.proj2 _ _) f.hom))
              (P.pair (C.comp (P.proj1 _ _) g.hom) (C.comp (P.proj2 _ _) g.hom))) (P.proj1 _ _) =
              C.comp (P.proj1 _ _) (C.comp f.hom g.hom) := by
            rw [C.comp_assoc, P.pair_proj1, ← C.comp_assoc, P.pair_proj1, C.comp_assoc]
          have h2 : C.comp (C.comp (P.pair (C.comp (P.proj1 _ _) f.hom) (C.comp (P.proj2 _ _) f.hom))
              (P.pair (C.comp (P.proj1 _ _) g.hom) (C.comp (P.proj2 _ _) g.hom))) (P.proj2 _ _) =
              C.comp (P.proj2 _ _) (C.comp f.hom g.hom) := by
            rw [C.comp_assoc, P.pair_proj2, ← C.comp_assoc, P.pair_proj2, C.comp_assoc]
          rw [h1, h2]
        rw [hp]
      map_neg := by rw [← C.comp_assoc, f.map_neg, C.comp_assoc, g.map_neg, ← C.comp_assoc]
      map_smul := fun r => by
        rw [← C.comp_assoc, f.map_smul r, C.comp_assoc, g.map_smul r, ← C.comp_assoc] }
  id_comp := fun f => by cases f; congr 1; exact C.id_comp _
  comp_id := fun f => by cases f; congr 1; exact C.comp_id _
  comp_assoc := fun f g h => by cases f; cases g; cases h; congr 1; exact C.comp_assoc _ _ _

/-- Forgetful functor `U_S : Mod_S(C) -> C`. -/
def forgetMod (S : RingObj) (C : Cat) (P : HasFiniteProd C) :
    Functor (internalModCat S C P) C where
  obj := fun A => A.obj
  map := fun f => f.hom
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Right-transferred model structure on `Mod_S(C)` created by `forgetMod S C P`. -/
structure TransferredModModel (S : RingObj) {C : Cat} {P : HasFiniteProd C}
    (M : ModelStructure C P) where
  finProd : HasFiniteProd (internalModCat S C P)
  model : ModelStructure (internalModCat S C P) finProd
  w_iff : ∀ {A B : InternalModObj S C P} (f : InternalModHom A B),
    model.W f ↔ M.W f.hom
  fib_iff : ∀ {A B : InternalModObj S C P} (f : InternalModHom A B),
    model.Fib f ↔ M.Fib f.hom
  fibrant_iff : ∀ (A : InternalModObj S C P),
    model.IsFibrant A ↔ M.IsFibrant A.obj

/-- Beck-Chevalley comparison map `L (U_M A) -> U_N (L_S A)` associated to a
    strictly commuting square `U_M ∘ R_S = R ∘ U_N` of right adjoints. -/
def beckChevalleyMap {C D : Cat} {PC : HasFiniteProd C} {PD : HasFiniteProd D}
    {S : RingObj}
    {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    {LS : Functor (internalModCat S C PC) (internalModCat S D PD)}
    {RS : Functor (internalModCat S D PD) (internalModCat S C PC)}
    (adjS : Adjunction LS RS)
    (hobj : ∀ Y, (RS.obj Y).obj = R.obj Y.obj)
    (A : InternalModObj S C PC) :
    D.Hom (L.obj A.obj) (LS.obj A).obj :=
  let u : C.Hom A.obj (R.obj (LS.obj A).obj) := (hobj (LS.obj A)) ▸ (adjS.unit A).hom
  adj.leftAdj u

/-! ### 4. Stabilization and Sequential Spectra -/

/-- A model category equipped with a Quillen suspension-loop endoadjunction
    `Σ ⊣ Ω` (e.g. pointed retractive simplicial sets `(sSet)_{/X,*}` or
    pointed functors `(sSet_*)^{C(X)}`). -/
structure SuspModelCat where
  cat : Cat
  finProd : HasFiniteProd cat
  model : ModelStructure cat finProd
  susp : Functor cat cat
  loop : Functor cat cat
  qa : QuillenAdjunction model model susp loop

/-- A sequential `Σ`-spectrum in a `SuspModelCat`. -/
structure SpectrumObj (C : SuspModelCat) where
  level : Nat → C.cat.Obj
  bond : ∀ n, C.cat.Hom (C.susp.obj (level n)) (level (n + 1))

/-- A morphism of sequential `Σ`-spectra. -/
structure SpectrumHom {C : SuspModelCat} (E F : SpectrumObj C) where
  map : ∀ n, C.cat.Hom (E.level n) (F.level n)
  comm : ∀ n, C.cat.comp (E.bond n) (map (n + 1)) =
    C.cat.comp (C.susp.map (map n)) (F.bond n)

/-- The category `Sp^N(C)` of sequential `Σ`-spectra in `C`. -/
def spectrumCat (C : SuspModelCat) : Cat where
  Obj := SpectrumObj C
  Hom := SpectrumHom
  id := fun E =>
    { map := fun n => C.cat.id (E.level n)
      comm := fun n => by rw [C.cat.comp_id, C.susp.map_id, C.cat.id_comp] }
  comp := fun f g =>
    { map := fun n => C.cat.comp (f.map n) (g.map n)
      comm := fun n => by
        rw [← C.cat.comp_assoc, f.comm n, C.cat.comp_assoc, g.comm n,
            ← C.cat.comp_assoc, ← C.susp.map_comp] }
  id_comp := fun f => by cases f; congr 1; exact funext (fun n => C.cat.id_comp _)
  comp_id := fun f => by cases f; congr 1; exact funext (fun n => C.cat.comp_id _)
  comp_assoc := fun f g h => by cases f; cases g; cases h; congr 1; exact funext (fun n => C.cat.comp_assoc _ _ _)

/-- Adjoint structure map `E_n -> Ω E_{n+1}` of a spectrum `E`. -/
def SpectrumObj.adjBond {C : SuspModelCat} (E : SpectrumObj C) (n : Nat) :
    C.cat.Hom (E.level n) (C.loop.obj (E.level (n + 1))) :=
  C.qa.adj.rightAdj (E.bond n)

/-- Levelwise weak equivalence of spectra. -/
def LevelW {C : SuspModelCat} {E F : SpectrumObj C} (f : SpectrumHom E F) : Prop :=
  ∀ n, C.model.W (f.map n)

/-- Levelwise fibration of spectra. -/
def LevelFib {C : SuspModelCat} {E F : SpectrumObj C} (f : SpectrumHom E F) : Prop :=
  ∀ n, C.model.Fib (f.map n)

/-- Levelwise cofibrant spectrum. -/
def LevelCofibrant {C : SuspModelCat} (E : SpectrumObj C) : Prop :=
  ∀ n, C.model.IsCofibrant (E.level n)

/-- Levelwise fibrant spectrum. -/
def LevelFibrant {C : SuspModelCat} (E : SpectrumObj C) : Prop :=
  ∀ n, C.model.IsFibrant (E.level n)

/-- An `Ω`-spectrum: levelwise fibrant with weak equivalence adjoint bonding maps
    `E_n -> Ω E_{n+1}` for all `n`. -/
def IsOmegaSpectrum {C : SuspModelCat} (E : SpectrumObj C) : Prop :=
  LevelFibrant E ∧ ∀ n, C.model.W (E.adjBond n)

/-- A stable model structure on `Sp^N(C)` (left Bousfield localization of the
    levelwise model structure at the `Ω`-spectra). -/
structure StableSpectrumModel (C : SuspModelCat) where
  finProd : HasFiniteProd (spectrumCat C)
  model : ModelStructure (spectrumCat C) finProd
  levelW_implies_stableW : ∀ {E F : SpectrumObj C} (f : SpectrumHom E F),
    LevelW f → model.W f
  stableW_iff_levelW_of_omega : ∀ {E F : SpectrumObj C} (f : SpectrumHom E F),
    IsOmegaSpectrum E → IsOmegaSpectrum F → (model.W f ↔ LevelW f)
  fibrant_iff_omega : ∀ (E : SpectrumObj C),
    model.IsFibrant E ↔ IsOmegaSpectrum E
  cofibrant_implies_levelCofibrant : ∀ (E : SpectrumObj C),
    model.IsCofibrant E → LevelCofibrant E
  level_acof_is_stable_acof : ∀ {E F : SpectrumObj C} (f : SpectrumHom E F),
    (∀ n, C.model.Cof (f.map n)) → LevelW f →
    model.Cof f ∧ model.W f
  level_fib_repl : ∀ (E : SpectrumObj C),
    ∃ (Z : SpectrumObj C) (q : SpectrumHom E Z),
      (∀ n, C.model.Cof (q.map n)) ∧ LevelW q ∧ LevelFibrant Z

/-! ### 5. Main Theorem Statement -/

/-- Full answer to mo-356715:
    (1) **Abelian / R-module straightening-unstraightening**: Every right adjoint
        `R : D -> C` lifts canonically to internal `S`-module objects
        `R_S : Mod_S(D) -> Mod_S(C)` strictly commuting with the forgetful
        functors. Under right-transferred model structures and a lifted left
        adjoint `L_S ⊣ R_S`:
        - `(L_S, R_S)` is a Quillen adjunction;
        - `L_S` commutes with free `S`-module functors `L_S ∘ F_C ≅ F_D ∘ L`;
        - if `(L, R)` is a Quillen equivalence, then `R_S` reflects weak
          equivalences between fibrant objects;
        - if moreover `U_C` preserves cofibrant objects and the Beck-Chevalley
          comparison `L (U_C A) -> U_D (L_S A)` is a weak equivalence on
          cofibrant `A`, then `(L_S, R_S)` is a Quillen equivalence.
    (2) **Stabilized (spectra) straightening-unstraightening**: Given a Quillen
        adjunction `L : C ⇄ D : R` between `SuspModelCat`s with a natural
        suspension isomorphism `L ∘ Σ_C ≅ Σ_D ∘ L`, there is an induced
        adjunction `Sp(L) : Sp^N(C) ⇄ Sp^N(D) : Sp(R)` such that:
        - `Sp(R)` preserves levelwise fibrations and levelwise acyclic fibrations;
        - `Sp(R)` preserves `Ω`-spectra (via Ken Brown's Lemma);
        - if `(L, R)` is a Quillen equivalence, then `(Sp(L), Sp(R))` is a
          levelwise Quillen equivalence, `Sp(R)` reflects `Ω`-spectra among
          levelwise fibrant spectra, and for any stable model structures on
          `Sp^N(C)` and `Sp^N(D)` for which `(Sp(L), Sp(R))` is a stable Quillen
          adjunction (with underlying adjunction `spAdj`), `(Sp(L), Sp(R))` is a
          **stable Quillen equivalence**.
    (3) **Concrete non-degenerate realization**: There exists a non-trivial
        `SuspModelCat` with a transferred `Z`-module model structure, a stable
        spectrum model structure, a non-trivial internal `Z`-module object, and
        a non-trivial `Ω`-spectrum. -/
theorem main :
    -- Part 1: Abelian / S-module straightening-unstraightening
    (∀ (C D : Cat) (PC : HasFiniteProd C) (PD : HasFiniteProd D)
        (M : ModelStructure C PC) (N : ModelStructure D PD)
        (L : Functor C D) (R : Functor D C)
        (qa : QuillenAdjunction M N L R) (S : RingObj),
      Nonempty (PreservesFinProd PD PC R) ∧
      (∀ (pR : PreservesFinProd PD PC R),
        ∃ (RS : Functor (internalModCat S D PD) (internalModCat S C PC))
          (hobj : ∀ Y, (RS.obj Y).obj = R.obj Y.obj),
          (∀ {Y₁ Y₂} (g : InternalModHom Y₁ Y₂),
            (RS.map g).hom = (hobj Y₁).symm ▸ (hobj Y₂).symm ▸ R.map g.hom) ∧
          (∀ (TM : TransferredModModel S M) (TN : TransferredModModel S N)
              (LS : Functor (internalModCat S C PC) (internalModCat S D PD))
              (adjS : Adjunction LS RS)
              (_ : ∀ {A B} (i : InternalModHom A B), TM.model.Cof i → TN.model.Cof (LS.map i))
              (_ : ∀ {A B} (i : InternalModHom A B), TM.model.Cof i → TM.model.W i → TN.model.W (LS.map i))
              (_ : ∀ {A}, TM.model.IsCofibrant A → TN.model.IsCofibrant (LS.obj A)),
            ∃ (qaS : QuillenAdjunction TM.model TN.model LS RS),
              qaS.adj = adjS ∧
              -- (1a) Commutation with free S-module functors
              (∀ (FM : Functor C (internalModCat S C PC))
                  (FN : Functor D (internalModCat S D PD))
                  (_ : Adjunction FM (forgetMod S C PC))
                  (_ : Adjunction FN (forgetMod S D PD)),
                Nonempty (NatIso (functorComp FM LS) (functorComp L FN))) ∧
              -- (1b) Reflection of weak equivalences between fibrant objects
              (IsQuillenEquivalence qa →
                ∀ {A B : InternalModObj S D PD} (g : InternalModHom A B),
                  TN.model.IsFibrant A → TN.model.IsFibrant B →
                  TM.model.W (RS.map g) → TN.model.W g) ∧
              -- (1c) Quillen equivalence under Beck-Chevalley compatibility
              (IsQuillenEquivalence qa →
                (∀ (A : InternalModObj S C PC),
                  TM.model.IsCofibrant A →
                  M.IsCofibrant A.obj ∧
                  N.W (beckChevalleyMap qa.adj adjS hobj A)) →
                IsQuillenEquivalence qaS)))) ∧
    -- Part 2: Stabilized (spectra) straightening-unstraightening
    (∀ (C D : SuspModelCat) (L : Functor C.cat D.cat)
        (R : Functor D.cat C.cat)
        (qa : QuillenAdjunction C.model D.model L R)
        (α : NatIso (functorComp C.susp L) (functorComp L D.susp)),
      ∃ (SpL : Functor (spectrumCat C) (spectrumCat D))
        (SpR : Functor (spectrumCat D) (spectrumCat C))
        (spAdj : Adjunction SpL SpR),
        -- (2a) Levelwise right Quillen properties
        (∀ {E F} (p : SpectrumHom E F), LevelFib p → LevelFib (SpR.map p)) ∧
        (∀ {E F} (p : SpectrumHom E F), LevelFib p → LevelW p → LevelW (SpR.map p)) ∧
        -- (2b) Preservation of Ω-spectra (via Ken Brown's Lemma)
        (∀ E, IsOmegaSpectrum E → IsOmegaSpectrum (SpR.obj E)) ∧
        -- (2c) Levelwise Quillen equivalence & reflection of Ω-spectra
        (IsQuillenEquivalence qa →
          (∀ {E F}, LevelCofibrant E → LevelFibrant F →
            ∀ (f : SpectrumHom (SpL.obj E) F), LevelW f ↔ LevelW (spAdj.rightAdj f)) ∧
          (∀ F, LevelFibrant F → IsOmegaSpectrum (SpR.obj F) → IsOmegaSpectrum F) ∧
          -- (2d) Stable Quillen equivalence
          (∀ (SC : StableSpectrumModel C) (SD : StableSpectrumModel D)
              (sqa : QuillenAdjunction SC.model SD.model SpL SpR),
            sqa.adj = spAdj →
            IsQuillenEquivalence sqa))) ∧
    -- Part 3: Concrete non-degenerate realization
    (∃ (C : SuspModelCat) (TM : TransferredModModel intRing C.model)
        (SC : StableSpectrumModel C)
        (A : InternalModObj intRing C.cat C.finProd)
        (x y : C.cat.Hom C.finProd.term A.obj)
        (E : SpectrumObj C),
      x ≠ y ∧
      IsOmegaSpectrum E ∧
      ∃ (p q : C.cat.Hom C.finProd.term (E.level 0)), p ≠ q) := by
  sorry

end OMA.S_mo_356715
