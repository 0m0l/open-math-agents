import Mathlib.Logic.Basic

namespace OMA.S_mo_186978

/-!
# Problem mo-186978: Relationship Between Tangent Spaces and Tangent Categories for Smooth Topoi

This statement formalizes MathOverflow 186978 completely from first principles, answering the
relationship between the synthetic tangent space `TX = X^D` (for a line object `R` and
infinitesimally thickened point `D = {x ∈ R | x^2 = 0}`) and the Beck tangent category
`T(E / X)` (whose objects are pairs `(Y → X, A)` with `A` an abelian group object in `(E / X) / Y`),
both in an arbitrary smooth topos / synthetic differential geometry category and in the concrete
standard algebraic model `AlgTopos = Fun(CRing, Set)`:

1. **Slice–Tangent Equivalence**: For any category `C` with finite limits and any object `X`,
   the double slice `(C / X) / u` is strictly isomorphic to `C / u.dom`; consequently the fiber
   of the Beck tangent category `T(C / X)` over the terminal object `id_X` is strictly isomorphic
   to `Ab(C / X)`, and `T(C / X)` is strictly isomorphic to the category of triples
   `(Y, u : Y → X, A ∈ Ab(C / Y))`.
2. **Infinitesimal Linearity & Canonical Lift of `TX`**: In any category `C` with finite limits
   and an infinitesimal site `(D, D(2), D(3))`, for every infinitesimally linear object `X`,
   the exponential tangent bundle `TX = X^D → X` carries a canonical abelian group object structure
   in `C / X` (hence a canonical object `(id_X, TX)` in the fiber of `T(C / X)` over `id_X`),
   and every morphism `f : Y → X` between infinitesimally linear objects induces a morphism
   `Tf : TY → TX` in `T(C)` covering `f`.
3. **Standard SDG Model `AlgTopos`**: In `AlgTopos = Fun(CRing, Set)` with line object `R(A) = A`
   and `D(A) = {d ∈ A | d^2 = 0}`, the dual-numbers presheaf `TX(A) = X(A[ε]/(ε^2))` satisfies the
   exact universal property of the exponential `X^D` for every presheaf `X`, and the Kock–Lawvere
   axiom `R × R ≅ R^D` holds.
4. **Affine Schemes & Derivations**: Every affine object `X = Spec(B)` in `AlgTopos` is
   infinitesimally linear, and its canonical tangent abelian group object `T(Spec(B))` in
   `Ab(AlgTopos / Spec(B))` is canonically isomorphic to the derivation bundle `Der(B, -)`.
5. **Strict Non-Equivalence I (Object vs. Category)**: Even for smooth representable objects,
   `TX` is only a single distinguished object of `Ab(AlgTopos / X) ≅ T(AlgTopos / X)_{id_X}`:
   over `1`, `T(1) ≅ 1` while `R ∈ Ab(AlgTopos / 1)` is non-isomorphic to `T(1)`; over `R`,
   `TR` is non-isomorphic in `Ab(AlgTopos / R)` to both the zero bundle `R → R` and the rank-2
   bundle `R × (R × R) → R`.
6. **Strict Non-Equivalence II (Non-Infinitesimally-Linear Obstruction)**: The amalgamated union
   of two lines `twoLines = R ⨿_1 R` in `AlgTopos` fails infinitesimal linearity, and its tangent
   bundle `T(twoLines) → twoLines` admits no abelian group object structure in `AlgTopos / twoLines`
   whose zero section is the canonical zero section `0_{twoLines}`.
-/

/-! ### Part 1: Categories, Finite Limits, Slices, Abelian Group Objects, and Tangent Categories -/

/-- A category (objects and morphisms in `Type 1`, encompassing presheaf topoi such as `AlgTopos`). -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type 1
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An isomorphism between two objects in a category `C`. -/
structure Iso (C : Cat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id X
  inv_hom : C.comp inv hom = C.id Y

/-- Predicate stating that a morphism `f : X → Y` is an isomorphism. -/
def IsIso {C : Cat} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y

/-- A functor between two categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Strict isomorphism of categories (mutually inverse functors on objects and morphisms). -/
structure CatIso (C D : Cat) where
  toFun : Functor C D
  invFun : Functor D C
  left_inv_obj : ∀ X : C.Obj, invFun.obj (toFun.obj X) = X
  right_inv_obj : ∀ Y : D.Obj, toFun.obj (invFun.obj Y) = Y
  left_inv_map : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    invFun.map (toFun.map f) =
      (left_inv_obj X).symm ▸ (left_inv_obj Y).symm ▸ f
  right_inv_map : ∀ {X Y : D.Obj} (g : D.Hom X Y),
    toFun.map (invFun.map g) =
      (right_inv_obj X).symm ▸ (right_inv_obj Y).symm ▸ g

/-- Chosen finite limits (terminal object, binary products, pullbacks) in a category `C`. -/
structure HasFinLim (C : Cat) where
  term : C.Obj
  toTerm : ∀ X : C.Obj, C.Hom X term
  toTerm_unique : ∀ {X : C.Obj} (f : C.Hom X term), f = toTerm X
  prod : C.Obj → C.Obj → C.Obj
  fst : ∀ {X Y : C.Obj}, C.Hom (prod X Y) X
  snd : ∀ {X Y : C.Obj}, C.Hom (prod X Y) Y
  pair : ∀ {W X Y : C.Obj}, C.Hom W X → C.Hom W Y → C.Hom W (prod X Y)
  pair_fst : ∀ {W X Y : C.Obj} (f : C.Hom W X) (g : C.Hom W Y),
    C.comp (pair f g) fst = f
  pair_snd : ∀ {W X Y : C.Obj} (f : C.Hom W X) (g : C.Hom W Y),
    C.comp (pair f g) snd = g
  pair_unique : ∀ {W X Y : C.Obj} {h : C.Hom W (prod X Y)} {f : C.Hom W X} {g : C.Hom W Y},
    C.comp h fst = f → C.comp h snd = g → h = pair f g
  pb : ∀ {X Y Z : C.Obj}, C.Hom X Z → C.Hom Y Z → C.Obj
  pbFst : ∀ {X Y Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z), C.Hom (pb f g) X
  pbSnd : ∀ {X Y Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z), C.Hom (pb f g) Y
  pbComm : ∀ {X Y Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z),
    C.comp (pbFst f g) f = C.comp (pbSnd f g) g
  pbLift : ∀ {W X Y Z : C.Obj} {f : C.Hom X Z} {g : C.Hom Y Z}
    (u : C.Hom W X) (v : C.Hom W Y),
    C.comp u f = C.comp v g → C.Hom W (pb f g)
  pbLift_fst : ∀ {W X Y Z : C.Obj} {f : C.Hom X Z} {g : C.Hom Y Z}
    (u : C.Hom W X) (v : C.Hom W Y) (h : C.comp u f = C.comp v g),
    C.comp (pbLift u v h) (pbFst f g) = u
  pbLift_snd : ∀ {W X Y Z : C.Obj} {f : C.Hom X Z} {g : C.Hom Y Z}
    (u : C.Hom W X) (v : C.Hom W Y) (h : C.comp u f = C.comp v g),
    C.comp (pbLift u v h) (pbSnd f g) = v
  pbLift_unique : ∀ {W X Y Z : C.Obj} {f : C.Hom X Z} {g : C.Hom Y Z}
    {k : C.Hom W (pb f g)} {u : C.Hom W X} {v : C.Hom W Y} (h : C.comp u f = C.comp v g),
    C.comp k (pbFst f g) = u → C.comp k (pbSnd f g) = v → k = pbLift u v h

/-- Product morphism `f × g : W₁ × W₂ → X × Y`. -/
def prodMap {C : Cat} (L : HasFinLim C) {W₁ W₂ X Y : C.Obj}
    (f : C.Hom W₁ X) (g : C.Hom W₂ Y) : C.Hom (L.prod W₁ W₂) (L.prod X Y) :=
  L.pair (C.comp L.fst f) (C.comp L.snd g)

/-- Twist morphism `X × Y → Y × X`. -/
def prodSwap {C : Cat} (L : HasFinLim C) (X Y : C.Obj) :
    C.Hom (L.prod X Y) (L.prod Y X) :=
  L.pair L.snd L.fst

/-- Associator `(X × Y) × Z → X × (Y × Z)`. -/
def prodAssoc {C : Cat} (L : HasFinLim C) (X Y Z : C.Obj) :
    C.Hom (L.prod (L.prod X Y) Z) (L.prod X (L.prod Y Z)) :=
  L.pair (C.comp L.fst L.fst) (L.pair (C.comp L.fst L.snd) L.snd)

/-- An abelian group object structure on a specified carrier `X` in `C`. -/
structure AbStruct (C : Cat) (L : HasFinLim C) (X : C.Obj) where
  zero : C.Hom L.term X
  add : C.Hom (L.prod X X) X
  neg : C.Hom X X
  add_assoc :
    C.comp (prodMap L add (C.id X)) add =
      C.comp (prodAssoc L X X X) (C.comp (prodMap L (C.id X) add) add)
  zero_add :
    C.comp (L.pair (C.comp (L.toTerm X) zero) (C.id X)) add = C.id X
  add_zero :
    C.comp (L.pair (C.id X) (C.comp (L.toTerm X) zero)) add = C.id X
  add_comm :
    C.comp (prodSwap L X X) add = add
  add_neg :
    C.comp (L.pair (C.id X) neg) add = C.comp (L.toTerm X) zero

/-- An abelian group object in a category `C` with finite limits `L`. -/
structure AbObj (C : Cat) (L : HasFinLim C) where
  carrier : C.Obj
  struct : AbStruct C L carrier

/-- A homomorphism of abelian group objects in `C`. -/
structure AbHom (C : Cat) (L : HasFinLim C) (A B : AbObj C L) where
  hom : C.Hom A.carrier B.carrier
  hom_zero : C.comp A.struct.zero hom = B.struct.zero
  hom_add : C.comp A.struct.add hom = C.comp (prodMap L hom hom) B.struct.add

/-- The category `Ab(C)` of abelian group objects in `C`. -/
def AbCat (C : Cat) (L : HasFinLim C) : Cat where
  Obj := AbObj C L
  Hom := AbHom C L
  id A :=
    { hom := C.id A.carrier
      hom_zero := C.comp_id A.struct.zero
      hom_add := by
        rw [C.comp_id]
        have h : C.id (L.prod A.carrier A.carrier) =
            prodMap L (C.id A.carrier) (C.id A.carrier) := by
          apply L.pair_unique
          · rw [C.id_comp, C.comp_id]
          · rw [C.id_comp, C.comp_id]
        rw [← h, C.id_comp] }
  comp f g :=
    { hom := C.comp f.hom g.hom
      hom_zero := by rw [← C.comp_assoc, f.hom_zero, g.hom_zero]
      hom_add := by
        rw [← C.comp_assoc, f.hom_add, C.comp_assoc, g.hom_add, ← C.comp_assoc]
        have h : C.comp (prodMap L f.hom f.hom) (prodMap L g.hom g.hom) =
            prodMap L (C.comp f.hom g.hom) (C.comp f.hom g.hom) := by
          apply L.pair_unique
          · dsimp only [prodMap]
            rw [C.comp_assoc, L.pair_fst, ← C.comp_assoc, L.pair_fst, C.comp_assoc]
          · dsimp only [prodMap]
            rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc, L.pair_snd, C.comp_assoc]
        rw [h] }
  id_comp f := by cases f; simp only [C.id_comp]
  comp_id f := by cases f; simp only [C.comp_id]
  comp_assoc f g h := by cases f; cases g; cases h; simp only [C.comp_assoc]

/-- Objects of the slice category `C / X`. -/
structure SliceObj (C : Cat) (X : C.Obj) where
  dom : C.Obj
  proj : C.Hom dom X

/-- Morphisms in the slice category `C / X`. -/
structure SliceHom (C : Cat) (X : C.Obj) (u v : SliceObj C X) where
  hom : C.Hom u.dom v.dom
  comm : C.comp hom v.proj = u.proj

/-- The slice category `C / X`. -/
def SliceCat (C : Cat) (X : C.Obj) : Cat where
  Obj := SliceObj C X
  Hom := SliceHom C X
  id u := { hom := C.id u.dom, comm := C.id_comp u.proj }
  comp f g :=
    { hom := C.comp f.hom g.hom
      comm := by rw [C.comp_assoc, g.comm, f.comm] }
  id_comp f := by cases f; simp only [C.id_comp]
  comp_id f := by cases f; simp only [C.comp_id]
  comp_assoc f g h := by cases f; cases g; cases h; simp only [C.comp_assoc]

/-- The terminal object `id_X : X → X` in `C / X`. -/
def idSliceObj (C : Cat) (X : C.Obj) : SliceObj C X :=
  { dom := X, proj := C.id X }

/-- Canonical finite limits in the slice category `C / X` induced by `L : HasFinLim C`. -/
def sliceFinLim (C : Cat) (L : HasFinLim C) (X : C.Obj) : HasFinLim (SliceCat C X) where
  term := idSliceObj C X
  toTerm u := { hom := u.proj, comm := C.comp_id u.proj }
  toTerm_unique {u} f := by
    cases f with
    | mk h hc =>
      have : h = u.proj := by rw [← C.comp_id h]; exact hc
      subst this; rfl
  prod u v :=
    { dom := L.pb u.proj v.proj
      proj := C.comp (L.pbFst u.proj v.proj) u.proj }
  fst {u v} := { hom := L.pbFst u.proj v.proj, comm := rfl }
  snd {u v} := { hom := L.pbSnd u.proj v.proj, comm := (L.pbComm u.proj v.proj).symm }
  pair {w u v} f g :=
    { hom := L.pbLift f.hom g.hom (by rw [f.comm, g.comm])
      comm := by rw [← C.comp_assoc, L.pbLift_fst, f.comm] }
  pair_fst {w u v} f g := by
    show SliceHom.mk _ _ = f
    cases f; simp only [L.pbLift_fst]
  pair_snd {w u v} f g := by
    show SliceHom.mk _ _ = g
    cases g; simp only [L.pbLift_snd]
  pair_unique {w u v} {h} {f} {g} hf hg := by
    cases h with
    | mk hh hhc =>
      have h1 : C.comp hh (L.pbFst u.proj v.proj) = f.hom := congrArg SliceHom.hom hf
      have h2 : C.comp hh (L.pbSnd u.proj v.proj) = g.hom := congrArg SliceHom.hom hg
      have heq := L.pbLift_unique (by rw [f.comm, g.comm]) h1 h2
      subst heq; rfl
  pb {u v z} f g :=
    { dom := L.pb f.hom g.hom
      proj := C.comp (L.pbFst f.hom g.hom) u.proj }
  pbFst {u v z} f g := { hom := L.pbFst f.hom g.hom, comm := rfl }
  pbSnd {u v z} f g :=
    { hom := L.pbSnd f.hom g.hom
      comm := by
        rw [← f.comm, ← g.comm, ← C.comp_assoc, ← C.comp_assoc, L.pbComm f.hom g.hom] }
  pbComm {u v z} f g := by
    show SliceHom.mk _ _ = SliceHom.mk _ _
    simp only [L.pbComm]
  pbLift {w u v z} {f} {g} a b hab :=
    { hom := L.pbLift a.hom b.hom (congrArg SliceHom.hom hab)
      comm := by
        let k := L.pbLift a.hom b.hom (congrArg SliceHom.hom hab)
        have h1 : C.comp k (L.pbFst f.hom g.hom) = a.hom :=
          L.pbLift_fst a.hom b.hom (congrArg SliceHom.hom hab)
        calc
          C.comp k (C.comp (L.pbFst f.hom g.hom) u.proj)
            = C.comp (C.comp k (L.pbFst f.hom g.hom)) u.proj := (C.comp_assoc _ _ _).symm
          _ = C.comp a.hom u.proj := by rw [h1]
          _ = w.proj := a.comm }
  pbLift_fst {w u v z} {f} {g} a b hab := by
    cases a with
    | mk ah ac =>
      have h1 : C.comp (L.pbLift ah b.hom (congrArg SliceHom.hom hab)) (L.pbFst f.hom g.hom) = ah :=
        L.pbLift_fst ah b.hom (congrArg SliceHom.hom hab)
      change SliceHom.mk (C := C) (X := X) (u := w) (v := u)
        (C.comp (L.pbLift ah b.hom (congrArg SliceHom.hom hab)) (L.pbFst f.hom g.hom)) _ =
        SliceHom.mk ah ac
      congr 1
  pbLift_snd {w u v z} {f} {g} a b hab := by
    cases b with
    | mk bh bc =>
      have h2 : C.comp (L.pbLift a.hom bh (congrArg SliceHom.hom hab)) (L.pbSnd f.hom g.hom) = bh :=
        L.pbLift_snd a.hom bh (congrArg SliceHom.hom hab)
      change SliceHom.mk (C := C) (X := X) (u := w) (v := v)
        (C.comp (L.pbLift a.hom bh (congrArg SliceHom.hom hab)) (L.pbSnd f.hom g.hom)) _ =
        SliceHom.mk bh bc
      congr 1
  pbLift_unique {w u v z} {f} {g} {k} {a} {b} hab h1 h2 := by
    cases k with
    | mk kh khc =>
      have hk := L.pbLift_unique (congrArg SliceHom.hom hab)
        (congrArg SliceHom.hom h1) (congrArg SliceHom.hom h2)
      subst hk; rfl

/-- Objects of the Beck tangent category `T(C)`: pairs `(Y, A)` with `A ∈ Ab(C / Y)`. -/
structure TangentObj (C : Cat) (L : HasFinLim C) where
  base : C.Obj
  fiber : AbObj (SliceCat C base) (sliceFinLim C L base)

/-- Morphisms in the Beck tangent category `T(C)`: fiberwise abelian group homomorphisms
covering a base morphism `baseMap : P.base → Q.base`. -/
structure TangentHom (C : Cat) (L : HasFinLim C)
    (P Q : TangentObj C L) where
  baseMap : C.Hom P.base Q.base
  totalMap : C.Hom P.fiber.carrier.dom Q.fiber.carrier.dom
  proj_comm : C.comp totalMap Q.fiber.carrier.proj = C.comp P.fiber.carrier.proj baseMap
  zero_comm : C.comp P.fiber.struct.zero.hom totalMap = C.comp baseMap Q.fiber.struct.zero.hom
  add_comm :
    C.comp P.fiber.struct.add.hom totalMap =
      C.comp
        (L.pbLift
          (C.comp (L.pbFst P.fiber.carrier.proj P.fiber.carrier.proj) totalMap)
          (C.comp (L.pbSnd P.fiber.carrier.proj P.fiber.carrier.proj) totalMap)
          (by
            rw [C.comp_assoc, proj_comm, C.comp_assoc, proj_comm,
              ← C.comp_assoc, ← C.comp_assoc, L.pbComm]))
        Q.fiber.struct.add.hom

/-- The Beck tangent category `T(C)`. -/
def TangentCat (C : Cat) (L : HasFinLim C) : Cat where
  Obj := TangentObj C L
  Hom := TangentHom C L
  id P :=
    { baseMap := C.id P.base
      totalMap := C.id P.fiber.carrier.dom
      proj_comm := by rw [C.id_comp, C.comp_id]
      zero_comm := by
        let zP : C.Hom P.base P.fiber.carrier.dom := P.fiber.struct.zero.hom
        exact (C.comp_id zP).trans (C.id_comp zP).symm
      add_comm := by
        rw [C.comp_id]
        have h : L.pbLift
            (C.comp (L.pbFst P.fiber.carrier.proj P.fiber.carrier.proj) (C.id P.fiber.carrier.dom))
            (C.comp (L.pbSnd P.fiber.carrier.proj P.fiber.carrier.proj) (C.id P.fiber.carrier.dom))
            (by rw [C.comp_id, C.comp_id, L.pbComm]) =
            C.id (L.pb P.fiber.carrier.proj P.fiber.carrier.proj) := by
          symm
          apply L.pbLift_unique
          · rw [C.id_comp, C.comp_id]
          · rw [C.id_comp, C.comp_id]
        rw [h]
        exact (C.id_comp (P.fiber.struct.add.hom : C.Hom (L.pb _ _) _)).symm }
  comp {P Q R} f g :=
    { baseMap := C.comp f.baseMap g.baseMap
      totalMap := C.comp f.totalMap g.totalMap
      proj_comm := by
        rw [C.comp_assoc, g.proj_comm, ← C.comp_assoc, f.proj_comm, C.comp_assoc]
      zero_comm := by
        let zP : C.Hom P.base P.fiber.carrier.dom := P.fiber.struct.zero.hom
        let zQ : C.Hom Q.base Q.fiber.carrier.dom := Q.fiber.struct.zero.hom
        let zR : C.Hom R.base R.fiber.carrier.dom := R.fiber.struct.zero.hom
        have hf : C.comp zP f.totalMap = C.comp f.baseMap zQ := f.zero_comm
        have hg : C.comp zQ g.totalMap = C.comp g.baseMap zR := g.zero_comm
        calc
          C.comp zP (C.comp f.totalMap g.totalMap)
            = C.comp (C.comp zP f.totalMap) g.totalMap := (C.comp_assoc _ _ _).symm
          _ = C.comp (C.comp f.baseMap zQ) g.totalMap := by rw [hf]
          _ = C.comp f.baseMap (C.comp zQ g.totalMap) := C.comp_assoc _ _ _
          _ = C.comp f.baseMap (C.comp g.baseMap zR) := by rw [hg]
          _ = C.comp (C.comp f.baseMap g.baseMap) zR := (C.comp_assoc _ _ _).symm
      add_comm := by
        let aP : C.Hom (L.pb P.fiber.carrier.proj P.fiber.carrier.proj) P.fiber.carrier.dom :=
          P.fiber.struct.add.hom
        let aQ : C.Hom (L.pb Q.fiber.carrier.proj Q.fiber.carrier.proj) Q.fiber.carrier.dom :=
          Q.fiber.struct.add.hom
        let aR : C.Hom (L.pb R.fiber.carrier.proj R.fiber.carrier.proj) R.fiber.carrier.dom :=
          R.fiber.struct.add.hom
        let lf := L.pbLift
          (C.comp (L.pbFst P.fiber.carrier.proj P.fiber.carrier.proj) f.totalMap)
          (C.comp (L.pbSnd P.fiber.carrier.proj P.fiber.carrier.proj) f.totalMap)
          (by
            rw [C.comp_assoc, f.proj_comm, C.comp_assoc, f.proj_comm,
              ← C.comp_assoc, ← C.comp_assoc, L.pbComm])
        let lg := L.pbLift
          (C.comp (L.pbFst Q.fiber.carrier.proj Q.fiber.carrier.proj) g.totalMap)
          (C.comp (L.pbSnd Q.fiber.carrier.proj Q.fiber.carrier.proj) g.totalMap)
          (by
            rw [C.comp_assoc, g.proj_comm, C.comp_assoc, g.proj_comm,
              ← C.comp_assoc, ← C.comp_assoc, L.pbComm])
        have hfa : C.comp aP f.totalMap = C.comp lf aQ := f.add_comm
        have hga : C.comp aQ g.totalMap = C.comp lg aR := g.add_comm
        have hfp : C.comp f.totalMap Q.fiber.carrier.proj = C.comp P.fiber.carrier.proj f.baseMap := f.proj_comm
        have hgp : C.comp g.totalMap R.fiber.carrier.proj = C.comp Q.fiber.carrier.proj g.baseMap := g.proj_comm
        have hfg_comm : C.comp (C.comp f.totalMap g.totalMap) R.fiber.carrier.proj =
            C.comp P.fiber.carrier.proj (C.comp f.baseMap g.baseMap) := by
          rw [C.comp_assoc, hgp, ← C.comp_assoc, hfp, C.comp_assoc]
        have hfg : C.comp lf lg =
            L.pbLift
              (C.comp (L.pbFst P.fiber.carrier.proj P.fiber.carrier.proj)
                (C.comp f.totalMap g.totalMap))
              (C.comp (L.pbSnd P.fiber.carrier.proj P.fiber.carrier.proj)
                (C.comp f.totalMap g.totalMap))
              (by
                rw [C.comp_assoc, hfg_comm, C.comp_assoc, hfg_comm,
                  ← C.comp_assoc, ← C.comp_assoc, L.pbComm, C.comp_assoc, C.comp_assoc]) := by
          apply L.pbLift_unique
          · rw [C.comp_assoc, L.pbLift_fst, ← C.comp_assoc, L.pbLift_fst, C.comp_assoc]
          · rw [C.comp_assoc, L.pbLift_snd, ← C.comp_assoc, L.pbLift_snd, C.comp_assoc]
        calc
          C.comp aP (C.comp f.totalMap g.totalMap)
            = C.comp (C.comp aP f.totalMap) g.totalMap := (C.comp_assoc _ _ _).symm
          _ = C.comp (C.comp lf aQ) g.totalMap := by rw [hfa]
          _ = C.comp lf (C.comp aQ g.totalMap) := C.comp_assoc _ _ _
          _ = C.comp lf (C.comp lg aR) := by rw [hga]
          _ = C.comp (C.comp lf lg) aR := (C.comp_assoc _ _ _).symm
          _ = _ := by rw [hfg] }
  id_comp f := by cases f; simp only [C.id_comp]
  comp_id f := by cases f; simp only [C.comp_id]
  comp_assoc f g h := by cases f; cases g; cases h; simp only [C.comp_assoc]

/-- The tangent category `T(C / X)` of the slice category `C / X`. -/
def TangentSliceCat (C : Cat) (L : HasFinLim C) (X : C.Obj) : Cat :=
  TangentCat (SliceCat C X) (sliceFinLim C L X)

/-- Objects of the slice of `T(C)` over `X`: triples `(Y, u : Y → X, A ∈ Ab(C / Y))`. -/
structure TangentOverObj (C : Cat) (L : HasFinLim C) (X : C.Obj) where
  base : C.Obj
  overX : C.Hom base X
  fiber : AbObj (SliceCat C base) (sliceFinLim C L base)

/-- Morphisms of `TangentOverCat C L X`: tangent morphisms whose base map commutes over `X`. -/
structure TangentOverHom (C : Cat) (L : HasFinLim C) (X : C.Obj)
    (P Q : TangentOverObj C L X) where
  tanHom : TangentHom C L ⟨P.base, P.fiber⟩ ⟨Q.base, Q.fiber⟩
  over_comm : C.comp tanHom.baseMap Q.overX = P.overX

/-- Category of tangent objects of `C` equipped with a base morphism to `X`. -/
def TangentOverCat (C : Cat) (L : HasFinLim C) (X : C.Obj) : Cat where
  Obj := TangentOverObj C L X
  Hom := TangentOverHom C L X
  id P :=
    { tanHom := (TangentCat C L).id ⟨P.base, P.fiber⟩
      over_comm := C.id_comp P.overX }
  comp f g :=
    { tanHom := (TangentCat C L).comp f.tanHom g.tanHom
      over_comm := by
        show C.comp (C.comp f.tanHom.baseMap g.tanHom.baseMap) _ = _
        rw [C.comp_assoc, g.over_comm, f.over_comm] }
  id_comp f := by
    cases f with
    | mk tf oc =>
      have h := (TangentCat C L).id_comp tf
      simp only [h]
  comp_id f := by
    cases f with
    | mk tf oc =>
      have h := (TangentCat C L).comp_id tf
      simp only [h]
  comp_assoc f g h := by
    cases f with
    | mk tf _ =>
      cases g with
      | mk tg _ =>
        cases h with
        | mk th _ =>
          have ha := (TangentCat C L).comp_assoc tf tg th
          simp only [ha]

/-! ### Part 2: Exponentials, Infinitesimal Site `(D, D(2), D(3))`, and Infinitesimal Linearity -/

/-- An exponential object `X^A` in a category `C` with finite limits `L`. -/
structure ExpObj (C : Cat) (L : HasFinLim C) (A X : C.Obj) where
  obj : C.Obj
  ev : C.Hom (L.prod obj A) X
  curry : ∀ {Y : C.Obj}, C.Hom (L.prod Y A) X → C.Hom Y obj
  ev_curry : ∀ {Y : C.Obj} (f : C.Hom (L.prod Y A) X),
    C.comp (prodMap L (curry f) (C.id A)) ev = f
  curry_unique : ∀ {Y : C.Obj} {f : C.Hom (L.prod Y A) X} {g : C.Hom Y obj},
    C.comp (prodMap L g (C.id A)) ev = f → g = curry f

/-- Action of a morphism `α : A → B` on exponentials `X^B → X^A` by precomposition. -/
def expPrecomp {C : Cat} (L : HasFinLim C) {A B X : C.Obj}
    (eA : ExpObj C L A X) (eB : ExpObj C L B X) (α : C.Hom A B) :
    C.Hom eB.obj eA.obj :=
  eA.curry (C.comp (prodMap L (C.id eB.obj) α) eB.ev)

/-- Action of a morphism `f : X → Y` on exponentials `X^A → Y^A` by postcomposition. -/
def expPostcomp {C : Cat} (L : HasFinLim C) {A X Y : C.Obj}
    (eX : ExpObj C L A X) (eY : ExpObj C L A Y) (f : C.Hom X Y) :
    C.Hom eX.obj eY.obj :=
  eY.curry (C.comp eX.ev f)

/-- An infinitesimal site `(D, D(2), D(3))` in a category `C` with finite limits `L`,
encoding the ring-induced coordinate maps among the first-order infinitesimal objects
`D = {d ∈ R | d^2 = 0}`, `D(2) = {(d_1, d_2) | d_i d_j = 0}`, and
`D(3) = {(d_1, d_2, d_3) | d_i d_j = 0}`. -/
structure InfinitesimalSite (C : Cat) (L : HasFinLim C) where
  D : C.Obj
  D2 : C.Obj
  D3 : C.Obj
  pt : C.Hom L.term D
  pt2 : C.Hom L.term D2
  pt3 : C.Hom L.term D3
  i1 : C.Hom D D2
  i2 : C.Hom D D2
  diag : C.Hom D D2
  p1 : C.Hom D2 D
  p2 : C.Hom D2 D
  swap : C.Hom D2 D2
  neg : C.Hom D D
  sub : C.Hom D2 D
  j1 : C.Hom D D3
  j2 : C.Hom D D3
  j3 : C.Hom D D3
  diag3 : C.Hom D D3
  s12 : C.Hom D2 D3
  k12 : C.Hom D2 D3
  s23 : C.Hom D2 D3
  k23 : C.Hom D2 D3
  pt_i1 : C.comp pt i1 = pt2
  pt_i2 : C.comp pt i2 = pt2
  pt_diag : C.comp pt diag = pt2
  pt_neg : C.comp pt neg = pt
  pt_j1 : C.comp pt j1 = pt3
  pt_j2 : C.comp pt j2 = pt3
  pt_j3 : C.comp pt j3 = pt3
  i1_p1 : C.comp i1 p1 = C.id D
  i2_p1 : C.comp i2 p1 = C.comp (L.toTerm D) pt
  diag_p1 : C.comp diag p1 = C.id D
  i1_p2 : C.comp i1 p2 = C.comp (L.toTerm D) pt
  i2_p2 : C.comp i2 p2 = C.id D
  diag_p2 : C.comp diag p2 = C.id D
  i1_swap : C.comp i1 swap = i2
  i2_swap : C.comp i2 swap = i1
  diag_swap : C.comp diag swap = diag
  i1_sub : C.comp i1 sub = C.id D
  i2_sub : C.comp i2 sub = neg
  diag_sub : C.comp diag sub = C.comp (L.toTerm D) pt
  i1_k12 : C.comp i1 k12 = j1
  i2_k12 : C.comp i2 k12 = j2
  diag_k12 : C.comp diag k12 = C.comp i1 s12
  i2_s12 : C.comp i2 s12 = j3
  diag_s12 : C.comp diag s12 = diag3
  i1_k23 : C.comp i1 k23 = j2
  i2_k23 : C.comp i2 k23 = j3
  diag_k23 : C.comp diag k23 = C.comp i2 s23
  i1_s23 : C.comp i1 s23 = j1
  diag_s23 : C.comp diag s23 = diag3

/-- Evaluation of an exponential `X^A` at a point `ptA : 1 → A`. -/
def expEvalPt {C : Cat} (L : HasFinLim C) {A X : C.Obj}
    (eA : ExpObj C L A X) (ptA : C.Hom L.term A) : C.Hom eA.obj X :=
  C.comp (L.pair (C.id eA.obj) (C.comp (L.toTerm eA.obj) ptA)) eA.ev

/-- Tangent bundle projection `π_X = ev_0 : X^D → X`. -/
def tanProj {C : Cat} (L : HasFinLim C) (S : InfinitesimalSite C L)
    (X : C.Obj) (eD : ExpObj C L S.D X) : C.Hom eD.obj X :=
  expEvalPt L eD S.pt

/-- Canonical zero section `0_X : X → X^D` (constant tangent vector). -/
def tanZero {C : Cat} (L : HasFinLim C) (S : InfinitesimalSite C L)
    (X : C.Obj) (eD : ExpObj C L S.D X) : C.Hom X eD.obj :=
  eD.curry L.fst

/-- Canonical negation `(-1)^* : X^D → X^D` on tangent vectors. -/
def tanNeg {C : Cat} (L : HasFinLim C) (S : InfinitesimalSite C L)
    (X : C.Obj) (eD : ExpObj C L S.D X) : C.Hom eD.obj eD.obj :=
  expPrecomp L eD eD S.neg

/-- Canonical comparison morphism `X^{D(2)} → X^D ×_X X^D` induced by `i_1, i_2 : D → D(2)`. -/
def comp2Map {C : Cat} (L : HasFinLim C) (S : InfinitesimalSite C L)
    (X : C.Obj) (eD : ExpObj C L S.D X) (eD2 : ExpObj C L S.D2 X) :
    C.Hom eD2.obj (L.pb (tanProj L S X eD) (tanProj L S X eD)) :=
  L.pbLift
    (expPrecomp L eD eD2 S.i1)
    (expPrecomp L eD eD2 S.i2)
    (by
      have evalPre : ∀ (α : C.Hom S.D S.D2), C.comp S.pt α = S.pt2 →
          C.comp (expPrecomp L eD eD2 α) (tanProj L S X eD) = expEvalPt L eD2 S.pt2 := by
        intro α hpt
        unfold tanProj expPrecomp expEvalPt
        rw [← C.comp_assoc]
        let g := eD.curry (C.comp (prodMap L (C.id eD2.obj) α) eD2.ev)
        have h1L : C.comp g (L.pair (C.id eD.obj) (C.comp (L.toTerm eD.obj) S.pt)) =
            L.pair g (C.comp (L.toTerm eD2.obj) S.pt) := by
          apply L.pair_unique
          · rw [C.comp_assoc, L.pair_fst, C.comp_id]
          · rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc,
              L.toTerm_unique (C.comp g (L.toTerm eD.obj))]
        have h1R : C.comp (L.pair (C.id eD2.obj) (C.comp (L.toTerm eD2.obj) S.pt))
              (prodMap L g (C.id S.D)) =
            L.pair g (C.comp (L.toTerm eD2.obj) S.pt) := by
          apply L.pair_unique
          · dsimp only [prodMap]
            rw [C.comp_assoc, L.pair_fst, ← C.comp_assoc, L.pair_fst, C.id_comp]
          · dsimp only [prodMap]
            rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc, L.pair_snd, C.comp_id]
        rw [h1L, ← h1R, C.comp_assoc, eD.ev_curry, ← C.comp_assoc]
        have h2 :
            C.comp (L.pair (C.id eD2.obj) (C.comp (L.toTerm eD2.obj) S.pt))
              (prodMap L (C.id eD2.obj) α) =
            L.pair (C.id eD2.obj) (C.comp (L.toTerm eD2.obj) S.pt2) := by
          apply L.pair_unique
          · dsimp only [prodMap]
            rw [C.comp_assoc, L.pair_fst, ← C.comp_assoc, L.pair_fst, C.id_comp]
          · dsimp only [prodMap]
            rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc, L.pair_snd, C.comp_assoc, hpt]
        rw [h2]
      rw [evalPre S.i1 S.pt_i1, evalPre S.i2 S.pt_i2])

/-- Canonical comparison morphism `X^{D(3)} → (X^D ×_X X^D) ×_X X^D`
induced by `j_1, j_2, j_3 : D → D(3)`. -/
def comp3Map {C : Cat} (L : HasFinLim C) (S : InfinitesimalSite C L)
    (X : C.Obj) (eD : ExpObj C L S.D X) (eD3 : ExpObj C L S.D3 X) :
    C.Hom eD3.obj
      (L.pb (C.comp (L.pbFst (tanProj L S X eD) (tanProj L S X eD)) (tanProj L S X eD))
        (tanProj L S X eD)) :=
  have evalPre : ∀ (α : C.Hom S.D S.D3), C.comp S.pt α = S.pt3 →
      C.comp (expPrecomp L eD eD3 α) (tanProj L S X eD) = expEvalPt L eD3 S.pt3 := by
    intro α hpt
    unfold tanProj expPrecomp expEvalPt
    rw [← C.comp_assoc]
    let g := eD.curry (C.comp (prodMap L (C.id eD3.obj) α) eD3.ev)
    have h1L : C.comp g (L.pair (C.id eD.obj) (C.comp (L.toTerm eD.obj) S.pt)) =
        L.pair g (C.comp (L.toTerm eD3.obj) S.pt) := by
      apply L.pair_unique
      · rw [C.comp_assoc, L.pair_fst, C.comp_id]
      · rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc,
          L.toTerm_unique (C.comp g (L.toTerm eD.obj))]
    have h1R : C.comp (L.pair (C.id eD3.obj) (C.comp (L.toTerm eD3.obj) S.pt))
          (prodMap L g (C.id S.D)) =
        L.pair g (C.comp (L.toTerm eD3.obj) S.pt) := by
      apply L.pair_unique
      · dsimp only [prodMap]
        rw [C.comp_assoc, L.pair_fst, ← C.comp_assoc, L.pair_fst, C.id_comp]
      · dsimp only [prodMap]
        rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc, L.pair_snd, C.comp_id]
    rw [h1L, ← h1R, C.comp_assoc, eD.ev_curry, ← C.comp_assoc]
    have h2 :
        C.comp (L.pair (C.id eD3.obj) (C.comp (L.toTerm eD3.obj) S.pt))
          (prodMap L (C.id eD3.obj) α) =
        L.pair (C.id eD3.obj) (C.comp (L.toTerm eD3.obj) S.pt3) := by
      apply L.pair_unique
      · dsimp only [prodMap]
        rw [C.comp_assoc, L.pair_fst, ← C.comp_assoc, L.pair_fst, C.id_comp]
      · dsimp only [prodMap]
        rw [C.comp_assoc, L.pair_snd, ← C.comp_assoc, L.pair_snd, C.comp_assoc, hpt]
    rw [h2]
  L.pbLift
    (L.pbLift
      (expPrecomp L eD eD3 S.j1)
      (expPrecomp L eD eD3 S.j2)
      (by rw [evalPre S.j1 S.pt_j1, evalPre S.j2 S.pt_j2]))
    (expPrecomp L eD eD3 S.j3)
    (by rw [← C.comp_assoc, L.pbLift_fst, evalPre S.j1 S.pt_j1, evalPre S.j3 S.pt_j3])

/-- Infinitesimal linearity of an object `X` with respect to an infinitesimal site `S`:
the exponentials `X^D, X^{D(2)}, X^{D(3)}` exist and the canonical comparison maps
`X^{D(2)} → X^D ×_X X^D` and `X^{D(3)} → (X^D ×_X X^D) ×_X X^D` are isomorphisms. -/
structure InfLinear (C : Cat) (L : HasFinLim C) (S : InfinitesimalSite C L) (X : C.Obj) where
  expD : ExpObj C L S.D X
  expD2 : ExpObj C L S.D2 X
  expD3 : ExpObj C L S.D3 X
  iso2 : Iso C expD2.obj (L.pb (tanProj L S X expD) (tanProj L S X expD))
  iso2_hom : iso2.hom = comp2Map L S X expD expD2
  iso3 : Iso C expD3.obj
    (L.pb (C.comp (L.pbFst (tanProj L S X expD) (tanProj L S X expD)) (tanProj L S X expD))
      (tanProj L S X expD))
  iso3_hom : iso3.hom = comp3Map L S X expD expD3

/-! ### Part 3: Standard Algebraic / SDG Model `AlgTopos = Fun(CRing, Set)` -/

/-- A small commutative ring (in `Type 0`). -/
structure CRing where
  carrier : Type 0
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A unital ring homomorphism between commutative rings. -/
structure CRingHom (A B : CRing) where
  toFun : A.carrier → B.carrier
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

/-- Identity ring homomorphism. -/
def CRingHom.id (A : CRing) : CRingHom A A where
  toFun a := a
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- Composition of ring homomorphisms. -/
def CRingHom.comp {A B C : CRing} (f : CRingHom A B) (g : CRingHom B C) : CRingHom A C where
  toFun a := g.toFun (f.toFun a)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add x y := by rw [f.map_add, g.map_add]
  map_mul x y := by rw [f.map_mul, g.map_mul]

/-- A covariant functor `CRing → Type 0` (a presheaf on affine schemes `Aff = CRing^op`). -/
structure AlgPresheaf where
  obj : CRing → Type 0
  map : ∀ {A B : CRing}, CRingHom A B → obj A → obj B
  map_id : ∀ (A : CRing) (x : obj A), map (CRingHom.id A) x = x
  map_comp : ∀ {A B C : CRing} (f : CRingHom A B) (g : CRingHom B C) (x : obj A),
    map (CRingHom.comp f g) x = map g (map f x)

/-- A natural transformation of presheaves in `AlgTopos`. -/
structure AlgNatTrans (P Q : AlgPresheaf) where
  app : ∀ (A : CRing), P.obj A → Q.obj A
  naturality : ∀ {A B : CRing} (f : CRingHom A B) (x : P.obj A),
    app B (P.map f x) = Q.map f (app A x)

/-- The standard algebraic / synthetic presheaf topos `AlgTopos = Fun(CRing, Type 0)`. -/
def AlgTopos : Cat where
  Obj := AlgPresheaf
  Hom := AlgNatTrans
  id P := { app := fun _ x => x, naturality := fun _ _ => rfl }
  comp f g :=
    { app := fun A x => g.app A (f.app A x)
      naturality := fun h x => by rw [f.naturality, g.naturality] }
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  comp_assoc f g h := by cases f; cases g; cases h; rfl

/-- Pointwise finite limits in `AlgTopos`. -/
def algFinLim : HasFinLim AlgTopos where
  term :=
    { obj := fun _ => PUnit
      map := fun _ _ => PUnit.unit
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  toTerm _ := { app := fun _ _ => PUnit.unit, naturality := fun _ _ => rfl }
  toTerm_unique f := by cases f; rfl
  prod P Q :=
    { obj := fun A => P.obj A × Q.obj A
      map := fun f p => (P.map f p.1, Q.map f p.2)
      map_id := fun A p => by rw [P.map_id, Q.map_id]
      map_comp := fun f g p => by rw [P.map_comp, Q.map_comp] }
  fst := { app := fun _ p => p.1, naturality := fun _ _ => rfl }
  snd := { app := fun _ p => p.2, naturality := fun _ _ => rfl }
  pair f g :=
    { app := fun A w => (f.app A w, g.app A w)
      naturality := fun h w => by rw [f.naturality, g.naturality] }
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  pair_unique {W X Y} {h} {f} {g} hf hg := by
    cases h with
    | mk ha hnat =>
      have h1 : ∀ A w, (ha A w).1 = f.app A w := fun A w =>
        congrFun (congrFun (congrArg AlgNatTrans.app hf) A) w
      have h2 : ∀ A w, (ha A w).2 = g.app A w := fun A w =>
        congrFun (congrFun (congrArg AlgNatTrans.app hg) A) w
      have heq : ha = fun A w => (f.app A w, g.app A w) := by
        funext A w
        exact Prod.ext (h1 A w) (h2 A w)
      subst heq; rfl
  pb {X Y Z} f g :=
    { obj := fun A => { p : X.obj A × Y.obj A // f.app A p.1 = g.app A p.2 }
      map := fun h p =>
        ⟨(X.map h p.1.1, Y.map h p.1.2), by
          dsimp only
          rw [f.naturality, g.naturality, p.2]⟩
      map_id := fun A p => by
        apply Subtype.ext
        exact Prod.ext (X.map_id A p.1.1) (Y.map_id A p.1.2)
      map_comp := fun h1 h2 p => by
        apply Subtype.ext
        exact Prod.ext (X.map_comp h1 h2 p.1.1) (Y.map_comp h1 h2 p.1.2) }
  pbFst _ _ := { app := fun _ p => p.1.1, naturality := fun _ _ => rfl }
  pbSnd _ _ := { app := fun _ p => p.1.2, naturality := fun _ _ => rfl }
  pbComm {X Y Z} f g := by
    dsimp only [AlgTopos]
    congr 1
    funext A p
    exact p.2
  pbLift u v huv :=
    { app := fun A w =>
        ⟨(u.app A w, v.app A w),
          congrFun (congrFun (congrArg AlgNatTrans.app huv) A) w⟩
      naturality := fun h w => by
        apply Subtype.ext
        exact Prod.ext (u.naturality h w) (v.naturality h w) }
  pbLift_fst _ _ _ := rfl
  pbLift_snd _ _ _ := rfl
  pbLift_unique {W X Y Z} {f} {g} {k} {u} {v} huv h1 h2 := by
    cases k with
    | mk ka knat =>
      have hk1 : ∀ A w, (ka A w).1.1 = u.app A w := fun A w =>
        congrFun (congrFun (congrArg AlgNatTrans.app h1) A) w
      have hk2 : ∀ A w, (ka A w).1.2 = v.app A w := fun A w =>
        congrFun (congrFun (congrArg AlgNatTrans.app h2) A) w
      have heq : ka = fun A w =>
          ⟨(u.app A w, v.app A w),
            congrFun (congrFun (congrArg AlgNatTrans.app huv) A) w⟩ := by
        funext A w
        apply Subtype.ext
        exact Prod.ext (hk1 A w) (hk2 A w)
      subst heq; rfl

/-- The ring of dual numbers `A[ε]/(ε^2)` over a commutative ring `A`. -/
def dualNumbers (A : CRing) : CRing where
  carrier := A.carrier × A.carrier
  zero := (A.zero, A.zero)
  one := (A.one, A.zero)
  add x y := (A.add x.1 y.1, A.add x.2 y.2)
  neg x := (A.neg x.1, A.neg x.2)
  mul x y := (A.mul x.1 y.1, A.add (A.mul x.1 y.2) (A.mul x.2 y.1))
  add_assoc a b c := Prod.ext (A.add_assoc _ _ _) (A.add_assoc _ _ _)
  zero_add a := Prod.ext (A.zero_add _) (A.zero_add _)
  add_zero a := Prod.ext (A.add_zero _) (A.add_zero _)
  add_comm a b := Prod.ext (A.add_comm _ _) (A.add_comm _ _)
  add_neg a := Prod.ext (A.add_neg _) (A.add_neg _)
  mul_assoc a b c := by
    apply Prod.ext
    · exact A.mul_assoc _ _ _
    · dsimp only
      rw [A.left_distrib, A.mul_comm (A.add _ _) c.1, A.left_distrib,
        A.mul_comm c.1 (A.mul a.1 b.2), A.mul_comm c.1 (A.mul a.2 b.1),
        A.mul_assoc, A.mul_assoc, A.mul_assoc, A.add_assoc]
  one_mul a := by
    apply Prod.ext
    · exact A.one_mul _
    · dsimp only
      have h0 : A.mul A.zero a.1 = A.zero := by
        have h1 := A.left_distrib a.1 A.zero A.zero
        rw [A.zero_add] at h1
        have h2 := congrArg (fun z => A.add z (A.neg (A.mul a.1 A.zero))) h1
        rw [A.add_neg, A.add_assoc, A.add_neg, A.add_zero] at h2
        rw [A.mul_comm]; exact h2.symm
      rw [A.one_mul, h0, A.add_zero]
  mul_one a := by
    apply Prod.ext
    · exact A.mul_one _
    · dsimp only
      have h0 : A.mul a.1 A.zero = A.zero := by
        have h1 := A.left_distrib a.1 A.zero A.zero
        rw [A.zero_add] at h1
        have h2 := congrArg (fun z => A.add z (A.neg (A.mul a.1 A.zero))) h1
        rw [A.add_neg, A.add_assoc, A.add_neg, A.add_zero] at h2
        exact h2.symm
      rw [h0, A.mul_one, A.zero_add]
  mul_comm a b := by
    apply Prod.ext
    · exact A.mul_comm _ _
    · dsimp only
      rw [A.mul_comm a.1 b.2, A.mul_comm a.2 b.1, A.add_comm]
  left_distrib a b c := by
    apply Prod.ext
    · exact A.left_distrib _ _ _
    · dsimp only
      rw [A.left_distrib, A.left_distrib]
      rw [A.add_assoc, ← A.add_assoc (A.mul a.1 c.2) (A.mul a.2 b.1),
        A.add_comm (A.mul a.1 c.2) (A.mul a.2 b.1), A.add_assoc, ← A.add_assoc]

/-- Functorial action of `CRingHom` on dual numbers. -/
def dualNumbersMap {A B : CRing} (f : CRingHom A B) :
    CRingHom (dualNumbers A) (dualNumbers B) where
  toFun x := (f.toFun x.1, f.toFun x.2)
  map_zero := Prod.ext f.map_zero f.map_zero
  map_one := Prod.ext f.map_one f.map_zero
  map_add x y := Prod.ext (f.map_add _ _) (f.map_add _ _)
  map_mul x y := Prod.ext (f.map_mul _ _) (by
    change f.toFun (A.add (A.mul x.1 y.2) (A.mul x.2 y.1)) =
      B.add (B.mul (f.toFun x.1) (f.toFun y.2)) (B.mul (f.toFun x.2) (f.toFun y.1))
    rw [f.map_add, f.map_mul, f.map_mul])

/-- The line object `R(A) = A` in `AlgTopos`. -/
def lineObj : AlgPresheaf where
  obj A := A.carrier
  map f a := f.toFun a
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The infinitesimally thickened point `D(A) = {d ∈ A | d^2 = 0}` in `AlgTopos`. -/
def infD : AlgPresheaf where
  obj A := { d : A.carrier // A.mul d d = A.zero }
  map f d := ⟨f.toFun d.1, by rw [← f.map_mul, d.2, f.map_zero]⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The first-order infinitesimal cross `D(2)(A) = {(d_1, d_2) ∈ A^2 | d_1^2 = d_2^2 = d_1 d_2 = 0}`. -/
def infD2 : AlgPresheaf where
  obj A := { p : A.carrier × A.carrier //
    A.mul p.1 p.1 = A.zero ∧ A.mul p.2 p.2 = A.zero ∧ A.mul p.1 p.2 = A.zero }
  map f p := ⟨(f.toFun p.1.1, f.toFun p.1.2),
    ⟨by rw [← f.map_mul, p.2.1, f.map_zero],
     by rw [← f.map_mul, p.2.2.1, f.map_zero],
     by rw [← f.map_mul, p.2.2.2, f.map_zero]⟩⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The three-fold infinitesimal cross `D(3)(A) = {(d_1, d_2, d_3) ∈ A^3 | d_i d_j = 0}`. -/
def infD3 : AlgPresheaf where
  obj A := { p : A.carrier × A.carrier × A.carrier //
    A.mul p.1 p.1 = A.zero ∧ A.mul p.2.1 p.2.1 = A.zero ∧ A.mul p.2.2 p.2.2 = A.zero ∧
    A.mul p.1 p.2.1 = A.zero ∧ A.mul p.1 p.2.2 = A.zero ∧ A.mul p.2.1 p.2.2 = A.zero }
  map f p := ⟨(f.toFun p.1.1, f.toFun p.1.2.1, f.toFun p.1.2.2),
    ⟨by rw [← f.map_mul, p.2.1, f.map_zero],
     by rw [← f.map_mul, p.2.2.1, f.map_zero],
     by rw [← f.map_mul, p.2.2.2.1, f.map_zero],
     by rw [← f.map_mul, p.2.2.2.2.1, f.map_zero],
     by rw [← f.map_mul, p.2.2.2.2.2.1, f.map_zero],
     by rw [← f.map_mul, p.2.2.2.2.2.2, f.map_zero]⟩⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The dual-numbers tangent presheaf `TX(A) = X(A[ε]/(ε^2))` in `AlgTopos`. -/
def algTan (X : AlgPresheaf) : AlgPresheaf where
  obj A := X.obj (dualNumbers A)
  map f x := X.map (dualNumbersMap f) x
  map_id A x := by
    have h : dualNumbersMap (CRingHom.id A) = CRingHom.id (dualNumbers A) := rfl
    rw [h, X.map_id]
  map_comp f g x := by
    have h : dualNumbersMap (CRingHom.comp f g) =
        CRingHom.comp (dualNumbersMap f) (dualNumbersMap g) := rfl
    rw [h, X.map_comp]

/-- The affine scheme `Spec(B) = Hom_{CRing}(B, -)` in `AlgTopos`. -/
def specObj (B : CRing) : AlgPresheaf where
  obj A := CRingHom B A
  map f g := CRingHom.comp g f
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- A derivation `δ : B → A` along a ring homomorphism `f : B → A`. -/
structure Derivation (B A : CRing) (f : CRingHom B A) where
  toFun : B.carrier → A.carrier
  map_add : ∀ x y, toFun (B.add x y) = A.add (toFun x) (toFun y)
  leibniz : ∀ x y, toFun (B.mul x y) = A.add (A.mul (f.toFun x) (toFun y)) (A.mul (toFun x) (f.toFun y))

/-- The derivation bundle `Der(B, -) → Spec(B)` in `AlgTopos`, whose `A`-points are
pairs `(f : B → A, δ ∈ Der(B, A_f))`. -/
def derBundleObj (B : CRing) : AlgPresheaf where
  obj A := Σ f : CRingHom B A, Derivation B A f
  map g p :=
    ⟨CRingHom.comp p.1 g,
      { toFun := fun b => g.toFun (p.2.toFun b)
        map_add := fun x y => by rw [p.2.map_add, g.map_add]
        leibniz := fun x y => by rw [p.2.leibniz, g.map_add, g.map_mul, g.map_mul]; rfl }⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Projection `Der(B, -) → Spec(B)`. -/
def derBundleProj (B : CRing) : AlgNatTrans (derBundleObj B) (specObj B) where
  app _ p := p.1
  naturality _ _ := rfl

/-- Fiberwise abelian group object structure on `Der(B, -) → Spec(B)` in `AlgTopos / Spec(B)`. -/
def derBundleAb (B : CRing) :
    AbObj (SliceCat AlgTopos (specObj B)) (sliceFinLim AlgTopos algFinLim (specObj B)) where
  carrier := ⟨derBundleObj B, derBundleProj B⟩
  struct :=
    { zero :=
        { hom :=
            { app := fun A f =>
                ⟨f,
                  { toFun := fun _ => A.zero
                    map_add := fun _ _ => (A.zero_add A.zero).symm
                    leibniz := fun x y => by
                      have hz : ∀ u : A.carrier, A.mul u A.zero = A.zero := fun u => by
                        have h1 := A.left_distrib u A.zero A.zero
                        rw [A.zero_add] at h1
                        have h2 := congrArg (fun z => A.add z (A.neg (A.mul u A.zero))) h1
                        rw [A.add_neg, A.add_assoc, A.add_neg, A.add_zero] at h2
                        exact h2.symm
                      rw [hz, A.mul_comm A.zero, hz, A.zero_add] }⟩
              naturality := fun {A B'} g f => by
                change (⟨CRingHom.comp f g, _⟩ : Σ h : CRingHom B B', Derivation B B' h) =
                  ⟨CRingHom.comp f g, _⟩
                congr 1; congr 1; funext _; exact g.map_zero.symm }
          comm := rfl }
      add :=
        { hom :=
            { app := fun A p =>
                ⟨p.1.1.1,
                  { toFun := fun b => A.add (p.1.1.2.toFun b) (p.1.2.2.toFun b)
                    map_add := fun x y => by
                      rw [p.1.1.2.map_add, p.1.2.2.map_add, A.add_assoc,
                        ← A.add_assoc (p.1.1.2.toFun y) (p.1.2.2.toFun x),
                        A.add_comm (p.1.1.2.toFun y) (p.1.2.2.toFun x),
                        A.add_assoc, ← A.add_assoc]
                    leibniz := fun x y => by
                      cases p with
                      | mk pp hpp =>
                        cases pp with
                        | mk p1 p2 =>
                          cases p1 with
                          | mk f1 d1 =>
                            cases p2 with
                            | mk f2 d2 =>
                              change f1 = f2 at hpp
                              subst hpp
                              dsimp only
                              rw [d1.leibniz, d2.leibniz]
                              rw [A.left_distrib, A.mul_comm (A.add _ _) (f1.toFun y),
                                A.left_distrib, A.mul_comm (f1.toFun y) (d1.toFun x),
                                A.mul_comm (f1.toFun y) (d2.toFun x)]
                              rw [A.add_assoc, ← A.add_assoc (A.mul (d1.toFun x) (f1.toFun y)),
                                A.add_comm (A.mul (d1.toFun x) (f1.toFun y)),
                                A.add_assoc, ← A.add_assoc] }⟩
              naturality := fun {A B'} g p => by
                change (⟨CRingHom.comp p.1.1.1 g, _⟩ : Σ h : CRingHom B B', Derivation B B' h) =
                  ⟨CRingHom.comp p.1.1.1 g, _⟩
                congr 1; congr 1; funext b; exact (g.map_add _ _).symm }
          comm := rfl }
      neg :=
        { hom :=
            { app := fun A p =>
                ⟨p.1,
                  { toFun := fun b => A.neg (p.2.toFun b)
                    map_add := fun x y => by
                      rw [p.2.map_add]
                      have hneg : ∀ u v : A.carrier, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := fun u v => by
                        have h0 : A.add (A.add u v) (A.add (A.neg u) (A.neg v)) = A.zero := by
                          rw [A.add_assoc, ← A.add_assoc v (A.neg u), A.add_comm v (A.neg u),
                            A.add_assoc, A.add_neg, A.add_zero, A.add_neg]
                        have h1 := congrArg (fun z => A.add (A.neg (A.add u v)) z) h0
                        rw [A.add_zero, ← A.add_assoc, A.add_comm (A.neg (A.add u v)),
                          A.add_neg, A.zero_add] at h1
                        exact h1.symm
                      exact hneg _ _
                    leibniz := fun x y => by
                      rw [p.2.leibniz]
                      have hneg : ∀ u v : A.carrier, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := fun u v => by
                        have h0 : A.add (A.add u v) (A.add (A.neg u) (A.neg v)) = A.zero := by
                          rw [A.add_assoc, ← A.add_assoc v (A.neg u), A.add_comm v (A.neg u),
                            A.add_assoc, A.add_neg, A.add_zero, A.add_neg]
                        have h1 := congrArg (fun z => A.add (A.neg (A.add u v)) z) h0
                        rw [A.add_zero, ← A.add_assoc, A.add_comm (A.neg (A.add u v)),
                          A.add_neg, A.zero_add] at h1
                        exact h1.symm
                      have hnm : ∀ u v : A.carrier, A.neg (A.mul u v) = A.mul u (A.neg v) := fun u v => by
                        have h0 : A.add (A.mul u v) (A.mul u (A.neg v)) = A.zero := by
                          rw [← A.left_distrib, A.add_neg]
                          have h1 := A.left_distrib u A.zero A.zero
                          rw [A.zero_add] at h1
                          have h2 := congrArg (fun z => A.add z (A.neg (A.mul u A.zero))) h1
                          rw [A.add_neg, A.add_assoc, A.add_neg, A.add_zero] at h2
                          exact h2.symm
                        have h1 := congrArg (fun z => A.add (A.neg (A.mul u v)) z) h0
                        rw [A.add_zero, ← A.add_assoc, A.add_comm (A.neg (A.mul u v)),
                          A.add_neg, A.zero_add] at h1
                        exact h1.symm
                      rw [hneg, hnm, A.mul_comm (p.2.toFun x), hnm, A.mul_comm (p.1.toFun y)] }⟩
              naturality := fun {A B'} g p => by
                change (⟨CRingHom.comp p.1 g, _⟩ : Σ h : CRingHom B B', Derivation B B' h) =
                  ⟨CRingHom.comp p.1 g, _⟩
                congr 1; congr 1; funext b
                have h0 := congrArg g.toFun (A.add_neg (p.2.toFun b))
                rw [g.map_add, g.map_zero] at h0
                have h1 := congrArg (fun z => B'.add (B'.neg (g.toFun (p.2.toFun b))) z) h0
                rw [← B'.add_assoc, B'.add_comm (B'.neg _), B'.add_neg, B'.zero_add, B'.add_zero] at h1
                exact h1.symm }
          comm := rfl }
      add_assoc := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A p
        change (⟨p.1.1.1.1.1, _⟩ : Σ h : CRingHom B A, Derivation B A h) = ⟨p.1.1.1.1.1, _⟩
        congr 1; congr 1; funext b; exact A.add_assoc _ _ _
      zero_add := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A p
        cases p with
        | mk f d =>
          cases d with
          | mk df da dl =>
            change (⟨f, _⟩ : Σ h : CRingHom B A, Derivation B A h) = ⟨f, _⟩
            congr 1; congr 1; funext b; exact A.zero_add (df b)
      add_zero := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A p
        cases p with
        | mk f d =>
          cases d with
          | mk df da dl =>
            change (⟨f, _⟩ : Σ h : CRingHom B A, Derivation B A h) = ⟨f, _⟩
            congr 1; congr 1; funext b; exact A.add_zero (df b)
      add_comm := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A p
        cases p with
        | mk pp hpp =>
          cases pp with
          | mk p1 p2 =>
            cases p1 with
            | mk f1 d1 =>
              cases p2 with
              | mk f2 d2 =>
                change f1 = f2 at hpp
                subst hpp
                change (⟨f1, _⟩ : Σ h : CRingHom B A, Derivation B A h) = ⟨f1, _⟩
                congr 1; congr 1; funext b; exact A.add_comm (d2.toFun b) (d1.toFun b)
      add_neg := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A p
        cases p with
        | mk f d =>
          change (⟨f, _⟩ : Σ h : CRingHom B A, Derivation B A h) = ⟨f, _⟩
          congr 1; congr 1; funext b; exact A.add_neg (d.toFun b) }

/-- Equivalence relation identifying the origins of two copies of `A` in `R ⨿_1 R`. -/
inductive TwoLinesRel (A : CRing) : Bool × A.carrier → Bool × A.carrier → Prop
  | origin : TwoLinesRel A (false, A.zero) (true, A.zero)

/-- The amalgamated union of two lines `R ⨿_1 R` in `AlgTopos`. -/
def twoLines : AlgPresheaf where
  obj A := Quot (TwoLinesRel A)
  map f :=
    Quot.lift (fun p => Quot.mk (TwoLinesRel _) (p.1, f.toFun p.2)) (by
      intro a b h
      cases h
      rw [f.map_zero]
      exact Quot.sound TwoLinesRel.origin)
  map_id A := Quot.ind (fun _ => rfl)
  map_comp f g := Quot.ind (fun _ => rfl)

/-- The abelian group object `R` in `AlgTopos / 1`. -/
def lineAbOverTerm :
    AbObj (SliceCat AlgTopos algFinLim.term) (sliceFinLim AlgTopos algFinLim algFinLim.term) where
  carrier := ⟨lineObj, algFinLim.toTerm lineObj⟩
  struct :=
    { zero := { hom := { app := fun A _ => A.zero, naturality := fun f _ => f.map_zero.symm }, comm := rfl }
      add := { hom := { app := fun A p => A.add p.1.1 p.1.2, naturality := fun f p => (f.map_add _ _).symm }, comm := rfl }
      neg :=
        { hom :=
            { app := fun A a => A.neg a
              naturality := fun {A B} f (a : A.carrier) => by
                change B.neg (f.toFun a) = f.toFun (A.neg a)
                have h0 : B.add (f.toFun a) (f.toFun (A.neg a)) = B.zero := by
                  rw [← f.map_add, A.add_neg, f.map_zero]
                have h1 := congrArg (fun z => B.add (B.neg (f.toFun a)) z) h0
                rw [← B.add_assoc, B.add_comm (B.neg _), B.add_neg, B.zero_add, B.add_zero] at h1
                exact h1.symm }
          comm := rfl }
      add_assoc := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A p
        dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim, prodMap, prodAssoc]
        exact A.add_assoc _ _ _
      zero_add := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A a
        dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim]
        exact A.zero_add a
      add_zero := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A a
        dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim]
        exact A.add_zero a
      add_comm := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A p
        dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim, prodSwap]
        exact A.add_comm _ _
      add_neg := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A a
        dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim]
        exact A.add_neg a }

/-- The trivial zero bundle `R → R` in `Ab(AlgTopos / R)`. -/
def zeroBundleOverLine :
    AbObj (SliceCat AlgTopos lineObj) (sliceFinLim AlgTopos algFinLim lineObj) where
  carrier := idSliceObj AlgTopos lineObj
  struct :=
    { zero := { hom := AlgTopos.id lineObj, comm := rfl }
      add := { hom := { app := fun _ p => p.1.1, naturality := fun _ _ => rfl }, comm := rfl }
      neg := { hom := AlgTopos.id lineObj, comm := rfl }
      add_assoc := rfl
      zero_add := rfl
      add_zero := rfl
      add_comm := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A p
        dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim, prodSwap, idSliceObj]
        exact p.2.symm
      add_neg := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        rfl }

/-- The rank-2 trivial bundle `R × (R × R) → R` in `Ab(AlgTopos / R)`. -/
def rank2BundleOverLine :
    AbObj (SliceCat AlgTopos lineObj) (sliceFinLim AlgTopos algFinLim lineObj) where
  carrier :=
    ⟨algFinLim.prod lineObj (algFinLim.prod lineObj lineObj), algFinLim.fst⟩
  struct :=
    { zero :=
        { hom :=
            { app := fun A a => (a, (A.zero, A.zero))
              naturality := fun f a => Prod.ext rfl (Prod.ext f.map_zero.symm f.map_zero.symm) }
          comm := rfl }
      add :=
        { hom :=
            { app := fun A p => (p.1.1.1, (A.add p.1.1.2.1 p.1.2.2.1, A.add p.1.1.2.2 p.1.2.2.2))
              naturality := fun f p =>
                Prod.ext rfl (Prod.ext (f.map_add _ _).symm (f.map_add _ _).symm) }
          comm := rfl }
      neg :=
        { hom :=
            { app := fun A p => (p.1, (A.neg p.2.1, A.neg p.2.2))
              naturality := fun {A B} f p => by
                have hng : ∀ u : A.carrier, B.neg (f.toFun u) = f.toFun (A.neg u) := fun u => by
                  have h0 := congrArg f.toFun (A.add_neg u)
                  rw [f.map_add, f.map_zero] at h0
                  have h1 := congrArg (fun z => B.add (B.neg (f.toFun u)) z) h0
                  rw [← B.add_assoc, B.add_comm (B.neg _), B.add_neg, B.zero_add, B.add_zero] at h1
                  exact h1.symm
                exact Prod.ext rfl (Prod.ext (hng _) (hng _)) }
          comm := rfl }
      add_assoc := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A p
        dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim, prodMap, prodAssoc]
        exact Prod.ext rfl (Prod.ext (A.add_assoc _ _ _) (A.add_assoc _ _ _))
      zero_add := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A p
        dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim]
        exact Prod.ext rfl (Prod.ext (A.zero_add _) (A.zero_add _))
      add_zero := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A p
        dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim]
        exact Prod.ext rfl (Prod.ext (A.add_zero _) (A.add_zero _))
      add_comm := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A p
        dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim, prodSwap]
        exact Prod.ext p.2.symm (Prod.ext (A.add_comm _ _) (A.add_comm _ _))
      add_neg := by
        change SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _ = SliceHom.mk (C := AlgTopos) (AlgNatTrans.mk _ _) _
        congr 1; congr 1; funext A p
        dsimp only [SliceCat, AlgTopos, sliceFinLim, algFinLim]
        exact Prod.ext rfl (Prod.ext (A.add_neg _) (A.add_neg _)) }

/-- Main theorem of MathOverflow 186978:
Complete characterization of the relationship between the synthetic tangent space `TX = X^D`
and the Beck tangent category `T(E / X)` both in an arbitrary smooth topos / infinitesimal site
and in the concrete standard algebraic SDG model `AlgTopos = Fun(CRing, Set)`. -/
theorem main :
    -- (1) Slice–Tangent Equivalence for any category with finite limits
    (∀ (C : Cat) (L : HasFinLim C) (X : C.Obj),
      (∀ u : SliceObj C X,
        Nonempty (CatIso (SliceCat (SliceCat C X) u) (SliceCat C u.dom))) ∧
      Nonempty (CatIso
        (AbCat (SliceCat (SliceCat C X) (idSliceObj C X))
          (sliceFinLim (SliceCat C X) (sliceFinLim C L X) (idSliceObj C X)))
        (AbCat (SliceCat C X) (sliceFinLim C L X))) ∧
      Nonempty (CatIso (TangentSliceCat C L X) (TangentOverCat C L X))) ∧
    -- (2) Infinitesimal Linearity ⇒ Canonical Abelian Group Structure on TX in E/X & Functoriality
    (∀ (C : Cat) (L : HasFinLim C) (S : InfinitesimalSite C L),
      ∃ liftAb : ∀ (X : C.Obj) (IL : InfLinear C L S X),
          AbStruct (SliceCat C X) (sliceFinLim C L X) ⟨IL.expD.obj, tanProj L S X IL.expD⟩,
        (∀ (X : C.Obj) (IL : InfLinear C L S X),
          (liftAb X IL).zero.hom = tanZero L S X IL.expD ∧
          (liftAb X IL).neg.hom = tanNeg L S X IL.expD) ∧
        (∀ (Y X : C.Obj) (ILY : InfLinear C L S Y) (ILX : InfLinear C L S X)
            (f : C.Hom Y X),
          ∃ tf : TangentHom C L
              ⟨Y, ⟨⟨ILY.expD.obj, tanProj L S Y ILY.expD⟩, liftAb Y ILY⟩⟩
              ⟨X, ⟨⟨ILX.expD.obj, tanProj L S X ILX.expD⟩, liftAb X ILX⟩⟩,
            tf.baseMap = f ∧ tf.totalMap = expPostcomp L ILY.expD ILX.expD f)) ∧
    -- (3) Standard SDG Model AlgTopos: Infinitesimal Site, Dual-Numbers Exponential, Kock–Lawvere
    (∃ (S : InfinitesimalSite AlgTopos algFinLim)
       (eD : ∀ X : AlgPresheaf, ExpObj AlgTopos algFinLim S.D X),
      S.D = infD ∧ S.D2 = infD2 ∧ S.D3 = infD3 ∧
      (∀ X : AlgPresheaf, (eD X).obj = algTan X) ∧
      IsIso (C := AlgTopos)
        (X := algFinLim.prod lineObj lineObj)
        (Y := algTan lineObj)
        { app := fun _ p => p
          naturality := fun _ _ => rfl } ∧
      -- (4) Affine Schemes Spec(B): Infinitesimal Linearity & TX ≅ Der(B, -) in Ab(AlgTopos/Spec B)
      (∀ B : CRing,
        ∃ IL : InfLinear AlgTopos algFinLim S (specObj B),
          IL.expD.obj = algTan (specObj B) ∧
          ∃ A : AbStruct (SliceCat AlgTopos (specObj B))
              (sliceFinLim AlgTopos algFinLim (specObj B))
              ⟨IL.expD.obj, tanProj algFinLim S (specObj B) IL.expD⟩,
            A.zero.hom = tanZero algFinLim S (specObj B) IL.expD ∧
            A.neg.hom = tanNeg algFinLim S (specObj B) IL.expD ∧
            Nonempty (Iso (AbCat (SliceCat AlgTopos (specObj B))
              (sliceFinLim AlgTopos algFinLim (specObj B)))
              ⟨⟨IL.expD.obj, tanProj algFinLim S (specObj B) IL.expD⟩, A⟩
              (derBundleAb B))) ∧
      -- (5) Strict Non-Equivalence I: TX is a single object inside Ab(AlgTopos / X)
      (∃ A1 : AbStruct (SliceCat AlgTopos algFinLim.term)
            (sliceFinLim AlgTopos algFinLim algFinLim.term)
            ⟨(eD algFinLim.term).obj, tanProj algFinLim S algFinLim.term (eD algFinLim.term)⟩,
        ¬ Nonempty (Iso (AbCat (SliceCat AlgTopos algFinLim.term)
          (sliceFinLim AlgTopos algFinLim algFinLim.term))
          ⟨_, A1⟩ lineAbOverTerm)) ∧
      (∃ AR : AbStruct (SliceCat AlgTopos lineObj)
            (sliceFinLim AlgTopos algFinLim lineObj)
            ⟨(eD lineObj).obj, tanProj algFinLim S lineObj (eD lineObj)⟩,
        ¬ Nonempty (Iso (AbCat (SliceCat AlgTopos lineObj)
          (sliceFinLim AlgTopos algFinLim lineObj))
          ⟨_, AR⟩ zeroBundleOverLine) ∧
        ¬ Nonempty (Iso (AbCat (SliceCat AlgTopos lineObj)
          (sliceFinLim AlgTopos algFinLim lineObj))
          ⟨_, AR⟩ rank2BundleOverLine)) ∧
      -- (6) Strict Non-Equivalence II: twoLines fails infinitesimal linearity and admits
      --     no abelian group object structure on T(twoLines) with zero section 0_{twoLines}
      (¬ Nonempty (InfLinear AlgTopos algFinLim S twoLines) ∧
       ∀ A : AbStruct (SliceCat AlgTopos twoLines)
           (sliceFinLim AlgTopos algFinLim twoLines)
           ⟨(eD twoLines).obj, tanProj algFinLim S twoLines (eD twoLines)⟩,
         A.zero.hom ≠ tanZero algFinLim S twoLines (eD twoLines))) := by
  sorry

end OMA.S_mo_186978
