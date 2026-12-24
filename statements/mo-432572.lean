import Mathlib.Init

/-!
# The Tangent Bundle and Dual Tangent Bundle in Topos Theory (mo-432572)

First-principles categorical formalization of the two tangent-bundle constructions
associated with a classifying topos `B = B T` (`mo-432572`, *The tangent bundle and
dual tangent bundle in topos theory*):

1. **Internal (Beck / Goodwillie) Tangent Bundle `T B -> B`**:
   For any finitely complete category (`LexCat`) `C` and object `B : C.toCat.Obj`, the
   slice category `sliceLexCat C B` is canonically finitely complete, and the fiber of the
   Beck tangent bundle over `B` is `BeckTangentFiber C B := AbGroupObj (sliceLexCat C B)`
   (internal abelian group objects in `C_{/B}`, the heart of `Sp(C_{/B})`).
   Every `LexFunctor F : C -> D` (in particular, any `X`-point `M : B -> X`) pushes
   forward internal tangent fibers with exact carrier `(F.obj E.dom, F.map E.proj)` while
   preserving `AbGroupIso` and `ZeroAbGroup`. Every base morphism `f : A -> B` induces
   base-change pullback with exact carrier `(C.pb E.proj f, C.pbProj2 E.proj f)` while
   preserving `AbGroupIso` and `ZeroAbGroup`.
2. **Points-Level (Dual) Tangent Bundle `B(T T) -> B T` and Groupoid Slice-Collapse**:
   When the category of `X`-points `Pts_X(B)` is a `Groupoid` `G` (as for classifying
   topoi `BG` of `G`-torsors), the slice category `groupoidSliceLexCat G M` over any point
   `M` is finitely complete and contractible, forcing every internal abelian group object
   in `G_{/M}` to be isomorphic to `ZeroAbGroup`.
3. **Concrete Classifying-Topos Separation (`B Z_2`)**:
   Constructing the classifying topos of `Z_2`-sets (`LexCat`) alongside the non-discrete
   groupoid of `Z_2`-torsors (`Groupoid` with a non-identity automorphism) separates the
   two tangent bundles: `T(B Z_2)` has a non-trivial Beck module over the terminal object
   (carrying a non-identity endomorphism), whereas every fiber of the groupoid-points dual
   tangent bundle collapses to zero.
4. **Non-Collapse Contrast on the Object Classifier (`Set`)**:
   When the points category is not a groupoid (having a non-invertible morphism, realized
   by `Set`, the category of `Set`-points of the object classifier), the dual tangent
   fiber over the terminal object contains a non-trivial internal abelian group object.
-/

namespace OMA.S_mo_432572

/-- A 1-category with explicit identity and composition laws. -/
structure Cat : Type 1 where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom A B → Hom B C → Hom A C
  id_left : ∀ {A B : Obj} (f : Hom A B), comp (id A) f = f
  id_right : ∀ {A B : Obj} (f : Hom A B), comp f (id B) = f
  comp_assoc : ∀ {A B C D : Obj} (f : Hom A B) (g : Hom B C) (h : Hom C D),
    comp (comp f g) h = comp f (comp g h)

/-- An isomorphism in a 1-category. -/
structure CatIso (C : Cat) (A B : C.Obj) : Type where
  hom : C.Hom A B
  inv : C.Hom B A
  hom_inv : C.comp hom inv = C.id A
  inv_hom : C.comp inv hom = C.id B

/-- A groupoid: a 1-category in which every morphism has a two-sided inverse. -/
structure Groupoid : Type 1 where
  toCat : Cat
  inv : {A B : toCat.Obj} → toCat.Hom A B → toCat.Hom B A
  comp_inv_right : ∀ {A B : toCat.Obj} (f : toCat.Hom A B), toCat.comp f (inv f) = toCat.id A
  comp_inv_left : ∀ {A B : toCat.Obj} (f : toCat.Hom A B), toCat.comp (inv f) f = toCat.id B

/-- A finitely complete (lex) category: a 1-category with a terminal object and all pullbacks. -/
structure LexCat : Type 1 where
  toCat : Cat
  term : toCat.Obj
  toTerm : (A : toCat.Obj) → toCat.Hom A term
  toTerm_unique : ∀ {A : toCat.Obj} (f g : toCat.Hom A term), f = g
  pb : {X Y Z : toCat.Obj} → toCat.Hom X Z → toCat.Hom Y Z → toCat.Obj
  pbProj1 : {X Y Z : toCat.Obj} → (f : toCat.Hom X Z) → (g : toCat.Hom Y Z) → toCat.Hom (pb f g) X
  pbProj2 : {X Y Z : toCat.Obj} → (f : toCat.Hom X Z) → (g : toCat.Hom Y Z) → toCat.Hom (pb f g) Y
  pbComm : ∀ {X Y Z : toCat.Obj} (f : toCat.Hom X Z) (g : toCat.Hom Y Z),
    toCat.comp (pbProj1 f g) f = toCat.comp (pbProj2 f g) g
  pbLift : {X Y Z W : toCat.Obj} → (f : toCat.Hom X Z) → (g : toCat.Hom Y Z) →
    (p : toCat.Hom W X) → (q : toCat.Hom W Y) → toCat.comp p f = toCat.comp q g →
    toCat.Hom W (pb f g)
  pbLift_proj1 : ∀ {X Y Z W : toCat.Obj} (f : toCat.Hom X Z) (g : toCat.Hom Y Z)
    (p : toCat.Hom W X) (q : toCat.Hom W Y) (h : toCat.comp p f = toCat.comp q g),
    toCat.comp (pbLift f g p q h) (pbProj1 f g) = p
  pbLift_proj2 : ∀ {X Y Z W : toCat.Obj} (f : toCat.Hom X Z) (g : toCat.Hom Y Z)
    (p : toCat.Hom W X) (q : toCat.Hom W Y) (h : toCat.comp p f = toCat.comp q g),
    toCat.comp (pbLift f g p q h) (pbProj2 f g) = q
  pbLift_unique : ∀ {X Y Z W : toCat.Obj} (f : toCat.Hom X Z) (g : toCat.Hom Y Z)
    (u v : toCat.Hom W (pb f g)),
    toCat.comp u (pbProj1 f g) = toCat.comp v (pbProj1 f g) →
    toCat.comp u (pbProj2 f g) = toCat.comp v (pbProj2 f g) →
    u = v

/-- Binary product in a `LexCat` defined as the pullback over the terminal object. -/
abbrev binProd (C : LexCat) (X Y : C.toCat.Obj) : C.toCat.Obj :=
  C.pb (C.toTerm X) (C.toTerm Y)

/-- First projection of `binProd`. -/
abbrev prodProj1 (C : LexCat) (X Y : C.toCat.Obj) : C.toCat.Hom (binProd C X Y) X :=
  C.pbProj1 (C.toTerm X) (C.toTerm Y)

/-- Second projection of `binProd`. -/
abbrev prodProj2 (C : LexCat) (X Y : C.toCat.Obj) : C.toCat.Hom (binProd C X Y) Y :=
  C.pbProj2 (C.toTerm X) (C.toTerm Y)

/-- Universal pairing morphism into `binProd`. -/
abbrev prodPair (C : LexCat) {W X Y : C.toCat.Obj}
    (p : C.toCat.Hom W X) (q : C.toCat.Hom W Y) : C.toCat.Hom W (binProd C X Y) :=
  C.pbLift (C.toTerm X) (C.toTerm Y) p q (C.toTerm_unique _ _)

/-- Product of two morphisms in a `LexCat`. -/
abbrev prodMap (C : LexCat) {X₁ X₂ Y₁ Y₂ : C.toCat.Obj}
    (f : C.toCat.Hom X₁ X₂) (g : C.toCat.Hom Y₁ Y₂) :
    C.toCat.Hom (binProd C X₁ Y₁) (binProd C X₂ Y₂) :=
  prodPair C (C.toCat.comp (prodProj1 C X₁ Y₁) f) (C.toCat.comp (prodProj2 C X₁ Y₁) g)

/-- A finite-limit-preserving (lex) functor between `LexCat`s, preserving terminal objects
    and pullbacks via universal properties. -/
structure LexFunctor (C D : LexCat) : Type where
  obj : C.toCat.Obj → D.toCat.Obj
  map : {A B : C.toCat.Obj} → C.toCat.Hom A B → D.toCat.Hom (obj A) (obj B)
  map_id : ∀ A, map (C.toCat.id A) = D.toCat.id (obj A)
  map_comp : ∀ {A B E : C.toCat.Obj} (f : C.toCat.Hom A B) (g : C.toCat.Hom B E),
    map (C.toCat.comp f g) = D.toCat.comp (map f) (map g)
  presTerm : CatIso D.toCat (obj C.term) D.term
  presPbLift : ∀ {X Y Z : C.toCat.Obj} (f : C.toCat.Hom X Z) (g : C.toCat.Hom Y Z)
    {W : D.toCat.Obj} (p : D.toCat.Hom W (obj X)) (q : D.toCat.Hom W (obj Y)),
    D.toCat.comp p (map f) = D.toCat.comp q (map g) →
    D.toCat.Hom W (obj (C.pb f g))
  presPbLift_proj1 : ∀ {X Y Z : C.toCat.Obj} (f : C.toCat.Hom X Z) (g : C.toCat.Hom Y Z)
    {W : D.toCat.Obj} (p : D.toCat.Hom W (obj X)) (q : D.toCat.Hom W (obj Y))
    (h : D.toCat.comp p (map f) = D.toCat.comp q (map g)),
    D.toCat.comp (presPbLift f g p q h) (map (C.pbProj1 f g)) = p
  presPbLift_proj2 : ∀ {X Y Z : C.toCat.Obj} (f : C.toCat.Hom X Z) (g : C.toCat.Hom Y Z)
    {W : D.toCat.Obj} (p : D.toCat.Hom W (obj X)) (q : D.toCat.Hom W (obj Y))
    (h : D.toCat.comp p (map f) = D.toCat.comp q (map g)),
    D.toCat.comp (presPbLift f g p q h) (map (C.pbProj2 f g)) = q
  presPbLift_unique : ∀ {X Y Z : C.toCat.Obj} (f : C.toCat.Hom X Z) (g : C.toCat.Hom Y Z)
    {W : D.toCat.Obj} (u v : D.toCat.Hom W (obj (C.pb f g))),
    D.toCat.comp u (map (C.pbProj1 f g)) = D.toCat.comp v (map (C.pbProj1 f g)) →
    D.toCat.comp u (map (C.pbProj2 f g)) = D.toCat.comp v (map (C.pbProj2 f g)) →
    u = v

/-- An internal abelian group object in a `LexCat` (Beck module when taken in a slice). -/
structure AbGroupObj (C : LexCat) : Type where
  carrier : C.toCat.Obj
  zero : C.toCat.Hom C.term carrier
  add : C.toCat.Hom (binProd C carrier carrier) carrier
  inv : C.toCat.Hom carrier carrier
  add_assoc :
    C.toCat.comp
      (prodPair C
        (C.toCat.comp (prodProj1 C (binProd C carrier carrier) carrier) add)
        (prodProj2 C (binProd C carrier carrier) carrier))
      add =
    C.toCat.comp
      (prodPair C
        (C.toCat.comp (prodProj1 C (binProd C carrier carrier) carrier) (prodProj1 C carrier carrier))
        (C.toCat.comp
          (prodPair C
            (C.toCat.comp (prodProj1 C (binProd C carrier carrier) carrier) (prodProj2 C carrier carrier))
            (prodProj2 C (binProd C carrier carrier) carrier))
          add))
      add
  add_zero_left :
    C.toCat.comp (prodPair C (C.toCat.comp (C.toTerm carrier) zero) (C.toCat.id carrier)) add =
      C.toCat.id carrier
  add_zero_right :
    C.toCat.comp (prodPair C (C.toCat.id carrier) (C.toCat.comp (C.toTerm carrier) zero)) add =
      C.toCat.id carrier
  add_inv_left :
    C.toCat.comp (prodPair C inv (C.toCat.id carrier)) add =
      C.toCat.comp (C.toTerm carrier) zero
  add_comm :
    C.toCat.comp (prodPair C (prodProj2 C carrier carrier) (prodProj1 C carrier carrier)) add = add

/-- A homomorphism of internal abelian group objects in a `LexCat`. -/
structure AbGroupHom {C : LexCat} (G H : AbGroupObj C) : Type where
  hom : C.toCat.Hom G.carrier H.carrier
  map_zero : C.toCat.comp G.zero hom = H.zero
  map_add : C.toCat.comp G.add hom = C.toCat.comp (prodMap C hom hom) H.add
  map_inv : C.toCat.comp G.inv hom = C.toCat.comp hom H.inv

/-- An isomorphism of internal abelian group objects in a `LexCat`. -/
structure AbGroupIso {C : LexCat} (G H : AbGroupObj C) : Type where
  toHom : AbGroupHom G H
  invHom : AbGroupHom H G
  left_inv : C.toCat.comp toHom.hom invHom.hom = C.toCat.id G.carrier
  right_inv : C.toCat.comp invHom.hom toHom.hom = C.toCat.id H.carrier

/-- The canonical zero (trivial) internal abelian group object in any `LexCat`. -/
def ZeroAbGroup (C : LexCat) : AbGroupObj C where
  carrier := C.term
  zero := C.toCat.id C.term
  add := C.toTerm (binProd C C.term C.term)
  inv := C.toCat.id C.term
  add_assoc := C.toTerm_unique _ _
  add_zero_left := C.toTerm_unique _ _
  add_zero_right := C.toTerm_unique _ _
  add_inv_left := C.toTerm_unique _ _
  add_comm := C.toTerm_unique _ _

/-- Objects of the slice category `C_{/B}`. -/
structure SliceObj (C : Cat) (B : C.Obj) : Type where
  dom : C.Obj
  proj : C.Hom dom B

/-- Morphisms of the slice category `C_{/B}`. -/
structure SliceHom {C : Cat} {B : C.Obj} (X Y : SliceObj C B) : Type where
  hom : C.Hom X.dom Y.dom
  comm : C.comp hom Y.proj = X.proj

/-- The slice category `C_{/B}` of any 1-category `C`. -/
abbrev sliceCat (C : Cat) (B : C.Obj) : Cat where
  Obj := SliceObj C B
  Hom := SliceHom
  id X := ⟨C.id X.dom, C.id_left X.proj⟩
  comp f g := ⟨C.comp f.hom g.hom, by rw [C.comp_assoc, g.comm, f.comm]⟩
  id_left f := by cases f; dsimp only; congr 1; exact C.id_left _
  id_right f := by cases f; dsimp only; congr 1; exact C.id_right _
  comp_assoc f g h := by cases f; cases g; cases h; dsimp only; congr 1; exact C.comp_assoc _ _ _

/-- The slice category `C_{/B}` of any `LexCat` is canonically a `LexCat`. -/
def sliceLexCat (C : LexCat) (B : C.toCat.Obj) : LexCat where
  toCat := sliceCat C.toCat B
  term := ⟨B, C.toCat.id B⟩
  toTerm X := ⟨X.proj, C.toCat.id_right X.proj⟩
  toTerm_unique f g := by
    cases f with
    | mk fh fc =>
      cases g with
      | mk gh gc =>
        dsimp only at fc gc
        rw [C.toCat.id_right] at fc gc
        have h : fh = gh := fc.trans gc.symm
        subst h
        rfl
  pb {X Y Z} f g := ⟨C.pb f.hom g.hom, C.toCat.comp (C.pbProj1 f.hom g.hom) X.proj⟩
  pbProj1 {X Y Z} f g := ⟨C.pbProj1 f.hom g.hom, rfl⟩
  pbProj2 {X Y Z} f g := ⟨C.pbProj2 f.hom g.hom, by
    rw [← f.comm, ← g.comm, ← C.toCat.comp_assoc, ← C.toCat.comp_assoc, C.pbComm]⟩
  pbComm {X Y Z} f g := by
    dsimp only [sliceCat]
    congr 1
    exact C.pbComm f.hom g.hom
  pbLift {X Y Z W} f g p q h :=
    ⟨C.pbLift f.hom g.hom p.hom q.hom (congrArg SliceHom.hom h), by
      rw [← C.toCat.comp_assoc, C.pbLift_proj1 f.hom g.hom p.hom q.hom _, p.comm]⟩
  pbLift_proj1 {X Y Z W} f g p q h := by
    cases p
    dsimp only [sliceCat]
    congr 1
    exact C.pbLift_proj1 f.hom g.hom _ _ _
  pbLift_proj2 {X Y Z W} f g p q h := by
    cases q
    dsimp only [sliceCat]
    congr 1
    exact C.pbLift_proj2 f.hom g.hom _ _ _
  pbLift_unique {X Y Z W} f g u v h1 h2 := by
    cases u with
    | mk uh uc =>
      cases v with
      | mk vh vc =>
        have h : uh = vh :=
          C.pbLift_unique f.hom g.hom uh vh (congrArg SliceHom.hom h1) (congrArg SliceHom.hom h2)
        subst h
        rfl

/-- The slice category `G_{/M}` of any `Groupoid` is canonically a `LexCat`. -/
def groupoidSliceLexCat (G : Groupoid) (M : G.toCat.Obj) : LexCat where
  toCat := sliceCat G.toCat M
  term := ⟨M, G.toCat.id M⟩
  toTerm X := ⟨X.proj, G.toCat.id_right X.proj⟩
  toTerm_unique f g := by
    cases f with
    | mk fh fc =>
      cases g with
      | mk gh gc =>
        dsimp only at fc gc
        rw [G.toCat.id_right] at fc gc
        have h : fh = gh := fc.trans gc.symm
        subst h
        rfl
  pb {X Y Z} _ _ := X
  pbProj1 {X Y Z} _ _ := ⟨G.toCat.id X.dom, G.toCat.id_left X.proj⟩
  pbProj2 {X Y Z} f g := ⟨G.toCat.comp f.hom (G.inv g.hom), by
    rw [← g.comm, G.toCat.comp_assoc, ← G.toCat.comp_assoc (G.inv g.hom), G.comp_inv_left, G.toCat.id_left, f.comm]⟩
  pbComm {X Y Z} f g := by
    dsimp only [sliceCat]
    congr 1
    rw [G.toCat.id_left, G.toCat.comp_assoc, G.comp_inv_left, G.toCat.id_right]
  pbLift {X Y Z W} _ _ p _ _ := p
  pbLift_proj1 {X Y Z W} _ _ p _ _ := by
    cases p
    dsimp only [sliceCat]
    congr 1
    exact G.toCat.id_right _
  pbLift_proj2 {X Y Z W} f g p q h := by
    cases q with
    | mk qh qc =>
      dsimp only [sliceCat]
      congr 1
      have h' : G.toCat.comp p.hom f.hom = G.toCat.comp qh g.hom := congrArg SliceHom.hom h
      rw [← G.toCat.comp_assoc, h', G.toCat.comp_assoc, G.comp_inv_right, G.toCat.id_right]
  pbLift_unique {X Y Z W} _ _ u v h1 _ := by
    cases u with
    | mk uh uc =>
      cases v with
      | mk vh vc =>
        have h1' : G.toCat.comp uh (G.toCat.id _) = G.toCat.comp vh (G.toCat.id _) :=
          congrArg SliceHom.hom h1
        rw [G.toCat.id_right, G.toCat.id_right] at h1'
        subst h1'
        rfl

/-- Fiber of the internal (Beck) tangent bundle `T C -> C` over `B`. -/
def BeckTangentFiber (C : LexCat) (B : C.toCat.Obj) : Type :=
  AbGroupObj (sliceLexCat C B)

/-- Main theorem for `mo-432572`:
    1. **Functoriality of the Internal Tangent Bundle `T C -> C`**:
       (a) Every `LexFunctor F : C -> D` (in particular, any `X`-point `M : B -> X`) induces
       a fiberwise evaluation map `Φ : BeckTangentFiber C B -> BeckTangentFiber D (F.obj B)`
       with exact carrier `⟨F.obj E.carrier.dom, F.map E.carrier.proj⟩`, preserving
       `AbGroupIso` and sending `ZeroAbGroup` to an isomorphic zero object.
       (b) Every base morphism `f : A -> B` in a `LexCat` `C` induces a base-change pullback
       map `Ψ : BeckTangentFiber C B -> BeckTangentFiber C A` with exact carrier
       `⟨C.pb E.carrier.proj f, C.pbProj2 E.carrier.proj f⟩`, preserving `AbGroupIso` and
       sending `ZeroAbGroup` to an isomorphic zero object.
    2. **Groupoid Slice-Collapse Theorem for `B(T T) -> B T`**:
       For any `Groupoid` `G` (modeling a groupoid of `X`-points such as `G`-torsors) and
       any object `M : G.toCat.Obj`, every internal abelian group object in
       `groupoidSliceLexCat G M` is isomorphic to `ZeroAbGroup (groupoidSliceLexCat G M)`.
    3. **Concrete Classifying-Topos Separation (`B Z_2`)**:
       There exist a `LexCat` `B` (realized by `Z_2`-sets) and a non-discrete `Groupoid` `G`
       (realized by `Z_2`-torsors, with a non-identity automorphism) such that every dual
       tangent object in `AbGroupObj (groupoidSliceLexCat G M)` collapses to `ZeroAbGroup`,
       while `BeckTangentFiber B B.term` contains a non-trivial object (carrying a
       non-identity endomorphism) not isomorphic to `ZeroAbGroup`.
    4. **Non-Collapse Contrast on the Object Classifier (`Set`)**:
       There exists a non-groupoid `LexCat` `P` (having a non-invertible morphism, realized
       by `Set`) whose tangent fiber over `P.term` contains a non-trivial internal abelian
       group object not isomorphic to `ZeroAbGroup`. -/
theorem main :
    -- (1a) Lex-functor pushforward / point evaluation on internal tangent fibers
    (∀ (C D : LexCat) (F : LexFunctor C D) (B : C.toCat.Obj),
      ∃ Φ : BeckTangentFiber C B → BeckTangentFiber D (F.obj B),
        (∀ E : BeckTangentFiber C B,
          (Φ E).carrier = ⟨F.obj E.carrier.dom, F.map E.carrier.proj⟩) ∧
        Nonempty (AbGroupIso (Φ (ZeroAbGroup (sliceLexCat C B)))
                             (ZeroAbGroup (sliceLexCat D (F.obj B)))) ∧
        ∀ E₁ E₂ : BeckTangentFiber C B,
          Nonempty (AbGroupIso E₁ E₂) → Nonempty (AbGroupIso (Φ E₁) (Φ E₂))) ∧
    -- (1b) Base-change fibration functoriality of T C -> C
    (∀ (C : LexCat) (A B : C.toCat.Obj) (f : C.toCat.Hom A B),
      ∃ Ψ : BeckTangentFiber C B → BeckTangentFiber C A,
        (∀ E : BeckTangentFiber C B,
          (Ψ E).carrier = ⟨C.pb E.carrier.proj f, C.pbProj2 E.carrier.proj f⟩) ∧
        Nonempty (AbGroupIso (Ψ (ZeroAbGroup (sliceLexCat C B)))
                             (ZeroAbGroup (sliceLexCat C A))) ∧
        ∀ E₁ E₂ : BeckTangentFiber C B,
          Nonempty (AbGroupIso E₁ E₂) → Nonempty (AbGroupIso (Ψ E₁) (Ψ E₂))) ∧
    -- (2) Groupoid slice-collapse theorem for dual tangent fibers over groupoid points
    (∀ (G : Groupoid) (M : G.toCat.Obj) (E : AbGroupObj (groupoidSliceLexCat G M)),
      Nonempty (AbGroupIso E (ZeroAbGroup (groupoidSliceLexCat G M)))) ∧
    -- (3) Concrete classifying-topos separation (Z_2-sets vs. Z_2-torsor groupoid)
    (∃ (B : LexCat) (G : Groupoid),
      (∃ (M : G.toCat.Obj) (α : G.toCat.Hom M M), α ≠ G.toCat.id M) ∧
      (∀ (M : G.toCat.Obj) (E : AbGroupObj (groupoidSliceLexCat G M)),
        Nonempty (AbGroupIso E (ZeroAbGroup (groupoidSliceLexCat G M)))) ∧
      (∃ E : BeckTangentFiber B B.term,
        (∃ σ : B.toCat.Hom E.carrier.dom E.carrier.dom, σ ≠ B.toCat.id E.carrier.dom) ∧
        ¬ Nonempty (AbGroupIso E (ZeroAbGroup (sliceLexCat B B.term))))) ∧
    -- (4) Non-collapse contrast on a non-groupoid points category (Set)
    (∃ (P : LexCat),
      (∃ (X Y : P.toCat.Obj) (h : P.toCat.Hom X Y),
        ¬ ∃ g : P.toCat.Hom Y X, P.toCat.comp h g = P.toCat.id X ∧ P.toCat.comp g h = P.toCat.id Y) ∧
      (∃ E : BeckTangentFiber P P.term,
        ¬ Nonempty (AbGroupIso E (ZeroAbGroup (sliceLexCat P P.term))))) := by
  sorry

end OMA.S_mo_432572
