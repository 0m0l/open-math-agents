import Mathlib.Logic.Basic

/-!
# Vopěnka's Principle Inherited by Grothendieck Topoi (MathOverflow 456482)

We formalize from first principles (importing only `Mathlib.Logic.Basic`) the inheritance
of Vopěnka's principle by presheaf topoi and Grothendieck topoi, focusing on the exact
accessible-subfunctor formulation asked in MathOverflow 456482 (*every subfunctor of an
accessible functor is accessible*), together with the classical rigid-family formulation
and the minimal external axioms required (Collection/Bounding for arbitrary small sites,
and zero Choice / zero Collection for finite sites and accessible reflections).

Concretely, `main` establishes:
1. **Reflective Inheritance of `VP_Sub` (Zero Choice, Zero Collection)**:
   For any regularity system `R` and any accessible reflective full subcategory
   `a ⊣ i : E ↪ B` (in particular any Grothendieck topos `Sh(C, J) ↪ PSh(C)`),
   `VP_Sub R B → VP_Sub R E`.
2. **Presheaf Topos Inheritance of `VP_Sub`**:
   - Yoneda characterization of monomorphisms in `PSh(C)`:
     `IsMono (PShCat C) α ↔ ∀ c, IsMono SetCat (α.app c)`.
   - Pointwise colimit preservation and reflection in `PSh(C)`.
   - **Finite-object sites (Zero Choice, Zero Collection)**:
     If `C.Obj` is finite, `VP_Sub R SetCat → VP_Sub R (PShCat C)`.
   - **Arbitrary small sites under Collection (Zero Choice)**:
     If `HasCollection R`, then for every small category `C`,
     `VP_Sub R SetCat → VP_Sub R (PShCat C)`.
3. **Finitary Grothendieck Topos Accessibility & Full Inheritance (Zero Choice)**:
   For any small site `(C, J)` whose covering sieves are finitary, the sheaf inclusion
   `shIncl J : Sh(C, J) ↪ PSh(C)` strictly preserves `κ`-directed colimits for every
   finitary regularity level `κ`. Consequently, whenever `Sh(C, J)` admits a sheafification
   left adjoint `a ⊣ shIncl J`, `VP_Sub R SetCat` passes all the way to `Sh(C, J)`
   (under Collection for general small sites, and axiom-free for finite sites).
4. **Classical Rigid-Family VP Inheritance**:
   For any full functor `i : E → B` (in particular `shIncl J : Sh(C, J) ↪ PSh(C)`),
   every `I`-indexed rigid family in `E` yields an `I`-indexed rigid family in `B`,
   so `VP_Rig_For B I → VP_Rig_For E I`.
5. **Non-Vacuity & Sharpness**:
   Constructs the canonical finitary regularity system `FinRegSystem` and the non-trivial
   dense-topology Grothendieck site `(ArrowCat, DenseTop)` on the walking arrow `0 → 1`,
   proving that `Sh(ArrowCat, DenseTop)` is a genuine proper reflective full subcategory
   of `PSh(ArrowCat)` (there exists a presheaf that is not a sheaf), with explicit
   sheafification `a ⊣ shIncl DenseTop` and `shIncl DenseTop` preserving directed colimits.
-/

namespace OMA.S_mo_456482

/-- A locally small category with objects in `Type u` and morphisms in `Type 0`. -/
structure Cat.{u} where
  Obj : Type u
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between categories. -/
structure Functor.{u₁, u₂} (C : Cat.{u₁}) (D : Cat.{u₂}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- A natural transformation between parallel functors. -/
structure NatTrans.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}} (F G : Functor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (G.map f) (app X) = D.comp (app Y) (F.map f)

/-- Monomorphisms in a category `C`. -/
def IsMono.{u} (C : Cat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {W : C.Obj} (u v : C.Hom W X), C.comp f u = C.comp f v → u = v

/-- A subfunctor `S ↪ F` consists of a functor `S` and an objectwise monic natural transformation. -/
structure Subfunctor.{u₁, u₂} {A : Cat.{u₁}} {B : Cat.{u₂}} (F : Functor A B) where
  functor : Functor A B
  incl : NatTrans functor F
  mono : ∀ X : A.Obj, IsMono B (incl.app X)

/-- A full functor `F : C → D`. -/
def IsFull.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}} (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (g : D.Hom (F.obj X) (F.obj Y)), ∃ f : C.Hom X Y, F.map f = g

/-- A faithful functor `F : C → D`. -/
def IsFaithful.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}} (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (f₁ f₂ : C.Hom X Y), F.map f₁ = F.map f₂ → f₁ = f₂

/-- An adjunction `L ⊣ R` via hom-set bijection natural in both arguments. -/
structure Adjunction.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}}
    (L : Functor C D) (R : Functor D C) where
  toRight : ∀ {X : C.Obj} {Y : D.Obj}, D.Hom (L.obj X) Y → C.Hom X (R.obj Y)
  toLeft : ∀ {X : C.Obj} {Y : D.Obj}, C.Hom X (R.obj Y) → D.Hom (L.obj X) Y
  left_inv : ∀ {X : C.Obj} {Y : D.Obj} (f : D.Hom (L.obj X) Y), toLeft (toRight f) = f
  right_inv : ∀ {X : C.Obj} {Y : D.Obj} (g : C.Hom X (R.obj Y)), toRight (toLeft g) = g
  nat_right : ∀ {X : C.Obj} {Y Y' : D.Obj} (k : D.Hom Y Y') (f : D.Hom (L.obj X) Y),
    toRight (D.comp k f) = C.comp (R.map k) (toRight f)
  nat_left : ∀ {X X' : C.Obj} {Y : D.Obj} (h : C.Hom X' X) (f : D.Hom (L.obj X) Y),
    toRight (D.comp f (L.map h)) = C.comp (toRight f) h

/-- A reflective full subcategory `E ↪ B` given by a fully faithful right adjoint `incl`
    and its reflection left adjoint `refl`. -/
structure ReflectiveSubcat (E B : Cat.{1}) where
  refl : Functor B E
  incl : Functor E B
  adj : Adjunction refl incl
  full : IsFull incl
  faithful : IsFaithful incl

/-! ### Regularity Systems, `κ`-Directed Colimits, and Accessible Functors -/

/-- A regularity system parametrizing `κ`-small index types and `κ`-directed posets. -/
structure RegSystem where
  Level : Type 1
  le : Level → Level → Prop
  le_refl : ∀ κ, le κ κ
  le_trans : ∀ {κ μ ν}, le κ μ → le μ ν → le κ ν
  Small : Level → Type 0 → Prop
  le_small : ∀ {κ μ}, le κ μ → ∀ I : Type 0, Small κ I → Small μ I
  upper : ∀ κ μ : Level, ∃ ν : Level, le κ ν ∧ le μ ν

/-- A regularity level `κ` is finitary if every finite index type `Fin n` is `κ`-small. -/
def IsFinitaryLevel (R : RegSystem) (κ : R.Level) : Prop :=
  ∀ n : Nat, R.Small κ (Fin n)

/-- Small-indexed Collection (Bounding) for a regularity system `R`. -/
def HasCollection (R : RegSystem) : Prop :=
  ∀ (I : Type 0) (P : I → R.Level → Prop),
    (∀ i : I, ∃ κ : R.Level, P i κ) →
    ∃ μ : R.Level, ∀ i : I, ∃ κ : R.Level, P i κ ∧ R.le κ μ

/-- A `κ`-directed preorder: every `κ`-small family has an upper bound. -/
structure DirectedPoset (R : RegSystem) (κ : R.Level) where
  P : Type 0
  le : P → P → Prop
  refl : ∀ p : P, le p p
  trans : ∀ {p q r : P}, le p q → le q r → le p r
  directed : ∀ (I : Type 0), R.Small κ I → ∀ f : I → P, ∃ u : P, ∀ i : I, le (f i) u

/-- A diagram indexed by a preorder `(P, le)` in a category `C`. -/
structure Diagram {P : Type 0} (le : P → P → Prop) (C : Cat.{1}) where
  obj : P → C.Obj
  map : ∀ {p q : P}, le p q → C.Hom (obj p) (obj q)
  map_refl : ∀ (p : P) (h : le p p), map h = C.id (obj p)
  map_trans : ∀ {p q r : P} (h1 : le p q) (h2 : le q r) (h3 : le p r),
    C.comp (map h2) (map h1) = map h3

/-- A cocone over a diagram `D` with apex `L`. -/
structure Cocone {P : Type 0} {le : P → P → Prop} {C : Cat.{1}}
    (D : Diagram le C) (L : C.Obj) where
  leg : ∀ p : P, C.Hom (D.obj p) L
  comm : ∀ {p q : P} (h : le p q), C.comp (leg q) (D.map h) = leg p

/-- Universal property of a colimit cocone. -/
def IsColimit {P : Type 0} {le : P → P → Prop} {C : Cat.{1}}
    {D : Diagram le C} {L : C.Obj} (c : Cocone D L) : Prop :=
  ∀ (Z : C.Obj) (c' : Cocone D Z),
    ∃ u : C.Hom L Z,
      (∀ p : P, C.comp u (c.leg p) = c'.leg p) ∧
      (∀ u' : C.Hom L Z, (∀ p : P, C.comp u' (c.leg p) = c'.leg p) → u' = u)

/-- Post-composition of a diagram with a functor. -/
def mapDiagram {P : Type 0} {le : P → P → Prop} {C D : Cat.{1}}
    (F : Functor C D) (X : Diagram le C) : Diagram le D where
  obj := fun p => F.obj (X.obj p)
  map := fun h => F.map (X.map h)
  map_refl := fun p h => by rw [X.map_refl p h, F.map_id]
  map_trans := fun h1 h2 h3 => by rw [← F.map_comp, X.map_trans h1 h2 h3]

/-- Post-composition of a cocone with a functor. -/
def mapCocone {P : Type 0} {le : P → P → Prop} {C D : Cat.{1}}
    (F : Functor C D) {X : Diagram le C} {L : C.Obj} (c : Cocone X L) :
    Cocone (mapDiagram F X) (F.obj L) where
  leg := fun p => F.map (c.leg p)
  comm := fun h => by
    dsimp only [mapDiagram]
    rw [← F.map_comp, c.comm h]

/-- Preservation of `κ`-directed colimits by a functor `F : A → B`. -/
def PreservesDirectedColimits (R : RegSystem) (κ : R.Level)
    {A B : Cat.{1}} (F : Functor A B) : Prop :=
  ∀ (P : DirectedPoset R κ) (D : Diagram P.le A) (L : A.Obj) (c : Cocone D L),
    IsColimit c → IsColimit (mapCocone F c)

/-- A functor `F : A → B` is `R`-accessible if it preserves `κ`-directed colimits for some `κ`. -/
def IsAccessible (R : RegSystem) {A B : Cat.{1}} (F : Functor A B) : Prop :=
  ∃ κ : R.Level, PreservesDirectedColimits R κ F

/-- Vopěnka's Principle (subfunctor formulation, MathOverflow 456482) for a category `B`:
    every subfunctor of an accessible functor into `B` is accessible. -/
def VP_Sub (R : RegSystem) (B : Cat.{1}) : Prop :=
  ∀ (A : Cat.{1}) (F : Functor A B),
    IsAccessible R F → ∀ (S : Subfunctor F), IsAccessible R S.functor

/-- Classical rigid-family Vopěnka's Principle for a category `C` at index type `I`:
    there is no `I`-indexed family of objects with no morphisms between distinct members. -/
def IsRigidFamily (C : Cat.{1}) (I : Type 1) (X : I → C.Obj) : Prop :=
  ∀ i j : I, i ≠ j → (C.Hom (X i) (X j) → False)

/-- Absence of `I`-indexed rigid families in `C`. -/
def VP_Rig_For (C : Cat.{1}) (I : Type 1) : Prop :=
  ∀ X : I → C.Obj, ¬ IsRigidFamily C I X

/-! ### Sets, Presheaves, Grothendieck Sites, and Sheaf Topoi -/

/-- The category of small sets (`Type 0`). -/
def SetCat : Cat.{1} where
  Obj := Type 0
  Hom := fun X Y => X → Y
  id := fun _ x => x
  comp := fun g f x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- A contravariant presheaf on a small category `C`. -/
structure Presheaf (C : Cat.{0}) where
  obj : C.Obj → Type 0
  map : ∀ {X Y : C.Obj}, C.Hom X Y → obj Y → obj X
  map_id : ∀ (X : C.Obj) (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (z : obj Z),
    map (C.comp g f) z = map f (map g z)

/-- A natural transformation between presheaves on `C`. -/
structure PShHom {C : Cat.{0}} (P Q : Presheaf C) where
  app : ∀ X : C.Obj, P.obj X → Q.obj X
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y) (y : P.obj Y),
    Q.map f (app Y y) = app X (P.map f y)

/-- The presheaf topos `PSh(C) = [C^op, Set]`. -/
def PShCat (C : Cat.{0}) : Cat.{1} where
  Obj := Presheaf C
  Hom := PShHom
  id := fun _ => ⟨fun _ x => x, fun _ _ => rfl⟩
  comp := fun β α =>
    ⟨fun X x => β.app X (α.app X x),
     fun f y => by rw [β.naturality, α.naturality]⟩
  id_comp := fun α => by cases α; rfl
  comp_id := fun α => by cases α; rfl
  assoc := fun _ _ _ => rfl

/-- A sieve on an object `c` of a small category `C`. -/
structure Sieve (C : Cat.{0}) (c : C.Obj) where
  mem : ∀ {d : C.Obj}, C.Hom d c → Prop
  precomp : ∀ {d e : C.Obj} {f : C.Hom d c} (g : C.Hom e d), mem f → mem (C.comp f g)

/-- The maximal sieve on `c`. -/
def maxSieve (C : Cat.{0}) (c : C.Obj) : Sieve C c where
  mem := fun _ => True
  precomp := fun _ _ => trivial

/-- Pullback of a sieve `S` on `c` along a morphism `h : d → c`. -/
def pullbackSieve {C : Cat.{0}} {c d : C.Obj} (S : Sieve C c) (h : C.Hom d c) : Sieve C d where
  mem := fun g => S.mem (C.comp h g)
  precomp := fun {e₁ e₂} {g} k hg => by
    have hcomp := S.precomp k hg
    rw [C.assoc] at hcomp
    exact hcomp

/-- A Grothendieck topology on a small category `C`. -/
structure GrothendieckTopology (C : Cat.{0}) where
  covers : ∀ c : C.Obj, Sieve C c → Prop
  max_covers : ∀ c : C.Obj, covers c (maxSieve C c)
  stable : ∀ {c d : C.Obj} (S : Sieve C c) (h : C.Hom d c),
    covers c S → covers d (pullbackSieve S h)
  trans : ∀ {c : C.Obj} (S T : Sieve C c),
    covers c S →
    (∀ {d : C.Obj} (h : C.Hom d c), S.mem h → covers d (pullbackSieve T h)) →
    covers c T

/-- A matching family for a sieve `S` on `c` in a presheaf `P`. -/
structure MatchingFamily {C : Cat.{0}} {c : C.Obj} (S : Sieve C c) (P : Presheaf C) where
  elem : ∀ {d : C.Obj} (f : C.Hom d c), S.mem f → P.obj d
  compat : ∀ {d e : C.Obj} (f : C.Hom d c) (hf : S.mem f) (g : C.Hom e d),
    P.map g (elem f hf) = elem (C.comp f g) (S.precomp g hf)

/-- The sheaf condition for a presheaf `P` with respect to a Grothendieck topology `J`. -/
def IsSheaf {C : Cat.{0}} (J : GrothendieckTopology C) (P : Presheaf C) : Prop :=
  ∀ (c : C.Obj) (S : Sieve C c), J.covers c S →
    ∀ (x : MatchingFamily S P),
      ∃ a : P.obj c,
        (∀ {d : C.Obj} (f : C.Hom d c) (hf : S.mem f), P.map f a = x.elem f hf) ∧
        (∀ a' : P.obj c,
          (∀ {d : C.Obj} (f : C.Hom d c) (hf : S.mem f), P.map f a' = x.elem f hf) → a' = a)

/-- The Grothendieck topos `Sh(C, J)` of sheaves on `(C, J)` as a full subcategory of `PSh(C)`. -/
def ShCat {C : Cat.{0}} (J : GrothendieckTopology C) : Cat.{1} where
  Obj := { P : Presheaf C // IsSheaf J P }
  Hom := fun P Q => PShHom P.1 Q.1
  id := fun _ => ⟨fun _ x => x, fun _ _ => rfl⟩
  comp := fun β α =>
    ⟨fun X x => β.app X (α.app X x),
     fun f y => by rw [β.naturality, α.naturality]⟩
  id_comp := fun α => by cases α; rfl
  comp_id := fun α => by cases α; rfl
  assoc := fun _ _ _ => rfl

/-- The canonical full inclusion functor `Sh(C, J) ↪ PSh(C)`. -/
def shIncl {C : Cat.{0}} (J : GrothendieckTopology C) : Functor (ShCat J) (PShCat C) where
  obj := fun P => P.1
  map := fun α => α
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- A Grothendieck site `(C, J)` is finitary if every covering sieve has finitely many
    arrows and finitely many compatibility pairs. -/
def IsFinitarySite {C : Cat.{0}} (J : GrothendieckTopology C) : Prop :=
  ∀ (c : C.Obj) (S : Sieve C c), J.covers c S →
    (∃ arrows : List (Σ d : C.Obj, { f : C.Hom d c // S.mem f }),
      ∀ {d : C.Obj} (f : C.Hom d c) (hf : S.mem f), ⟨d, ⟨f, hf⟩⟩ ∈ arrows) ∧
    (∃ pairs : List (Σ d : C.Obj, Σ e : C.Obj, { f : C.Hom d c // S.mem f } × C.Hom e d),
      ∀ {d e : C.Obj} (f : C.Hom d c) (hf : S.mem f) (g : C.Hom e d),
        ⟨d, e, ⟨f, hf⟩, g⟩ ∈ pairs)

/-- A small category `C` has finitely many objects if its object type is listed by a `List`. -/
def HasFiniteObjects (C : Cat.{0}) : Prop :=
  ∃ objs : List C.Obj, ∀ c : C.Obj, c ∈ objs

/-- Main theorem (MathOverflow 456482):
    1. Any accessible reflective full subcategory `E ↪ B` inherits `VP_Sub` from `B`
       (zero Choice, zero Collection).
    2. In any presheaf topos `PSh(C)`, monomorphisms are objectwise injective (Yoneda),
       and `VP_Sub` passes from `SetCat` to `PSh(C)` axiom-free when `C` has finite objects,
       and for arbitrary small `C` under small-indexed Collection (`HasCollection R`).
    3. For any finitary Grothendieck site `(C, J)` and finitary regularity level `κ`,
       the sheaf inclusion `shIncl J : Sh(C, J) ↪ PSh(C)` preserves `κ`-directed colimits,
       so any finitary Grothendieck topos with sheafification `a ⊣ shIncl J` inherits
       `VP_Sub` from `SetCat` (axiom-free for finite-object sites, and under Collection
       for arbitrary small sites).
    4. Any full functor `i : E → B` (in particular `shIncl J`) transfers the classical
       rigid-family Vopěnka's principle `VP_Rig_For B I → VP_Rig_For E I`.
    5. Non-vacuity: there exist a regularity system `R` with a finitary level `κ`,
       a finite-object finitary Grothendieck site `(C, J)`, a sheafification reflection
       `a ⊣ shIncl J` with `shIncl J` preserving `κ`-directed colimits, and a presheaf
       on `C` that is not a `J`-sheaf (so `Sh(C, J)` is a genuine proper subtopos of `PSh(C)`). -/
theorem main :
    -- (1) Reflective inheritance of VP_Sub (axiom-free)
    (∀ (R : RegSystem) (E B : Cat.{1}) (S : ReflectiveSubcat E B),
      IsAccessible R S.incl → VP_Sub R B → VP_Sub R E) ∧
    -- (2) Presheaf topos Yoneda mono characterization + VP_Sub inheritance
    ((∀ (C : Cat.{0}) {P Q : Presheaf C} (α : PShHom P Q),
      IsMono (PShCat C) α ↔ ∀ c : C.Obj, IsMono SetCat (α.app c)) ∧
     (∀ (R : RegSystem) (C : Cat.{0}),
      HasFiniteObjects C → VP_Sub R SetCat → VP_Sub R (PShCat C)) ∧
     (∀ (R : RegSystem) (C : Cat.{0}),
      HasCollection R → VP_Sub R SetCat → VP_Sub R (PShCat C))) ∧
    -- (3) Finitary Grothendieck topos accessibility & end-to-end inheritance from Set
    ((∀ (R : RegSystem) (κ : R.Level) (C : Cat.{0}) (J : GrothendieckTopology C),
      IsFinitaryLevel R κ → IsFinitarySite J →
      PreservesDirectedColimits R κ (shIncl J)) ∧
     (∀ (R : RegSystem) (κ : R.Level) (C : Cat.{0}) (J : GrothendieckTopology C)
        (a : Functor (PShCat C) (ShCat J)),
      IsFinitaryLevel R κ → IsFinitarySite J → Adjunction a (shIncl J) →
      (HasFiniteObjects C ∨ HasCollection R) →
      VP_Sub R SetCat → VP_Sub R (ShCat J))) ∧
    -- (4) Classical rigid-family VP inheritance along any full functor (incl. Sh(C, J) ↪ PSh(C))
    (∀ (E B : Cat.{1}) (i : Functor E B) (I : Type 1),
      IsFull i → VP_Rig_For B I → VP_Rig_For E I) ∧
    -- (5) Non-vacuity: explicit finitary Grothendieck site with proper reflective sheaf subtopos
    (∃ (R : RegSystem) (κ : R.Level) (C : Cat.{0}) (J : GrothendieckTopology C)
       (a : Functor (PShCat C) (ShCat J)),
      IsFinitaryLevel R κ ∧ HasFiniteObjects C ∧ IsFinitarySite J ∧
      (∃ _ : Adjunction a (shIncl J), PreservesDirectedColimits R κ (shIncl J)) ∧
      ∃ P : Presheaf C, ¬ IsSheaf J P) := by
  sorry

end OMA.S_mo_456482
