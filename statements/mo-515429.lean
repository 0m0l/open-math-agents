import Mathlib.Algebra.Group.Defs

/-
Formalization of MathOverflow 515429:
"Is there an enriched Grothendieck construction for pseudofunctors valued in spectrally enriched categories"

We formalize the exact structural answer for enriched Grothendieck constructions over
monoidal categories V whose monoidal unit I is NOT terminal (such as Ab, Vect_k, or Sp),
contrasting with the semi-Cartesian setting of Beardsley-Wong:

1. General Enriched Grothendieck Equivalence without Terminal Unit (Vasilakopoulou /
   Moeller-Vasilakopoulou):
   For an arbitrary monoidal category V (no terminal-unit assumption) and any small
   category C, strict indexed V-categories F : C^op -> V-Cat correspond bijectively
   (up to canonical fibered isomorphism) to split C-graded V-fibrations over C:
   - unGrothV (grothV F) = F on the nose.
   - grothV (unGrothV E) ~= E as C-graded V-fibrations (preserving fiber objects,
     identities, and graded composition).

2. Total V-Category via Distributing Coproducts and Semi-Cartesian Upgrade
   (Recovery of Beardsley-Wong):
   When V has coproducts distributing over tensor:
   - The total V-category tot(F) with hom-objects Coprod_{f : c -> d} F(c)(x, F(f)(y))
     and the free V-category free(C) with hom-objects Coprod_{f : c -> d} I exist
     for arbitrary V (even when I is non-terminal).
   - Whenever the monoidal unit I IS terminal in V (IsTerminalUnit V), tot(F) admits
     a canonical projection V-functor tot(F) -> free(C) sending (c, x) |-> c.

3. Concrete Separation: Semi-Cartesian Set vs. Non-Terminal-Unit FinVect_{F_2}:
   - Set (setVBase) has a terminal monoidal unit.
   - FinVect_{F_2} (modeled by F_2-matrices on Fin n with matrix multiplication and
     Kronecker product) forms a monoidal category V with non-terminal unit I = F_2.
   - For the 1-object zero F_2-linear category Z (hom(*, *) = 0) and 1-object unit
     F_2-linear category U (hom(*, *) = 1), a C-graded V-fibration over unitSmallCat
     exists, yet NO V-functor exists from Z to U (exhibiting the exact obstruction
     that prevents Beardsley-Wong from applying when I is non-terminal).
-/

namespace OMA.S_mo_515429

/-! ### Basic Equivalences, Small Categories, and Enriching Monoidal Categories -/

/-- A bijection between types. -/
structure TypeEquiv (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- A small ordinary category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ c, Hom c c
  comp : ∀ {a b c}, Hom b c → Hom a b → Hom a c
  id_comp : ∀ {a b} (f : Hom a b), comp (id b) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id a) = f
  comp_assoc : ∀ {a b c d} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp (comp h g) f = comp h (comp g f)

/-- The terminal 1-object small category. -/
def unitSmallCat : SmallCat where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- An enriching locally small monoidal category `V` (without assuming `unit` is terminal). -/
structure VBase where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  unit : Obj
  tensor : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂}, Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensor X₁ X₂) (tensor Y₁ Y₂)
  tensor_id : ∀ X Y, tensorHom (id X) (id Y) = id (tensor X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂}
    (g₁ : Hom Y₁ Z₁) (f₁ : Hom X₁ Y₁) (g₂ : Hom Y₂ Z₂) (f₂ : Hom X₂ Y₂),
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  lunit : ∀ X, Hom (tensor unit X) X
  runit : ∀ X, Hom (tensor X unit) X
  runitInv : ∀ X, Hom X (tensor X unit)
  runit_inv_hom : ∀ X, comp (runit X) (runitInv X) = id X
  runit_hom_inv : ∀ X, comp (runitInv X) (runit X) = id (tensor X unit)
  assoc : ∀ X Y Z, Hom (tensor (tensor X Y) Z) (tensor X (tensor Y Z))
  assocInv : ∀ X Y Z, Hom (tensor X (tensor Y Z)) (tensor (tensor X Y) Z)
  assoc_inv_hom : ∀ X Y Z, comp (assoc X Y Z) (assocInv X Y Z) = id (tensor X (tensor Y Z))
  assoc_hom_inv : ∀ X Y Z, comp (assocInv X Y Z) (assoc X Y Z) = id (tensor (tensor X Y) Z)
  lunit_nat : ∀ {X Y} (f : Hom X Y), comp f (lunit X) = comp (lunit Y) (tensorHom (id unit) f)
  runit_nat : ∀ {X Y} (f : Hom X Y), comp f (runit X) = comp (runit Y) (tensorHom f (id unit))
  assoc_nat : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃} (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂) (f₃ : Hom X₃ Y₃),
    comp (tensorHom f₁ (tensorHom f₂ f₃)) (assoc X₁ X₂ X₃) =
      comp (assoc Y₁ Y₂ Y₃) (tensorHom (tensorHom f₁ f₂) f₃)
  lunit_unit : lunit unit = runit unit
  triangle : ∀ X Y,
    comp (tensorHom (id X) (lunit Y)) (assoc X unit Y) = tensorHom (runit X) (id Y)
  runit_tensor : ∀ X Y,
    comp (tensorHom (id X) (runit Y)) (assoc X Y unit) = runit (tensor X Y)

/-- Isomorphism in `V`. -/
structure VIso (V : VBase) (X Y : V.Obj) where
  hom : V.Hom X Y
  inv : V.Hom Y X
  inv_hom : V.comp inv hom = V.id X
  hom_inv : V.comp hom inv = V.id Y

/-- Semi-Cartesian condition: the monoidal unit `V.unit` is terminal in `V`. -/
def IsTerminalUnit (V : VBase) : Prop :=
  ∀ X : V.Obj, Nonempty (V.Hom X V.unit) ∧ ∀ t₁ t₂ : V.Hom X V.unit, t₁ = t₂

/-- Monoidal category `V` equipped with indexed coproducts distributing over `tensor`. -/
structure VBaseWithCoprod extends VBase where
  coprod : ∀ (ι : Type), (ι → Obj) → Obj
  inj : ∀ {ι : Type} {X : ι → Obj} (i : ι), Hom (X i) (coprod ι X)
  desc : ∀ {ι : Type} {X : ι → Obj} {Z : Obj}, (∀ i, Hom (X i) Z) → Hom (coprod ι X) Z
  desc_inj : ∀ {ι : Type} {X : ι → Obj} {Z : Obj} (f : ∀ i, Hom (X i) Z) (i : ι),
    comp (desc f) (inj i) = f i
  desc_uniq : ∀ {ι : Type} {X : ι → Obj} {Z : Obj} (h₁ h₂ : Hom (coprod ι X) Z),
    (∀ i, comp h₁ (inj i) = comp h₂ (inj i)) → h₁ = h₂
  tensorDesc : ∀ {ι κ : Type} {X : ι → Obj} {Y : κ → Obj} {Z : Obj},
    (∀ i j, Hom (tensor (X i) (Y j)) Z) → Hom (tensor (coprod ι X) (coprod κ Y)) Z
  tensorDesc_inj : ∀ {ι κ : Type} {X : ι → Obj} {Y : κ → Obj} {Z : Obj}
    (f : ∀ i j, Hom (tensor (X i) (Y j)) Z) (i : ι) (j : κ),
    comp (tensorDesc f) (tensorHom (inj i) (inj j)) = f i j
  tensorDesc_uniq : ∀ {ι κ : Type} {X : ι → Obj} {Y : κ → Obj} {Z : Obj}
    (h₁ h₂ : Hom (tensor (coprod ι X) (coprod κ Y)) Z),
    (∀ i j, comp h₁ (tensorHom (inj i) (inj j)) = comp h₂ (tensorHom (inj i) (inj j))) → h₁ = h₂
  tensorLeft_uniq : ∀ {A : Obj} {κ : Type} {Y : κ → Obj} {Z : Obj}
    (h₁ h₂ : Hom (tensor A (coprod κ Y)) Z),
    (∀ j, comp h₁ (tensorHom (id A) (inj j)) = comp h₂ (tensorHom (id A) (inj j))) → h₁ = h₂
  tensorRight_uniq : ∀ {ι : Type} {X : ι → Obj} {B : Obj} {Z : Obj}
    (h₁ h₂ : Hom (tensor (coprod ι X) B) Z),
    (∀ i, comp h₁ (tensorHom (inj i) (id B)) = comp h₂ (tensorHom (inj i) (id B))) → h₁ = h₂
  tensor3_uniq : ∀ {ι κ μ : Type} {X : ι → Obj} {Y : κ → Obj} {W : μ → Obj} {Z : Obj}
    (h₁ h₂ : Hom (tensor (tensor (coprod ι X) (coprod κ Y)) (coprod μ W)) Z),
    (∀ i j k,
      comp h₁ (tensorHom (tensorHom (inj i) (inj j)) (inj k)) =
      comp h₂ (tensorHom (tensorHom (inj i) (inj j)) (inj k))) → h₁ = h₂

/-! ### V-Enriched Categories, V-Functors, Indexed V-Categories, and Graded V-Fibrations -/

/-- A `V`-enriched category. -/
structure VCat (V : VBase) where
  Ob : Type
  hom : Ob → Ob → V.Obj
  id : ∀ x, V.Hom V.unit (hom x x)
  comp : ∀ x y z, V.Hom (V.tensor (hom y z) (hom x y)) (hom x z)
  id_comp : ∀ x y, V.comp (comp x y y) (V.tensorHom (id y) (V.id (hom x y))) = V.lunit (hom x y)
  comp_id : ∀ x y, V.comp (comp x x y) (V.tensorHom (V.id (hom x y)) (id x)) = V.runit (hom x y)
  comp_assoc : ∀ w x y z,
    V.comp (V.comp (comp w y z) (V.tensorHom (V.id (hom y z)) (comp w x y)))
      (V.assoc (hom y z) (hom x y) (hom w x)) =
      V.comp (comp w x z) (V.tensorHom (comp x y z) (V.id (hom w x)))

/-- A `V`-enriched functor. -/
structure VFunctor {V : VBase} (E D : VCat V) where
  obj : E.Ob → D.Ob
  map : ∀ x y, V.Hom (E.hom x y) (D.hom (obj x) (obj y))
  map_id : ∀ x, V.comp (map x x) (E.id x) = D.id (obj x)
  map_comp : ∀ x y z,
    V.comp (map x z) (E.comp x y z) =
      V.comp (D.comp (obj x) (obj y) (obj z)) (V.tensorHom (map y z) (map x y))

/-- Identity `V`-functor. -/
def VFunctor.id {V : VBase} (E : VCat V) : VFunctor E E where
  obj x := x
  map x y := V.id (E.hom x y)
  map_id x := V.id_comp (E.id x)
  map_comp x y z := by rw [V.id_comp, V.tensor_id, V.comp_id]

/-- Composition of `V`-functors. -/
def VFunctor.comp {V : VBase} {E D K : VCat V}
    (G : VFunctor D K) (F : VFunctor E D) : VFunctor E K where
  obj x := G.obj (F.obj x)
  map x y := V.comp (G.map (F.obj x) (F.obj y)) (F.map x y)
  map_id x := by rw [V.comp_assoc, F.map_id, G.map_id]
  map_comp x y z := by
    rw [V.comp_assoc, F.map_comp, ← V.comp_assoc, G.map_comp, V.comp_assoc, ← V.tensor_comp]

/-- A strict `C`-indexed `V`-category `F : Cᵒᵖ → V-Cat`. -/
structure IndexedVCat (V : VBase) (C : SmallCat) where
  fiber : C.Obj → VCat V
  reindex : ∀ {c d : C.Obj}, C.Hom c d → VFunctor (fiber d) (fiber c)
  reindex_id : ∀ c, reindex (C.id c) = VFunctor.id (fiber c)
  reindex_comp : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b),
    reindex (C.comp g f) = VFunctor.comp (reindex f) (reindex g)

/-- A split `C`-graded `V`-fibration over `C` (works for arbitrary monoidal `V`,
    without requiring `V.unit` to be terminal). -/
structure GradedVFibration (V : VBase) (C : SmallCat) where
  FiberOb : C.Obj → Type
  hom : ∀ {c d : C.Obj}, C.Hom c d → FiberOb c → FiberOb d → V.Obj
  id : ∀ (c : C.Obj) (x : FiberOb c), V.Hom V.unit (hom (C.id c) x x)
  comp : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b)
    (x : FiberOb a) (y : FiberOb b) (z : FiberOb c),
    V.Hom (V.tensor (hom g y z) (hom f x y)) (hom (C.comp g f) x z)
  id_comp : ∀ {a b : C.Obj} (f : C.Hom a b) (x : FiberOb a) (y : FiberOb b),
    V.comp (comp (C.id b) f x y y) (V.tensorHom (id b y) (V.id (hom f x y))) =
      Eq.ndrec (motive := fun h => V.Hom (V.tensor V.unit (hom f x y)) (hom h x y))
        (V.lunit (hom f x y)) (C.id_comp f).symm
  comp_id : ∀ {a b : C.Obj} (f : C.Hom a b) (x : FiberOb a) (y : FiberOb b),
    V.comp (comp f (C.id a) x x y) (V.tensorHom (V.id (hom f x y)) (id a x)) =
      Eq.ndrec (motive := fun h => V.Hom (V.tensor (hom f x y) V.unit) (hom h x y))
        (V.runit (hom f x y)) (C.comp_id f).symm
  comp_assoc : ∀ {a b c d : C.Obj} (h : C.Hom c d) (g : C.Hom b c) (f : C.Hom a b)
    (w : FiberOb a) (x : FiberOb b) (y : FiberOb c) (z : FiberOb d),
    V.comp (V.comp (comp h (C.comp g f) w y z) (V.tensorHom (V.id (hom h y z)) (comp g f w x y)))
      (V.assoc (hom h y z) (hom g x y) (hom f w x)) =
      Eq.ndrec
        (motive := fun k =>
          V.Hom (V.tensor (V.tensor (hom h y z) (hom g x y)) (hom f w x)) (hom k w z))
        (V.comp (comp (C.comp h g) f w x z)
          (V.tensorHom (comp h g x y z) (V.id (hom f w x))))
        (C.comp_assoc h g f)
  /-- Split Cartesian reindexing on objects. -/
  pb : ∀ {c d : C.Obj}, C.Hom c d → FiberOb d → FiberOb c
  pb_id : ∀ (c : C.Obj) (x : FiberOb c), pb (C.id c) x = x
  pb_comp : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) (z : FiberOb c),
    pb (C.comp g f) z = pb f (pb g z)
  /-- Cartesian universal isomorphism `hom (C.id c) x (pb f y) ≃ hom f x y`. -/
  cartIso : ∀ {c d : C.Obj} (f : C.Hom c d) (x : FiberOb c) (y : FiberOb d),
    VIso V (hom (C.id c) x (pb f y)) (hom f x y)
  /-- Coherence of `cartIso` with fiberwise identities. -/
  cartIso_id : ∀ (c : C.Obj) (x y : FiberOb c),
    (cartIso (C.id c) x y).hom =
      Eq.ndrec (motive := fun z => V.Hom (hom (C.id c) x z) (hom (C.id c) x y))
        (V.id (hom (C.id c) x y)) (pb_id c y).symm
  /-- Coherence of `cartIso` with graded composition. -/
  cartIso_comp : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b)
    (x : FiberOb a) (y : FiberOb b) (z : FiberOb c),
    V.comp (comp g f x y z)
      (V.tensorHom (cartIso g y z).hom (cartIso f x y).hom) =
    V.comp (cartIso (C.comp g f) x z).hom
      (Eq.ndrec
        (motive := fun w =>
          V.Hom (V.tensor (hom (C.id b) y (pb g z)) (hom (C.id a) x (pb f y)))
            (hom (C.id a) x w))
        (V.comp
          (Eq.ndrec
            (motive := fun h =>
              V.Hom (V.tensor (hom (C.id a) (pb f y) (pb f (pb g z))) (hom (C.id a) x (pb f y)))
                (hom h x (pb f (pb g z))))
            (comp (C.id a) (C.id a) x (pb f y) (pb f (pb g z)))
            (C.id_comp (C.id a)))
          (V.tensorHom
            (V.comp (cartIso f (pb f y) (pb g z)).inv
              (V.comp (Eq.ndrec
                (motive := fun h =>
                  V.Hom (V.tensor (hom (C.id b) y (pb g z)) (hom f (pb f y) y))
                    (hom h (pb f y) (pb g z)))
                (comp (C.id b) f (pb f y) y (pb g z))
                (C.id_comp f))
                (V.comp
                  (V.tensorHom (V.id (hom (C.id b) y (pb g z)))
                    (V.comp (cartIso f (pb f y) y).hom (id a (pb f y))))
                  (V.runitInv (hom (C.id b) y (pb g z))))))
            (V.id (hom (C.id a) x (pb f y)))))
        (pb_comp g f z).symm)

/-- Strict isomorphism of `C`-graded `V`-fibrations preserving identities and composition. -/
structure GradedVFibIso {V : VBase} {C : SmallCat}
    (E₁ E₂ : GradedVFibration V C) where
  obEq : E₁.FiberOb = E₂.FiberOb
  homIso : ∀ {c d : C.Obj} (f : C.Hom c d) (x : E₁.FiberOb c) (y : E₁.FiberOb d),
    VIso V (E₁.hom f x y) (E₂.hom f (cast (congrFun obEq c) x) (cast (congrFun obEq d) y))
  homIso_id : ∀ (c : C.Obj) (x : E₁.FiberOb c),
    V.comp (homIso (C.id c) x x).hom (E₁.id c x) = E₂.id c (cast (congrFun obEq c) x)
  homIso_comp : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b)
    (x : E₁.FiberOb a) (y : E₁.FiberOb b) (z : E₁.FiberOb c),
    V.comp (E₂.comp g f (cast (congrFun obEq a) x) (cast (congrFun obEq b) y)
        (cast (congrFun obEq c) z))
      (V.tensorHom (homIso g y z).hom (homIso f x y).hom) =
      V.comp (homIso (C.comp g f) x z).hom (E₁.comp g f x y z)

/-! ### Concrete Enriching Categories `Set` and `FinVect_{F₂}` -/

/-- `Set` as a `VBaseWithCoprod` (with terminal unit `PUnit`). -/
def setVBase : VBaseWithCoprod where
  Obj := Type
  Hom X Y := X → Y
  id _ x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  unit := PUnit
  tensor X Y := X × Y
  tensorHom f g p := (f p.1, g p.2)
  tensor_id _ _ := rfl
  tensor_comp _ _ _ _ := rfl
  lunit _ p := p.2
  runit _ p := p.1
  runitInv _ x := (x, PUnit.unit)
  runit_inv_hom _ := rfl
  runit_hom_inv _ := rfl
  assoc _ _ _ p := (p.1.1, (p.1.2, p.2))
  assocInv _ _ _ p := ((p.1, p.2.1), p.2.2)
  assoc_inv_hom _ _ _ := rfl
  assoc_hom_inv _ _ _ := rfl
  lunit_nat _ := rfl
  runit_nat _ := rfl
  assoc_nat _ _ _ := rfl
  lunit_unit := rfl
  triangle _ _ := rfl
  runit_tensor _ _ := rfl
  coprod ι X := Σ i : ι, X i
  inj i x := ⟨i, x⟩
  desc f p := f p.1 p.2
  desc_inj _ _ := rfl
  desc_uniq _ _ h := funext (fun ⟨i, x⟩ => congrFun (h i) x)
  tensorDesc f p := f p.1.1 p.2.1 (p.1.2, p.2.2)
  tensorDesc_inj _ _ _ := rfl
  tensorDesc_uniq _ _ h := funext (fun ⟨⟨i, x⟩, ⟨j, y⟩⟩ => congrFun (h i j) (x, y))
  tensorLeft_uniq _ _ h := funext (fun ⟨a, ⟨j, y⟩⟩ => congrFun (h j) (a, y))
  tensorRight_uniq _ _ h := funext (fun ⟨⟨i, x⟩, b⟩ => congrFun (h i) (x, b))
  tensor3_uniq _ _ h := funext (fun ⟨⟨⟨i, x⟩, ⟨j, y⟩⟩, ⟨k, z⟩⟩ => congrFun (h i j k) ((x, y), z))

/-- `xor`-sum over `Fin n`. -/
def xorSum : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (f ⟨0, Nat.zero_lt_succ _⟩) (xorSum (fun i => f i.succ))

/-- Identity `n × n` matrix over `F₂`. -/
def f2IdMat (n : Nat) : Fin n → Fin n → Bool :=
  fun i j => decide (i = j)

/-- Multiplication of `F₂`-matrices. -/
def f2MatMul {n m k : Nat} (A : Fin m → Fin k → Bool) (B : Fin n → Fin m → Bool) :
    Fin n → Fin k → Bool :=
  fun i j => xorSum (fun r => B i r && A r j)

/-- Kronecker product of `F₂`-matrices. -/
def f2Kron {n₁ m₁ n₂ m₂ : Nat}
    (A : Fin n₁ → Fin m₁ → Bool) (B : Fin n₂ → Fin m₂ → Bool) :
    Fin (n₁ * n₂) → Fin (m₁ * m₂) → Bool :=
  fun i j =>
    if h₂ : n₂ = 0 then False.elim (by subst h₂; exact Nat.not_lt_zero _ i.isLt)
    else if hm₂ : m₂ = 0 then False.elim (by subst hm₂; exact Nat.not_lt_zero _ j.isLt)
    else
      have hn2 : 0 < n₂ := Nat.pos_of_ne_zero h₂
      have hm2 : 0 < m₂ := Nat.pos_of_ne_zero hm₂
      A ⟨i.val / n₂, Nat.div_lt_of_lt_mul (Nat.mul_comm n₁ n₂ ▸ i.isLt)⟩
        ⟨j.val / m₂, Nat.div_lt_of_lt_mul (Nat.mul_comm m₁ m₂ ▸ j.isLt)⟩ &&
      B ⟨i.val % n₂, Nat.mod_lt _ hn2⟩
        ⟨j.val % m₂, Nat.mod_lt _ hm2⟩

/-- Specification that a `VBase` models `FinVect_{F₂}` with `F₂`-matrices and Kronecker product. -/
def IsFinVectF2 (V : VBase) : Prop :=
  ∃ (hObj : V.Obj = ULift.{1} Nat)
    (hHom : ∀ n m : Nat,
      V.Hom (hObj.symm ▸ ULift.up n) (hObj.symm ▸ ULift.up m) = (Fin n → Fin m → Bool))
    (hTensor : ∀ n m : Nat,
      V.tensor (hObj.symm ▸ ULift.up n) (hObj.symm ▸ ULift.up m) = (hObj.symm ▸ ULift.up (n * m))),
    V.unit = (hObj.symm ▸ ULift.up (1 : Nat)) ∧
    (∀ n : Nat, cast (hHom n n) (V.id (hObj.symm ▸ ULift.up n)) = f2IdMat n) ∧
    (∀ {n m k : Nat} (A : V.Hom (hObj.symm ▸ ULift.up m) (hObj.symm ▸ ULift.up k))
      (B : V.Hom (hObj.symm ▸ ULift.up n) (hObj.symm ▸ ULift.up m)),
      cast (hHom n k) (V.comp A B) = f2MatMul (cast (hHom m k) A) (cast (hHom n m) B)) ∧
    (∀ {n₁ m₁ n₂ m₂ : Nat} (A : V.Hom (hObj.symm ▸ ULift.up n₁) (hObj.symm ▸ ULift.up m₁))
      (B : V.Hom (hObj.symm ▸ ULift.up n₂) (hObj.symm ▸ ULift.up m₂)),
      cast (hHom (n₁ * n₂) (m₁ * m₂))
        (Eq.ndrec (motive := fun x => V.Hom x (hObj.symm ▸ ULift.up (m₁ * m₂)))
          (Eq.ndrec (motive := fun y =>
              V.Hom (V.tensor (hObj.symm ▸ ULift.up n₁) (hObj.symm ▸ ULift.up n₂)) y)
            (V.tensorHom A B) (hTensor m₁ m₂))
          (hTensor n₁ n₂)) =
      f2Kron (cast (hHom n₁ m₁) A) (cast (hHom n₂ m₂) B))

theorem main :
    -- Part 1: Enriched Grothendieck equivalence for arbitrary monoidal V (no terminal unit needed)
    (∀ (V : VBase) (C : SmallCat),
      ∃ (grothV : IndexedVCat V C → GradedVFibration V C)
        (unGrothV : GradedVFibration V C → IndexedVCat V C),
        (∀ F : IndexedVCat V C, unGrothV (grothV F) = F) ∧
        (∀ E : GradedVFibration V C, Nonempty (GradedVFibIso (grothV (unGrothV E)) E))) ∧
    -- Part 2: Total V-category and free V-category exist for arbitrary VBaseWithCoprod,
    -- and upgrade to a Beardsley-Wong projection V-functor whenever V.unit is terminal
    (∀ (V : VBaseWithCoprod) (C : SmallCat) (F : IndexedVCat V.toVBase C),
      ∃ (tot free : VCat V.toVBase)
        (eTot : TypeEquiv tot.Ob (Σ c : C.Obj, (F.fiber c).Ob))
        (eFree : TypeEquiv free.Ob C.Obj),
        (∀ p q : tot.Ob,
          tot.hom p q = V.coprod (C.Hom (eTot.toFun p).1 (eTot.toFun q).1)
            (fun f => (F.fiber (eTot.toFun p).1).hom (eTot.toFun p).2
              ((F.reindex f).obj (eTot.toFun q).2))) ∧
        (∀ a b : free.Ob,
          free.hom a b = V.coprod (C.Hom (eFree.toFun a) (eFree.toFun b)) (fun _ => V.unit)) ∧
        (IsTerminalUnit V.toVBase →
          ∃ π : VFunctor tot free, ∀ p : tot.Ob, eFree.toFun (π.obj p) = (eTot.toFun p).1)) ∧
    -- Part 3: Concrete separation between semi-Cartesian Set and non-terminal-unit FinVect_{F₂}
    (IsTerminalUnit setVBase.toVBase ∧
      ∃ (V : VBase),
        IsFinVectF2 V ∧
        ¬ IsTerminalUnit V ∧
        ∃ (Z U : VCat V),
          Z.Ob = PUnit ∧ U.Ob = PUnit ∧
          (∀ x y, Z.hom x y ≠ V.unit) ∧
          (∀ x y, U.hom x y = V.unit) ∧
          Nonempty (GradedVFibration V unitSmallCat) ∧
          ¬ Nonempty (VFunctor Z U)) := by
  sorry

end OMA.S_mo_515429
