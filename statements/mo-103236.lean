import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 103236: Enriched Triangulated Categories

Formalization of enriched triangulated compatibility (May's TC1–TC2 axioms adapted from
monoidal triangulated categories to closed `V`-module / `V`-enriched triangulated categories):

- Preadditive categories (`AddCat`) and shift autoequivalences (`ShiftAddCat`);
- Closed `V`-module / `V`-enriched shift structures (`EnrichedShiftData V M`) carrying
  tensor action `⊙`, enriched hom `ehom`, cotensor `cotens`, two-variable adjunctions,
  and May's enriched TC1 shift isomorphisms `shiftLeft` and `shiftRight`;
- May's enriched TC2 anti-commutativity axiom (`SatisfiesEnrichedTC2`);
- Canonical Yoneda-derived shift isomorphisms for both enriched hom (`ehomShiftRight`,
  `ehomShiftLeft`) and cotensor (`cotensShiftRight`, `cotensShiftLeft`);
- Exact equivalence between enriched TC2 on the tensor action and anti-commutativity of
  the derived enriched-hom shift square (`EhomAntiComm`);
- Base-change / restriction of enriched triangulated structure along a shift-compatible
  additive adjunction `F ⊣ G` (`restrictEnriched`), preserving enriched TC2;
- Non-degenerate positive witness (`koszulEnriched` on `gradedZShiftCat`, with Koszul sign
  `(-1)^a` and `1 ≠ -1`) and negative witness (`naiveEnriched` without the Koszul sign,
  where enriched TC2 and enriched-hom anti-commutativity both fail).
-/

namespace OMA.S_mo_103236

/-! ### 1. Preadditive Categories and Shift Autoequivalences -/

/-- A preadditive (`ℤ`-linear) category with diagrammatic composition `comp f g = g ∘ f`. -/
structure AddCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  zero : ∀ (X Y : Obj), Hom X Y
  add : ∀ {X Y : Obj}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y : Obj}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y : Obj} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  zero_add : ∀ {X Y : Obj} (f : Hom X Y), add (zero X Y) f = f
  add_zero : ∀ {X Y : Obj} (f : Hom X Y), add f (zero X Y) = f
  add_comm : ∀ {X Y : Obj} (f g : Hom X Y), add f g = add g f
  neg_add : ∀ {X Y : Obj} (f : Hom X Y), add (neg f) f = zero X Y
  add_neg : ∀ {X Y : Obj} (f : Hom X Y), add f (neg f) = zero X Y
  comp_add : ∀ {X Y Z : Obj} (f : Hom X Y) (g₁ g₂ : Hom Y Z),
    comp f (add g₁ g₂) = add (comp f g₁) (comp f g₂)
  add_comp : ∀ {X Y Z : Obj} (f₁ f₂ : Hom X Y) (g : Hom Y Z),
    comp (add f₁ f₂) g = add (comp f₁ g) (comp f₂ g)
  comp_zero : ∀ {X Y Z : Obj} (f : Hom X Y), comp f (zero Y Z) = zero X Z
  zero_comp : ∀ {X Y Z : Obj} (g : Hom Y Z), comp (zero X Y) g = zero X Z

/-- An isomorphism in a preadditive category. -/
structure AddIso (C : AddCat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id X
  inv_hom : C.comp inv hom = C.id Y

/-- A preadditive category equipped with an additive shift autoequivalence `(Σ, Σ⁻¹)`. -/
structure ShiftAddCat extends AddCat where
  shiftObj : Obj → Obj
  unshiftObj : Obj → Obj
  shiftHom : ∀ {X Y : Obj}, Hom X Y → Hom (shiftObj X) (shiftObj Y)
  unshiftHom : ∀ {X Y : Obj}, Hom X Y → Hom (unshiftObj X) (unshiftObj Y)
  shift_id : ∀ X : Obj, shiftHom (id X) = id (shiftObj X)
  shift_comp : ∀ {X Y Z : Obj} (f : Hom X Y) (g : Hom Y Z),
    shiftHom (comp f g) = comp (shiftHom f) (shiftHom g)
  shift_add : ∀ {X Y : Obj} (f g : Hom X Y),
    shiftHom (add f g) = add (shiftHom f) (shiftHom g)
  unshift_id : ∀ X : Obj, unshiftHom (id X) = id (unshiftObj X)
  unshift_comp : ∀ {X Y Z : Obj} (f : Hom X Y) (g : Hom Y Z),
    unshiftHom (comp f g) = comp (unshiftHom f) (unshiftHom g)
  unshift_add : ∀ {X Y : Obj} (f g : Hom X Y),
    unshiftHom (add f g) = add (unshiftHom f) (unshiftHom g)
  shiftUnshift : ∀ X : Obj, AddIso toAddCat (shiftObj (unshiftObj X)) X
  unshiftShift : ∀ X : Obj, AddIso toAddCat (unshiftObj (shiftObj X)) X
  shiftUnshift_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (shiftHom (unshiftHom f)) (shiftUnshift Y).hom = comp (shiftUnshift X).hom f
  unshiftShift_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (unshiftHom (shiftHom f)) (unshiftShift Y).hom = comp (unshiftShift X).hom f
  triangle_shift : ∀ X : Obj,
    shiftHom (unshiftShift X).hom = (shiftUnshift (shiftObj X)).hom
  triangle_unshift : ∀ X : Obj,
    unshiftHom (shiftUnshift X).hom = (unshiftShift (unshiftObj X)).hom

/-! ### 2. Enriched / Closed Module Shift Structure & May's Enriched TC1–TC2 -/

/-- A closed `V`-module / `V`-enriched shift structure on `M` over `V`, carrying
    tensor `act`, enriched hom `ehom`, cotensor `cotens`, two-variable adjunctions,
    and May's enriched TC1 shift compatibility isomorphisms `shiftLeft` and `shiftRight`. -/
structure EnrichedShiftData (V M : ShiftAddCat) where
  actObj : V.Obj → M.Obj → M.Obj
  actHom : ∀ {v₁ v₂ : V.Obj} {m₁ m₂ : M.Obj},
    V.Hom v₁ v₂ → M.Hom m₁ m₂ → M.Hom (actObj v₁ m₁) (actObj v₂ m₂)
  act_id : ∀ (v : V.Obj) (m : M.Obj), actHom (V.id v) (M.id m) = M.id (actObj v m)
  act_comp : ∀ {v₁ v₂ v₃ : V.Obj} {m₁ m₂ m₃ : M.Obj}
    (fv : V.Hom v₁ v₂) (gv : V.Hom v₂ v₃) (fm : M.Hom m₁ m₂) (gm : M.Hom m₂ m₃),
    actHom (V.comp fv gv) (M.comp fm gm) = M.comp (actHom fv fm) (actHom gv gm)
  act_add_left : ∀ {v₁ v₂ : V.Obj} {m₁ m₂ : M.Obj}
    (fv₁ fv₂ : V.Hom v₁ v₂) (fm : M.Hom m₁ m₂),
    actHom (V.add fv₁ fv₂) fm = M.add (actHom fv₁ fm) (actHom fv₂ fm)
  act_add_right : ∀ {v₁ v₂ : V.Obj} {m₁ m₂ : M.Obj}
    (fv : V.Hom v₁ v₂) (fm₁ fm₂ : M.Hom m₁ m₂),
    actHom fv (M.add fm₁ fm₂) = M.add (actHom fv fm₁) (actHom fv fm₂)
  ehomObj : M.Obj → M.Obj → V.Obj
  ehomHom : ∀ {m₁ m₂ n₁ n₂ : M.Obj},
    M.Hom m₂ m₁ → M.Hom n₁ n₂ → V.Hom (ehomObj m₁ n₁) (ehomObj m₂ n₂)
  cotensObj : V.Obj → M.Obj → M.Obj
  cotensHom : ∀ {v₁ v₂ : V.Obj} {n₁ n₂ : M.Obj},
    V.Hom v₂ v₁ → M.Hom n₁ n₂ → M.Hom (cotensObj v₁ n₁) (cotensObj v₂ n₂)
  adjEhom : ∀ (v : V.Obj) (m n : M.Obj),
    M.Hom (actObj v m) n ≃ V.Hom v (ehomObj m n)
  adjEhom_nat : ∀ {v₁ v₂ : V.Obj} {m₁ m₂ n₁ n₂ : M.Obj}
    (fv : V.Hom v₂ v₁) (fm : M.Hom m₂ m₁) (fn : M.Hom n₁ n₂)
    (h : M.Hom (actObj v₁ m₁) n₁),
    adjEhom v₂ m₂ n₂ (M.comp (actHom fv fm) (M.comp h fn)) =
      V.comp fv (V.comp (adjEhom v₁ m₁ n₁ h) (ehomHom fm fn))
  adjEhom_add : ∀ {v : V.Obj} {m n : M.Obj} (h₁ h₂ : M.Hom (actObj v m) n),
    adjEhom v m n (M.add h₁ h₂) = V.add (adjEhom v m n h₁) (adjEhom v m n h₂)
  adjCotens : ∀ (v : V.Obj) (m n : M.Obj),
    M.Hom (actObj v m) n ≃ M.Hom m (cotensObj v n)
  adjCotens_nat : ∀ {v₁ v₂ : V.Obj} {m₁ m₂ n₁ n₂ : M.Obj}
    (fv : V.Hom v₂ v₁) (fm : M.Hom m₂ m₁) (fn : M.Hom n₁ n₂)
    (h : M.Hom (actObj v₁ m₁) n₁),
    adjCotens v₂ m₂ n₂ (M.comp (actHom fv fm) (M.comp h fn)) =
      M.comp fm (M.comp (adjCotens v₁ m₁ n₁ h) (cotensHom fv fn))
  adjCotens_add : ∀ {v : V.Obj} {m n : M.Obj} (h₁ h₂ : M.Hom (actObj v m) n),
    adjCotens v m n (M.add h₁ h₂) = M.add (adjCotens v m n h₁) (adjCotens v m n h₂)
  shiftLeft : ∀ (v : V.Obj) (m : M.Obj),
    AddIso M.toAddCat (actObj (V.shiftObj v) m) (M.shiftObj (actObj v m))
  shiftLeft_nat : ∀ {v₁ v₂ : V.Obj} {m₁ m₂ : M.Obj}
    (fv : V.Hom v₁ v₂) (fm : M.Hom m₁ m₂),
    M.comp (actHom (V.shiftHom fv) fm) (shiftLeft v₂ m₂).hom =
      M.comp (shiftLeft v₁ m₁).hom (M.shiftHom (actHom fv fm))
  shiftRight : ∀ (v : V.Obj) (m : M.Obj),
    AddIso M.toAddCat (actObj v (M.shiftObj m)) (M.shiftObj (actObj v m))
  shiftRight_nat : ∀ {v₁ v₂ : V.Obj} {m₁ m₂ : M.Obj}
    (fv : V.Hom v₁ v₂) (fm : M.Hom m₁ m₂),
    M.comp (actHom fv (M.shiftHom fm)) (shiftRight v₂ m₂).hom =
      M.comp (shiftRight v₁ m₁).hom (M.shiftHom (actHom fv fm))

/-- May's enriched TC2 anti-commutativity axiom: the two shift paths
    `Σv ⊙ Σm → Σ²(v ⊙ m)` anti-commute. -/
def SatisfiesEnrichedTC2 {V M : ShiftAddCat} (E : EnrichedShiftData V M) : Prop :=
  ∀ (v : V.Obj) (m : M.Obj),
    M.comp (E.shiftLeft v (M.shiftObj m)).hom (M.shiftHom (E.shiftRight v m).hom) =
      M.neg (M.comp (E.shiftRight (V.shiftObj v) m).hom (M.shiftHom (E.shiftLeft v m).hom))

/-! ### 3. Canonical Yoneda-Derived Shift Maps for Enriched Hom & Cotensor -/

/-- Derived left unshift isomorphism `(Σ⁻¹ v) ⊙ m → Σ⁻¹ (v ⊙ m)`. -/
def unshiftLeftHom {V M : ShiftAddCat} (E : EnrichedShiftData V M) (v : V.Obj) (m : M.Obj) :
    M.Hom (E.actObj (V.unshiftObj v) m) (M.unshiftObj (E.actObj v m)) :=
  M.comp (M.unshiftShift (E.actObj (V.unshiftObj v) m)).inv
    (M.unshiftHom (M.comp (E.shiftLeft (V.unshiftObj v) m).inv
      (E.actHom (V.shiftUnshift v).hom (M.id m))))

/-- Inverse of `unshiftLeftHom`. -/
def unshiftLeftInv {V M : ShiftAddCat} (E : EnrichedShiftData V M) (v : V.Obj) (m : M.Obj) :
    M.Hom (M.unshiftObj (E.actObj v m)) (E.actObj (V.unshiftObj v) m) :=
  M.comp (M.unshiftHom (M.comp (E.actHom (V.shiftUnshift v).inv (M.id m))
      (E.shiftLeft (V.unshiftObj v) m).hom))
    (M.unshiftShift (E.actObj (V.unshiftObj v) m)).hom

/-- Derived right unshift isomorphism `v ⊙ (Σ⁻¹ m) → Σ⁻¹ (v ⊙ m)`. -/
def unshiftRightHom {V M : ShiftAddCat} (E : EnrichedShiftData V M) (v : V.Obj) (m : M.Obj) :
    M.Hom (E.actObj v (M.unshiftObj m)) (M.unshiftObj (E.actObj v m)) :=
  M.comp (M.unshiftShift (E.actObj v (M.unshiftObj m))).inv
    (M.unshiftHom (M.comp (E.shiftRight v (M.unshiftObj m)).inv
      (E.actHom (V.id v) (M.shiftUnshift m).hom)))

/-- Inverse of `unshiftRightHom`. -/
def unshiftRightInv {V M : ShiftAddCat} (E : EnrichedShiftData V M) (v : V.Obj) (m : M.Obj) :
    M.Hom (M.unshiftObj (E.actObj v m)) (E.actObj v (M.unshiftObj m)) :=
  M.comp (M.unshiftHom (M.comp (E.actHom (V.id v) (M.shiftUnshift m).inv)
      (E.shiftRight v (M.unshiftObj m)).hom))
    (M.unshiftShift (E.actObj v (M.unshiftObj m))).hom

/-- Yoneda family `V.Hom v (ehom m (Σ n)) → V.Hom v (Σ (ehom m n))`. -/
def ehomShiftRightMap {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (f : V.Hom v (E.ehomObj m (M.shiftObj n))) :
    V.Hom v (V.shiftObj (E.ehomObj m n)) :=
  V.comp (V.shiftUnshift v).inv
    (V.shiftHom (E.adjEhom (V.unshiftObj v) m n
      (M.comp (unshiftLeftHom E v m)
        (M.comp (M.unshiftHom ((E.adjEhom v m (M.shiftObj n)).symm f)) (M.unshiftShift n).hom))))

/-- Inverse Yoneda family `V.Hom v (Σ (ehom m n)) → V.Hom v (ehom m (Σ n))`. -/
def ehomShiftRightMapInv {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (g : V.Hom v (V.shiftObj (E.ehomObj m n))) :
    V.Hom v (E.ehomObj m (M.shiftObj n)) :=
  E.adjEhom v m (M.shiftObj n)
    (M.comp (M.shiftUnshift (E.actObj v m)).inv
      (M.shiftHom (M.comp (unshiftLeftInv E v m)
        ((E.adjEhom (V.unshiftObj v) m n).symm
          (V.comp (V.unshiftHom g) (V.unshiftShift (E.ehomObj m n)).hom)))))

/-- Canonical morphism `ehom m (Σ n) → Σ (ehom m n)`. -/
def ehomShiftRightHom {V M : ShiftAddCat} (E : EnrichedShiftData V M) (m n : M.Obj) :
    V.Hom (E.ehomObj m (M.shiftObj n)) (V.shiftObj (E.ehomObj m n)) :=
  ehomShiftRightMap E (E.ehomObj m (M.shiftObj n)) m n (V.id _)

/-- Canonical inverse `Σ (ehom m n) → ehom m (Σ n)`. -/
def ehomShiftRightInv {V M : ShiftAddCat} (E : EnrichedShiftData V M) (m n : M.Obj) :
    V.Hom (V.shiftObj (E.ehomObj m n)) (E.ehomObj m (M.shiftObj n)) :=
  ehomShiftRightMapInv E (V.shiftObj (E.ehomObj m n)) m n (V.id _)

/-- Yoneda family `V.Hom v (ehom (Σ m) n) → V.Hom v (Σ⁻¹ (ehom m n))`. -/
def ehomShiftLeftMap {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (f : V.Hom v (E.ehomObj (M.shiftObj m) n)) :
    V.Hom v (V.unshiftObj (E.ehomObj m n)) :=
  V.comp (V.unshiftShift v).inv
    (V.unshiftHom (E.adjEhom (V.shiftObj v) m n
      (M.comp (M.comp (E.shiftLeft v m).hom (E.shiftRight v m).inv)
        ((E.adjEhom v (M.shiftObj m) n).symm f))))

/-- Inverse Yoneda family `V.Hom v (Σ⁻¹ (ehom m n)) → V.Hom v (ehom (Σ m) n)`. -/
def ehomShiftLeftMapInv {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (g : V.Hom v (V.unshiftObj (E.ehomObj m n))) :
    V.Hom v (E.ehomObj (M.shiftObj m) n) :=
  E.adjEhom v (M.shiftObj m) n
    (M.comp (M.comp (E.shiftRight v m).hom (E.shiftLeft v m).inv)
      ((E.adjEhom (V.shiftObj v) m n).symm
        (V.comp (V.shiftHom g) (V.shiftUnshift (E.ehomObj m n)).hom)))

/-- Canonical morphism `ehom (Σ m) n → Σ⁻¹ (ehom m n)`. -/
def ehomShiftLeftHom {V M : ShiftAddCat} (E : EnrichedShiftData V M) (m n : M.Obj) :
    V.Hom (E.ehomObj (M.shiftObj m) n) (V.unshiftObj (E.ehomObj m n)) :=
  ehomShiftLeftMap E (E.ehomObj (M.shiftObj m) n) m n (V.id _)

/-- Canonical inverse `Σ⁻¹ (ehom m n) → ehom (Σ m) n`. -/
def ehomShiftLeftInv {V M : ShiftAddCat} (E : EnrichedShiftData V M) (m n : M.Obj) :
    V.Hom (V.unshiftObj (E.ehomObj m n)) (E.ehomObj (M.shiftObj m) n) :=
  ehomShiftLeftMapInv E (V.unshiftObj (E.ehomObj m n)) m n (V.id _)

/-- Anti-commutativity of the derived enriched-hom shift square on `ehom (Σ m) (Σ n) → ehom m n`. -/
def EhomAntiComm {V M : ShiftAddCat} (E : EnrichedShiftData V M) : Prop :=
  ∀ (m n : M.Obj),
    V.comp (ehomShiftRightHom E (M.shiftObj m) n)
      (V.comp (V.shiftHom (ehomShiftLeftHom E m n)) (V.shiftUnshift (E.ehomObj m n)).hom) =
    V.neg (V.comp (ehomShiftLeftHom E m (M.shiftObj n))
      (V.comp (V.unshiftHom (ehomShiftRightHom E m n)) (V.unshiftShift (E.ehomObj m n)).hom))

/-- Yoneda family `M.Hom m (cotens v (Σ n)) → M.Hom m (Σ (cotens v n))`. -/
def cotensShiftRightMap {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (f : M.Hom m (E.cotensObj v (M.shiftObj n))) :
    M.Hom m (M.shiftObj (E.cotensObj v n)) :=
  M.comp (M.shiftUnshift m).inv
    (M.shiftHom (E.adjCotens v (M.unshiftObj m) n
      (M.comp (unshiftRightHom E v m)
        (M.comp (M.unshiftHom ((E.adjCotens v m (M.shiftObj n)).symm f)) (M.unshiftShift n).hom))))

/-- Inverse Yoneda family `M.Hom m (Σ (cotens v n)) → M.Hom m (cotens v (Σ n))`. -/
def cotensShiftRightMapInv {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v₀ : V.Obj) (m n : M.Obj) (g : M.Hom m (M.shiftObj (E.cotensObj v₀ n))) :
    M.Hom m (E.cotensObj v₀ (M.shiftObj n)) :=
  E.adjCotens v₀ m (M.shiftObj n)
    (M.comp (M.shiftUnshift (E.actObj v₀ m)).inv
      (M.shiftHom (M.comp (unshiftRightInv E v₀ m)
        ((E.adjCotens v₀ (M.unshiftObj m) n).symm
          (M.comp (M.unshiftHom g) (M.unshiftShift (E.cotensObj v₀ n)).hom)))))

/-- Canonical morphism `cotens v (Σ n) → Σ (cotens v n)`. -/
def cotensShiftRightHom {V M : ShiftAddCat} (E : EnrichedShiftData V M) (v : V.Obj) (n : M.Obj) :
    M.Hom (E.cotensObj v (M.shiftObj n)) (M.shiftObj (E.cotensObj v n)) :=
  cotensShiftRightMap E v (E.cotensObj v (M.shiftObj n)) n (M.id _)

/-- Canonical inverse `Σ (cotens v n) → cotens v (Σ n)`. -/
def cotensShiftRightInv {V M : ShiftAddCat} (E : EnrichedShiftData V M) (v : V.Obj) (n : M.Obj) :
    M.Hom (M.shiftObj (E.cotensObj v n)) (E.cotensObj v (M.shiftObj n)) :=
  cotensShiftRightMapInv E v (M.shiftObj (E.cotensObj v n)) n (M.id _)

/-- Yoneda family `M.Hom m (cotens (Σ v) n) → M.Hom m (Σ⁻¹ (cotens v n))`. -/
def cotensShiftLeftMap {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (f : M.Hom m (E.cotensObj (V.shiftObj v) n)) :
    M.Hom m (M.unshiftObj (E.cotensObj v n)) :=
  M.comp (M.unshiftShift m).inv
    (M.unshiftHom (E.adjCotens v (M.shiftObj m) n
      (M.comp (M.comp (E.shiftRight v m).hom (E.shiftLeft v m).inv)
        ((E.adjCotens (V.shiftObj v) m n).symm f))))

/-- Inverse Yoneda family `M.Hom m (Σ⁻¹ (cotens v n)) → M.Hom m (cotens (Σ v) n)`. -/
def cotensShiftLeftMapInv {V M : ShiftAddCat} (E : EnrichedShiftData V M)
    (v : V.Obj) (m n : M.Obj) (g : M.Hom m (M.unshiftObj (E.cotensObj v n))) :
    M.Hom m (E.cotensObj (V.shiftObj v) n) :=
  E.adjCotens (V.shiftObj v) m n
    (M.comp (M.comp (E.shiftLeft v m).hom (E.shiftRight v m).inv)
      ((E.adjCotens v (M.shiftObj m) n).symm
        (M.comp (M.shiftHom g) (M.shiftUnshift (E.cotensObj v n)).hom)))

/-- Canonical morphism `cotens (Σ v) n → Σ⁻¹ (cotens v n)`. -/
def cotensShiftLeftHom {V M : ShiftAddCat} (E : EnrichedShiftData V M) (v : V.Obj) (n : M.Obj) :
    M.Hom (E.cotensObj (V.shiftObj v) n) (M.unshiftObj (E.cotensObj v n)) :=
  cotensShiftLeftMap E v (E.cotensObj (V.shiftObj v) n) n (M.id _)

/-- Canonical inverse `Σ⁻¹ (cotens v n) → cotens (Σ v) n`. -/
def cotensShiftLeftInv {V M : ShiftAddCat} (E : EnrichedShiftData V M) (v : V.Obj) (n : M.Obj) :
    M.Hom (M.unshiftObj (E.cotensObj v n)) (E.cotensObj (V.shiftObj v) n) :=
  cotensShiftLeftMapInv E v (M.unshiftObj (E.cotensObj v n)) n (M.id _)

/-! ### 4. Base-Change / Restriction Along a Shift-Compatible Additive Adjunction -/

/-- A shift-compatible additive adjunction `F ⊣ G` between `W` and `V`. -/
structure ShiftAdjunction (W V : ShiftAddCat) where
  FObj : W.Obj → V.Obj
  FHom : ∀ {w₁ w₂ : W.Obj}, W.Hom w₁ w₂ → V.Hom (FObj w₁) (FObj w₂)
  F_id : ∀ w : W.Obj, FHom (W.id w) = V.id (FObj w)
  F_comp : ∀ {w₁ w₂ w₃ : W.Obj} (f : W.Hom w₁ w₂) (g : W.Hom w₂ w₃),
    FHom (W.comp f g) = V.comp (FHom f) (FHom g)
  F_add : ∀ {w₁ w₂ : W.Obj} (f g : W.Hom w₁ w₂),
    FHom (W.add f g) = V.add (FHom f) (FHom g)
  GObj : V.Obj → W.Obj
  GHom : ∀ {v₁ v₂ : V.Obj}, V.Hom v₁ v₂ → W.Hom (GObj v₁) (GObj v₂)
  adj : ∀ (w : W.Obj) (v : V.Obj), V.Hom (FObj w) v ≃ W.Hom w (GObj v)
  adj_nat : ∀ {w₁ w₂ : W.Obj} {v₁ v₂ : V.Obj}
    (fw : W.Hom w₂ w₁) (fv : V.Hom v₁ v₂) (h : V.Hom (FObj w₁) v₁),
    adj w₂ v₂ (V.comp (FHom fw) (V.comp h fv)) =
      W.comp fw (W.comp (adj w₁ v₁ h) (GHom fv))
  adj_add : ∀ {w : W.Obj} {v : V.Obj} (h₁ h₂ : V.Hom (FObj w) v),
    adj w v (V.add h₁ h₂) = W.add (adj w v h₁) (adj w v h₂)
  FShift : ∀ w : W.Obj, AddIso V.toAddCat (FObj (W.shiftObj w)) (V.shiftObj (FObj w))
  FShift_nat : ∀ {w₁ w₂ : W.Obj} (f : W.Hom w₁ w₂),
    V.comp (FHom (W.shiftHom f)) (FShift w₂).hom =
      V.comp (FShift w₁).hom (V.shiftHom (FHom f))

/-- Restriction of a `V`-enriched shift structure `E` along `A : ShiftAdjunction W V`. -/
def restrictEnriched {W V M : ShiftAddCat} (A : ShiftAdjunction W V)
    (E : EnrichedShiftData V M) : EnrichedShiftData W M where
  actObj := fun w m => E.actObj (A.FObj w) m
  actHom := fun fw fm => E.actHom (A.FHom fw) fm
  act_id := fun w m => by rw [A.F_id, E.act_id]
  act_comp := fun fv gv fm gm => by rw [A.F_comp, E.act_comp]
  act_add_left := fun fv₁ fv₂ fm => by rw [A.F_add, E.act_add_left]
  act_add_right := fun fv fm₁ fm₂ => E.act_add_right (A.FHom fv) fm₁ fm₂
  ehomObj := fun m n => A.GObj (E.ehomObj m n)
  ehomHom := fun fm fn => A.GHom (E.ehomHom fm fn)
  cotensObj := fun w n => E.cotensObj (A.FObj w) n
  cotensHom := fun fw fn => E.cotensHom (A.FHom fw) fn
  adjEhom := fun w m n => (E.adjEhom (A.FObj w) m n).trans (A.adj w (E.ehomObj m n))
  adjEhom_nat := fun fw fm fn h => by
    change A.adj _ _ (E.adjEhom _ _ _ (M.comp (E.actHom (A.FHom fw) fm) (M.comp h fn))) = _
    rw [E.adjEhom_nat, A.adj_nat]
    rfl
  adjEhom_add := fun h₁ h₂ => by
    change A.adj _ _ (E.adjEhom _ _ _ (M.add h₁ h₂)) = _
    rw [E.adjEhom_add, A.adj_add]
    rfl
  adjCotens := fun w m n => E.adjCotens (A.FObj w) m n
  adjCotens_nat := fun fw fm fn h => E.adjCotens_nat (A.FHom fw) fm fn h
  adjCotens_add := fun h₁ h₂ => E.adjCotens_add h₁ h₂
  shiftLeft := fun w m =>
    { hom := M.comp (E.actHom (A.FShift w).hom (M.id m)) (E.shiftLeft (A.FObj w) m).hom
      inv := M.comp (E.shiftLeft (A.FObj w) m).inv (E.actHom (A.FShift w).inv (M.id m))
      hom_inv := by
        rw [M.comp_assoc, ← M.comp_assoc (E.shiftLeft _ _).hom, (E.shiftLeft _ _).hom_inv,
          M.id_comp, ← E.act_comp, (A.FShift w).hom_inv, M.id_comp, E.act_id]
      inv_hom := by
        rw [M.comp_assoc, ← M.comp_assoc (E.actHom _ _), ← E.act_comp, (A.FShift w).inv_hom,
          M.id_comp, E.act_id, M.id_comp, (E.shiftLeft _ _).inv_hom] }
  shiftLeft_nat := fun fw fm => by
    calc
      M.comp (E.actHom (A.FHom (W.shiftHom fw)) fm)
          (M.comp (E.actHom (A.FShift _).hom (M.id _)) (E.shiftLeft _ _).hom)
          = M.comp (M.comp (E.actHom (A.FHom (W.shiftHom fw)) fm)
              (E.actHom (A.FShift _).hom (M.id _))) (E.shiftLeft _ _).hom :=
            (M.comp_assoc _ _ _).symm
      _ = M.comp (E.actHom (V.comp (A.FHom (W.shiftHom fw)) (A.FShift _).hom)
              (M.comp fm (M.id _))) (E.shiftLeft _ _).hom := by rw [E.act_comp]
      _ = M.comp (E.actHom (V.comp (A.FShift _).hom (V.shiftHom (A.FHom fw)))
              (M.comp (M.id _) fm)) (E.shiftLeft _ _).hom := by
            rw [A.FShift_nat, M.comp_id, M.id_comp]
      _ = M.comp (M.comp (E.actHom (A.FShift _).hom (M.id _))
              (E.actHom (V.shiftHom (A.FHom fw)) fm)) (E.shiftLeft _ _).hom := by
            rw [E.act_comp]
      _ = M.comp (E.actHom (A.FShift _).hom (M.id _))
            (M.comp (E.actHom (V.shiftHom (A.FHom fw)) fm) (E.shiftLeft _ _).hom) :=
            M.comp_assoc _ _ _
      _ = M.comp (E.actHom (A.FShift _).hom (M.id _))
            (M.comp (E.shiftLeft _ _).hom (M.shiftHom (E.actHom (A.FHom fw) fm))) := by
            rw [E.shiftLeft_nat]
      _ = M.comp (M.comp (E.actHom (A.FShift _).hom (M.id _)) (E.shiftLeft _ _).hom)
            (M.shiftHom (E.actHom (A.FHom fw) fm)) := (M.comp_assoc _ _ _).symm
  shiftRight := fun w m => E.shiftRight (A.FObj w) m
  shiftRight_nat := fun fw fm => E.shiftRight_nat (A.FHom fw) fm

/-! ### 5. Explicit Graded `ℤ`-Module Witness (`gradedZShiftCat`) -/

/-- Morphisms between shifted rank-1 free `ℤ`-modules `ℤ[m] → ℤ[n]`:
    an integer `val : Int` which must vanish when `m ≠ n`. -/
def GradedZHom (m n : Int) : Type :=
  { k : Int // m ≠ n → k = 0 }

/-- Koszul sign `(-1)^a : Int`. -/
def koszulSign (a : Int) : Int :=
  if a % 2 = 0 then 1 else -1

/-- The preadditive shift category of shifted rank-1 free `ℤ`-modules (`Obj = Int`, `Σn = n + 1`). -/
def gradedZShiftCat : ShiftAddCat where
  Obj := Int
  Hom := GradedZHom
  id := fun _ => ⟨1, fun h => absurd rfl h⟩
  comp := fun {X Y Z} f g => ⟨f.val * g.val, fun hxz =>
    if hxy : X = Y then by
      subst hxy
      rw [g.property hxz, Int.mul_zero]
    else by
      rw [f.property hxy, Int.zero_mul]⟩
  id_comp := fun f => Subtype.ext (Int.one_mul f.val)
  comp_id := fun f => Subtype.ext (Int.mul_one f.val)
  comp_assoc := fun f g h => Subtype.ext (Int.mul_assoc f.val g.val h.val)
  zero := fun _ _ => ⟨0, fun _ => rfl⟩
  add := fun f g => ⟨f.val + g.val, fun h => by rw [f.property h, g.property h]; rfl⟩
  neg := fun f => ⟨-f.val, fun h => by rw [f.property h]; rfl⟩
  add_assoc := fun f g h => Subtype.ext (Int.add_assoc f.val g.val h.val)
  zero_add := fun f => Subtype.ext (Int.zero_add f.val)
  add_zero := fun f => Subtype.ext (Int.add_zero f.val)
  add_comm := fun f g => Subtype.ext (Int.add_comm f.val g.val)
  neg_add := fun f => Subtype.ext (Int.add_left_neg f.val)
  add_neg := fun f => Subtype.ext (Int.add_right_neg f.val)
  comp_add := fun f g₁ g₂ => Subtype.ext (Int.mul_add f.val g₁.val g₂.val)
  add_comp := fun f₁ f₂ g => Subtype.ext (Int.add_mul f₁.val f₂.val g.val)
  comp_zero := fun f => Subtype.ext (Int.mul_zero f.val)
  zero_comp := fun g => Subtype.ext (Int.zero_mul g.val)
  shiftObj := fun n => n + 1
  unshiftObj := fun n => n - 1
  shiftHom := fun f => ⟨f.val, fun h => f.property (fun heq => h (congrArg (· + 1) heq))⟩
  unshiftHom := fun f => ⟨f.val, fun h => f.property (fun heq => h (congrArg (· - 1) heq))⟩
  shift_id := fun _ => rfl
  shift_comp := fun _ _ => rfl
  shift_add := fun _ _ => rfl
  unshift_id := fun _ => rfl
  unshift_comp := fun _ _ => rfl
  unshift_add := fun _ _ => rfl
  shiftUnshift := fun n =>
    { hom := ⟨1, fun h => absurd (Int.sub_add_cancel n 1) h⟩
      inv := ⟨1, fun h => absurd (Int.sub_add_cancel n 1).symm h⟩
      hom_inv := Subtype.ext (Int.one_mul 1)
      inv_hom := Subtype.ext (Int.one_mul 1) }
  unshiftShift := fun n =>
    { hom := ⟨1, fun h => absurd (Int.add_sub_cancel n 1) h⟩
      inv := ⟨1, fun h => absurd (Int.add_sub_cancel n 1).symm h⟩
      hom_inv := Subtype.ext (Int.one_mul 1)
      inv_hom := Subtype.ext (Int.one_mul 1) }
  shiftUnshift_nat := fun f => Subtype.ext (by change f.val * 1 = 1 * f.val; rw [Int.mul_one, Int.one_mul])
  unshiftShift_nat := fun f => Subtype.ext (by change f.val * 1 = 1 * f.val; rw [Int.mul_one, Int.one_mul])
  triangle_shift := fun _ => rfl
  triangle_unshift := fun _ => rfl

/-- Helper builder for `EnrichedShiftData gradedZShiftCat gradedZShiftCat` parameterized
    by a sign function `sgn : Int → Int` with `sgn a * sgn a = 1`. -/
def mkGradedZEnriched (sgn : Int → Int) (hsgn : ∀ a : Int, sgn a * sgn a = 1) :
    EnrichedShiftData gradedZShiftCat gradedZShiftCat where
  actObj := fun (a b : Int) => a + b
  actHom := fun {v₁ v₂ m₁ m₂ : Int} fv fm => ⟨fv.val * fm.val, fun h =>
    if hv : v₁ = v₂ then by
      subst hv
      have hm : m₁ ≠ m₂ := fun heq => h (congrArg (v₁ + ·) heq)
      rw [fm.property hm, Int.mul_zero]
    else by
      rw [fv.property hv, Int.zero_mul]⟩
  act_id := fun _ _ => Subtype.ext (Int.one_mul 1)
  act_comp := fun fv gv fm gm => Subtype.ext (by
    change (fv.val * gv.val) * (fm.val * gm.val) = (fv.val * fm.val) * (gv.val * gm.val)
    rw [Int.mul_assoc, ← Int.mul_assoc gv.val, Int.mul_comm gv.val fm.val,
      Int.mul_assoc fm.val, ← Int.mul_assoc])
  act_add_left := fun fv₁ fv₂ fm => Subtype.ext (Int.add_mul fv₁.val fv₂.val fm.val)
  act_add_right := fun fv fm₁ fm₂ => Subtype.ext (Int.mul_add fv.val fm₁.val fm₂.val)
  ehomObj := fun (m n : Int) => n - m
  ehomHom := fun {m₁ m₂ n₁ n₂ : Int} fm fn => ⟨fm.val * fn.val, fun h =>
    if hm : m₂ = m₁ then by
      subst hm
      have hn : n₁ ≠ n₂ := fun heq => h (congrArg (· - m₂) heq)
      rw [fn.property hn, Int.mul_zero]
    else by
      rw [fm.property hm, Int.zero_mul]⟩
  cotensObj := fun (v n : Int) => n - v
  cotensHom := fun {v₁ v₂ n₁ n₂ : Int} fv fn => ⟨fv.val * fn.val, fun h =>
    if hv : v₂ = v₁ then by
      subst hv
      have hn : n₁ ≠ n₂ := fun heq => h (congrArg (· - v₂) heq)
      rw [fn.property hn, Int.mul_zero]
    else by
      rw [fv.property hv, Int.zero_mul]⟩
  adjEhom := fun (v m n : Int) =>
    { toFun := fun f => ⟨f.val, fun h => f.property (fun heq => h (by
        calc
          v = (v + m) - m := (Int.add_sub_cancel v m).symm
          _ = n - m := congrArg (· - m) heq))⟩
      invFun := fun g => ⟨g.val, fun h => g.property (fun heq => h (by
        calc
          v + m = (n - m) + m := congrArg (· + m) heq
          _ = n := Int.sub_add_cancel n m))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  adjEhom_nat := fun fv fm fn h => Subtype.ext (by
    let a : Int := fv.val; let b : Int := fm.val; let c : Int := h.val; let d : Int := fn.val
    change (a * b) * (c * d) = a * (c * (b * d))
    rw [Int.mul_assoc, Int.mul_left_comm b c d])
  adjEhom_add := fun _ _ => rfl
  adjCotens := fun (v m n : Int) =>
    { toFun := fun f => ⟨f.val, fun h => f.property (fun heq => h (by
        calc
          m = (m + v) - v := (Int.add_sub_cancel m v).symm
          _ = (v + m) - v := congrArg (· - v) (Int.add_comm m v)
          _ = n - v := congrArg (· - v) heq))⟩
      invFun := fun g => ⟨g.val, fun h => g.property (fun heq => h (by
        calc
          v + m = m + v := Int.add_comm v m
          _ = (n - v) + v := congrArg (· + v) heq
          _ = n := Int.sub_add_cancel n v))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  adjCotens_nat := fun fv fm fn h => Subtype.ext (by
    let a : Int := fv.val; let b : Int := fm.val; let c : Int := h.val; let d : Int := fn.val
    change (a * b) * (c * d) = b * (c * (a * d))
    rw [Int.mul_comm a b, Int.mul_assoc, Int.mul_left_comm a c d])
  adjCotens_add := fun _ _ => rfl
  shiftLeft := fun (v m : Int) =>
    { hom := ⟨1, fun h => absurd (Int.add_right_comm v 1 m) h⟩
      inv := ⟨1, fun h => absurd (Int.add_right_comm v 1 m).symm h⟩
      hom_inv := Subtype.ext (Int.one_mul 1)
      inv_hom := Subtype.ext (Int.one_mul 1) }
  shiftLeft_nat := fun fv fm => Subtype.ext (by
    change (fv.val * fm.val) * 1 = 1 * (fv.val * fm.val)
    rw [Int.mul_one, Int.one_mul])
  shiftRight := fun (v m : Int) =>
    { hom := ⟨sgn v, fun h => absurd (Int.add_assoc v m 1).symm h⟩
      inv := ⟨sgn v, fun h => absurd (Int.add_assoc v m 1) h⟩
      hom_inv := Subtype.ext (hsgn v)
      inv_hom := Subtype.ext (hsgn v) }
  shiftRight_nat := fun {v₁ v₂ m₁ m₂ : Int} fv fm => Subtype.ext (
    if hv : v₁ = v₂ then by
      subst hv
      change (fv.val * fm.val) * sgn v₁ = sgn v₁ * (fv.val * fm.val)
      exact Int.mul_comm _ _
    else by
      change (fv.val * fm.val) * sgn v₂ = sgn v₁ * (fv.val * fm.val)
      rw [fv.property hv, Int.zero_mul, Int.zero_mul, Int.mul_zero])

/-- Positive witness: Koszul-signed self-enrichment of `gradedZShiftCat` (`sgn v = (-1)^v`). -/
def koszulEnriched : EnrichedShiftData gradedZShiftCat gradedZShiftCat :=
  mkGradedZEnriched koszulSign (fun a => by
    unfold koszulSign
    split <;> decide)

/-- Negative witness: naive unsigned self-enrichment of `gradedZShiftCat` (`sgn v = 1`). -/
def naiveEnriched : EnrichedShiftData gradedZShiftCat gradedZShiftCat :=
  mkGradedZEnriched (fun _ => 1) (fun _ => rfl)

/-! ### 6. Main Theorem -/

/-- Main theorem for MathOverflow 103236 (Enriched Triangulated Categories):
    1. Canonical Yoneda-derived enriched-hom shift maps `ehomShiftRight` and `ehomShiftLeft`
       are two-sided isomorphisms and satisfy exact adjunction compatibility.
    2. Canonical Yoneda-derived cotensor shift maps `cotensShiftRight` and `cotensShiftLeft`
       are two-sided isomorphisms and satisfy exact adjunction compatibility.
    3. May's enriched TC2 anti-commutativity on the tensor action is logically equivalent to
       anti-commutativity of the derived enriched-hom shift square (`EhomAntiComm`).
    4. Restriction of scalars along any shift-compatible additive adjunction `F ⊣ G`
       preserves May's enriched TC2 axiom.
    5. Positive witness: `koszulEnriched` on `gradedZShiftCat` satisfies both `SatisfiesEnrichedTC2`
       and `EhomAntiComm`, and is non-degenerate (`1 ≠ -1`).
    6. Negative witness: `naiveEnriched` on `gradedZShiftCat` violates both `SatisfiesEnrichedTC2`
       and `EhomAntiComm`. -/
theorem main :
    -- (1) Derived enriched-hom shift isomorphisms and adjunction compatibility
    (∀ {V M : ShiftAddCat} (E : EnrichedShiftData V M) (m n : M.Obj),
      (V.comp (ehomShiftRightHom E m n) (ehomShiftRightInv E m n) = V.id _ ∧
       V.comp (ehomShiftRightInv E m n) (ehomShiftRightHom E m n) = V.id _) ∧
      (V.comp (ehomShiftLeftHom E m n) (ehomShiftLeftInv E m n) = V.id _ ∧
       V.comp (ehomShiftLeftInv E m n) (ehomShiftLeftHom E m n) = V.id _) ∧
      (∀ (v : V.Obj) (f : V.Hom v (E.ehomObj m (M.shiftObj n))),
        V.comp f (ehomShiftRightHom E m n) = ehomShiftRightMap E v m n f) ∧
      (∀ (v : V.Obj) (f : V.Hom v (E.ehomObj (M.shiftObj m) n)),
        V.comp f (ehomShiftLeftHom E m n) = ehomShiftLeftMap E v m n f))
    ∧
    -- (2) Derived cotensor shift isomorphisms and adjunction compatibility
    (∀ {V M : ShiftAddCat} (E : EnrichedShiftData V M) (v : V.Obj) (n : M.Obj),
      (M.comp (cotensShiftRightHom E v n) (cotensShiftRightInv E v n) = M.id _ ∧
       M.comp (cotensShiftRightInv E v n) (cotensShiftRightHom E v n) = M.id _) ∧
      (M.comp (cotensShiftLeftHom E v n) (cotensShiftLeftInv E v n) = M.id _ ∧
       M.comp (cotensShiftLeftInv E v n) (cotensShiftLeftHom E v n) = M.id _) ∧
      (∀ (m : M.Obj) (f : M.Hom m (E.cotensObj v (M.shiftObj n))),
        M.comp f (cotensShiftRightHom E v n) = cotensShiftRightMap E v m n f) ∧
      (∀ (m : M.Obj) (f : M.Hom m (E.cotensObj (V.shiftObj v) n)),
        M.comp f (cotensShiftLeftHom E v n) = cotensShiftLeftMap E v m n f))
    ∧
    -- (3) Exact equivalence: May's enriched TC2 ↔ enriched-hom shift anti-commutativity
    (∀ {V M : ShiftAddCat} (E : EnrichedShiftData V M),
      SatisfiesEnrichedTC2 E ↔ EhomAntiComm E)
    ∧
    -- (4) Base-change / restriction of enriched structure preserves May's enriched TC2
    (∀ {W V M : ShiftAddCat} (A : ShiftAdjunction W V) (E : EnrichedShiftData V M),
      SatisfiesEnrichedTC2 E → SatisfiesEnrichedTC2 (restrictEnriched A E))
    ∧
    -- (5) Non-degenerate positive witness (Koszul-signed graded ℤ-modules)
    (SatisfiesEnrichedTC2 koszulEnriched ∧
      EhomAntiComm koszulEnriched ∧
      gradedZShiftCat.id (0 : Int) ≠ gradedZShiftCat.neg (gradedZShiftCat.id (0 : Int)))
    ∧
    -- (6) Non-degenerate negative witness (naive unsigned graded ℤ-modules)
    (¬ SatisfiesEnrichedTC2 naiveEnriched ∧
      ¬ EhomAntiComm naiveEnriched) := by
  sorry

end OMA.S_mo_103236
