import Mathlib.Logic.Equiv.Defs

/-!
# Problem mo-514527: Products, Coproducts, and Biproducts in the Joyal-Street-Verity Int Construction

Given a traced symmetric monoidal category `C`, Joyal, Street, and Verity (1996)
construct the free compact closed category `Int(C)`. This statement formalizes:
1. For every strict traced symmetric monoidal category `C`, the category `Int(C)`
   exists and satisfies the exact equivalence
     `HasFiniteProducts (Int C) ↔ HasFiniteCoproducts (Int C) ↔ HasFiniteBiproducts (Int C)`
   together with automatic semi-additivity (Houston 2008; Garner-Schäppi 2016).
2. Non-degenerate positive witness: there exists a non-thin strict traced symmetric
   monoidal category `C` (realized by finite Boolean matrices / relations under
   Kronecker product) for which `Int(C)` is non-thin and has all finite biproducts.
3. Non-degenerate negative witness (Hoshino-Katsumata 2009): the `Int` construction
   does not preserve biproducts — there exists a non-thin strict traced symmetric
   monoidal category `C` (realized by finite Boolean matrices / relations under
   direct sum with feedback trace) that has all finite biproducts, yet `Int(C)` has
   no terminal object and therefore no finite products, coproducts, or biproducts.
-/

namespace OMA.S_mo_514527

/-- A small category. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ A : Obj, Hom A A
  comp : ∀ {A B C : Obj}, Hom B C → Hom A B → Hom A C
  assoc : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {A B : Obj} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B : Obj} (f : Hom A B), comp f (id A) = f

/-- An object `Z` is initial in `C`. -/
def IsInitial (C : Cat) (Z : C.Obj) : Prop :=
  ∀ A : C.Obj, ∃ f : C.Hom Z A, ∀ g : C.Hom Z A, g = f

/-- An object `T` is terminal in `C`. -/
def IsTerminal (C : Cat) (T : C.Obj) : Prop :=
  ∀ A : C.Obj, ∃ f : C.Hom A T, ∀ g : C.Hom A T, g = f

/-- An object `Z` is a zero object (both initial and terminal). -/
def IsZeroObj (C : Cat) (Z : C.Obj) : Prop :=
  IsInitial C Z ∧ IsTerminal C Z

/-- A binary product cone for `A` and `B` in `C`. -/
structure BinaryProduct (C : Cat) (A B : C.Obj) where
  obj : C.Obj
  π₁ : C.Hom obj A
  π₂ : C.Hom obj B
  lift : ∀ {X : C.Obj}, C.Hom X A → C.Hom X B → C.Hom X obj
  π₁_lift : ∀ {X : C.Obj} (f : C.Hom X A) (g : C.Hom X B), C.comp π₁ (lift f g) = f
  π₂_lift : ∀ {X : C.Obj} (f : C.Hom X A) (g : C.Hom X B), C.comp π₂ (lift f g) = g
  uniq : ∀ {X : C.Obj} (f : C.Hom X A) (g : C.Hom X B) (h : C.Hom X obj),
    C.comp π₁ h = f → C.comp π₂ h = g → h = lift f g

/-- A binary coproduct cocone for `A` and `B` in `C`. -/
structure BinaryCoproduct (C : Cat) (A B : C.Obj) where
  obj : C.Obj
  ι₁ : C.Hom A obj
  ι₂ : C.Hom B obj
  desc : ∀ {X : C.Obj}, C.Hom A X → C.Hom B X → C.Hom obj X
  desc_ι₁ : ∀ {X : C.Obj} (f : C.Hom A X) (g : C.Hom B X), C.comp (desc f g) ι₁ = f
  desc_ι₂ : ∀ {X : C.Obj} (f : C.Hom A X) (g : C.Hom B X), C.comp (desc f g) ι₂ = g
  uniq : ∀ {X : C.Obj} (f : C.Hom A X) (g : C.Hom B X) (h : C.Hom obj X),
    C.comp h ι₁ = f → C.comp h ι₂ = g → h = desc f g

/-- Existence of all finite products (a terminal object and all binary products). -/
def HasFiniteProducts (C : Cat) : Prop :=
  (∃ T : C.Obj, IsTerminal C T) ∧ ∀ A B : C.Obj, Nonempty (BinaryProduct C A B)

/-- Existence of all finite coproducts (an initial object and all binary coproducts). -/
def HasFiniteCoproducts (C : Cat) : Prop :=
  (∃ Z : C.Obj, IsInitial C Z) ∧ ∀ A B : C.Obj, Nonempty (BinaryCoproduct C A B)

/-- A category `C` is semi-additive if its hom-sets carry commutative monoid structures
bilinear with respect to composition. -/
structure SemiAdditiveStruct (C : Cat) where
  zero : ∀ {A B : C.Obj}, C.Hom A B
  add : ∀ {A B : C.Obj}, C.Hom A B → C.Hom A B → C.Hom A B
  add_assoc : ∀ {A B : C.Obj} (f g h : C.Hom A B), add (add f g) h = add f (add g h)
  add_comm : ∀ {A B : C.Obj} (f g : C.Hom A B), add f g = add g f
  zero_add : ∀ {A B : C.Obj} (f : C.Hom A B), add zero f = f
  comp_zero : ∀ {A B D : C.Obj} (f : C.Hom B D), C.comp f (zero (A := A) (B := B)) = zero
  zero_comp : ∀ {A B D : C.Obj} (f : C.Hom A B), C.comp (zero (A := B) (B := D)) f = zero
  comp_add : ∀ {A B D : C.Obj} (h : C.Hom B D) (f g : C.Hom A B),
    C.comp h (add f g) = add (C.comp h f) (C.comp h g)
  add_comp : ∀ {A B D : C.Obj} (f g : C.Hom B D) (h : C.Hom A B),
    C.comp (add f g) h = add (C.comp f h) (C.comp g h)

def IsSemiAdditive (C : Cat) : Prop :=
  Nonempty (SemiAdditiveStruct C)

/-- A binary biproduct of `A` and `B` relative to a zero object `Z`: a single object `P`
carrying both a product cone `(π₁, π₂)` and a coproduct cocone `(ι₁, ι₂)` whose mixed
composites are the identity and zero morphisms. -/
structure BinaryBiproduct (C : Cat) (Z : C.Obj) (A B : C.Obj) where
  prod : BinaryProduct C A B
  coprod : BinaryCoproduct C A B
  same_obj : prod.obj = coprod.obj
  π₁_ι₁ : C.comp prod.π₁ (same_obj.symm ▸ coprod.ι₁) = C.id A
  π₂_ι₂ : C.comp prod.π₂ (same_obj.symm ▸ coprod.ι₂) = C.id B
  π₁_ι₂ : ∃ (z1 : C.Hom B Z) (z2 : C.Hom Z A),
    C.comp prod.π₁ (same_obj.symm ▸ coprod.ι₂) = C.comp z2 z1
  π₂_ι₁ : ∃ (z1 : C.Hom A Z) (z2 : C.Hom Z B),
    C.comp prod.π₂ (same_obj.symm ▸ coprod.ι₁) = C.comp z2 z1

/-- Existence of all finite biproducts (a zero object and all binary biproducts). -/
def HasFiniteBiproducts (C : Cat) : Prop :=
  ∃ Z : C.Obj, IsZeroObj C Z ∧ ∀ A B : C.Obj, Nonempty (BinaryBiproduct C Z A B)

/-- Non-thinness: the category has at least two distinct parallel morphisms. -/
def IsNonThin (C : Cat) : Prop :=
  ∃ (A B : C.Obj) (f g : C.Hom A B), f ≠ g

/-- Cast a morphism along equalities of its domain and codomain. -/
def castHom {Obj : Type} {Hom : Obj → Obj → Type} {A A' B B' : Obj}
    (hA : A = A') (hB : B = B') (f : Hom A B) : Hom A' B' :=
  hA ▸ hB ▸ f

/-- A strict traced symmetric monoidal category (Joyal-Street-Verity 1996). -/
structure StrictTracedSMC extends Cat where
  unit : Obj
  tensorObj : Obj → Obj → Obj
  tensor_assoc : ∀ A B C : Obj, tensorObj (tensorObj A B) C = tensorObj A (tensorObj B C)
  unit_tensor : ∀ A : Obj, tensorObj unit A = A
  tensor_unit : ∀ A : Obj, tensorObj A unit = A
  tensorHom : ∀ {A B C D : Obj}, Hom A B → Hom C D → Hom (tensorObj A C) (tensorObj B D)
  tensor_id : ∀ A B : Obj, tensorHom (id A) (id B) = id (tensorObj A B)
  tensor_comp : ∀ {A B C D E F : Obj} (g₁ : Hom B C) (f₁ : Hom A B) (g₂ : Hom E F) (f₂ : Hom D E),
    comp (tensorHom g₁ g₂) (tensorHom f₁ f₂) = tensorHom (comp g₁ f₁) (comp g₂ f₂)
  tensorHom_assoc : ∀ {A B C A' B' C' : Obj} (f : Hom A A') (g : Hom B B') (h : Hom C C'),
    castHom (tensor_assoc A B C) (tensor_assoc A' B' C') (tensorHom (tensorHom f g) h) =
      tensorHom f (tensorHom g h)
  tensorHom_unit_left : ∀ {A B : Obj} (f : Hom A B),
    castHom (unit_tensor A) (unit_tensor B) (tensorHom (id unit) f) = f
  tensorHom_unit_right : ∀ {A B : Obj} (f : Hom A B),
    castHom (tensor_unit A) (tensor_unit B) (tensorHom f (id unit)) = f
  symm : ∀ A B : Obj, Hom (tensorObj A B) (tensorObj B A)
  symm_symm : ∀ A B : Obj, comp (symm B A) (symm A B) = id (tensorObj A B)
  symm_nat : ∀ {A B C D : Obj} (f : Hom A B) (g : Hom C D),
    comp (symm B D) (tensorHom f g) = comp (tensorHom g f) (symm A C)
  symm_unit_left : ∀ A : Obj,
    castHom (unit_tensor A) (tensor_unit A) (symm unit A) = id A
  symm_tensor_right : ∀ A B C : Obj,
    comp (castHom (tensor_assoc B A C).symm (tensor_assoc B C A).symm (tensorHom (id B) (symm A C)))
      (tensorHom (symm A B) (id C)) =
      castHom (tensor_assoc A B C).symm rfl (symm A (tensorObj B C))
  trace : ∀ {A B U : Obj}, Hom (tensorObj A U) (tensorObj B U) → Hom A B
  trace_tight_left : ∀ {A B C U : Obj} (g : Hom B C) (f : Hom (tensorObj A U) (tensorObj B U)),
    trace (comp (tensorHom g (id U)) f) = comp g (trace f)
  trace_tight_right : ∀ {A B C U : Obj} (f : Hom (tensorObj B U) (tensorObj C U)) (h : Hom A B),
    trace (comp f (tensorHom h (id U))) = comp (trace f) h
  trace_slide : ∀ {A B U V : Obj} (f : Hom (tensorObj A V) (tensorObj B U)) (k : Hom U V),
    trace (comp f (tensorHom (id A) k)) = trace (comp (tensorHom (id B) k) f)
  trace_vanish_unit : ∀ {A B : Obj} (f : Hom (tensorObj A unit) (tensorObj B unit)),
    trace f = castHom (tensor_unit A) (tensor_unit B) f
  trace_vanish_tensor : ∀ {A B U V : Obj}
    (f : Hom (tensorObj A (tensorObj U V)) (tensorObj B (tensorObj U V))),
    trace f = trace (trace (castHom (tensor_assoc A U V).symm (tensor_assoc B U V).symm f))
  trace_superpose : ∀ {A B C U : Obj} (f : Hom (tensorObj A U) (tensorObj B U)),
    tensorHom (id C) (trace f) =
      trace (castHom (tensor_assoc C A U).symm (tensor_assoc C B U).symm (tensorHom (id C) f))
  trace_yank : ∀ U : Obj, trace (symm U U) = id U

/-- Hom-sets of `Int(C)`: morphisms `(A+, A-) → (B+, B-)` are morphisms
`A+ ⊗ B- → B+ ⊗ A-` in `C`. -/
def IntHom (C : StrictTracedSMC) (X Y : C.Obj × C.Obj) : Type :=
  C.Hom (C.tensorObj X.1 Y.2) (C.tensorObj Y.1 X.2)

/-- Identity morphism on `(A+, A-)` in `Int(C)`. -/
def intId (C : StrictTracedSMC) (X : C.Obj × C.Obj) : IntHom C X X :=
  C.id (C.tensorObj X.1 X.2)

/-- Joyal-Street-Verity composition in `Int(C)` via trace over `Y.2`. -/
def intComp (C : StrictTracedSMC) {X Y Z : C.Obj × C.Obj}
    (g : IntHom C Y Z) (f : IntHom C X Y) : IntHom C X Z :=
  let s1 : C.Hom (C.tensorObj (C.tensorObj X.1 Z.2) Y.2) (C.tensorObj (C.tensorObj X.1 Y.2) Z.2) :=
    castHom (C.tensor_assoc X.1 Z.2 Y.2).symm (C.tensor_assoc X.1 Y.2 Z.2).symm
      (C.tensorHom (C.id X.1) (C.symm Z.2 Y.2))
  let s2 : C.Hom (C.tensorObj (C.tensorObj X.1 Y.2) Z.2) (C.tensorObj (C.tensorObj Y.1 X.2) Z.2) :=
    C.tensorHom f (C.id Z.2)
  let s3 : C.Hom (C.tensorObj (C.tensorObj Y.1 X.2) Z.2) (C.tensorObj (C.tensorObj Y.1 Z.2) X.2) :=
    castHom (C.tensor_assoc Y.1 X.2 Z.2).symm (C.tensor_assoc Y.1 Z.2 X.2).symm
      (C.tensorHom (C.id Y.1) (C.symm X.2 Z.2))
  let s4 : C.Hom (C.tensorObj (C.tensorObj Y.1 Z.2) X.2) (C.tensorObj (C.tensorObj Z.1 Y.2) X.2) :=
    C.tensorHom g (C.id X.2)
  let s5 : C.Hom (C.tensorObj (C.tensorObj Z.1 Y.2) X.2) (C.tensorObj (C.tensorObj Z.1 X.2) Y.2) :=
    castHom (C.tensor_assoc Z.1 Y.2 X.2).symm (C.tensor_assoc Z.1 X.2 Y.2).symm
      (C.tensorHom (C.id Z.1) (C.symm Y.2 X.2))
  C.trace (C.comp s5 (C.comp s4 (C.comp s3 (C.comp s2 s1))))

/-- Certification that a category `K` is literally the Joyal-Street-Verity
`Int(C)` category of `C`. -/
def IsIntCat (C : StrictTracedSMC) (K : Cat) : Prop :=
  ∃ (hObj : K.Obj = (C.Obj × C.Obj)),
    ∃ (e : ∀ X Y : K.Obj, K.Hom X Y → IntHom C (hObj ▸ X) (hObj ▸ Y))
      (eInv : ∀ X Y : K.Obj, IntHom C (hObj ▸ X) (hObj ▸ Y) → K.Hom X Y),
      (∀ X Y f, eInv X Y (e X Y f) = f) ∧
      (∀ X Y g, e X Y (eInv X Y g) = g) ∧
      (∀ X, e X X (K.id X) = intId C (hObj ▸ X)) ∧
      (∀ X Y Z (g : K.Hom Y Z) (f : K.Hom X Y),
        e X Z (K.comp g f) = intComp C (e Y Z g) (e X Y f))

/-- Main theorem (mo-514527):
1. For every strict traced symmetric monoidal category `C`, the Joyal-Street-Verity
   category `Int(C)` exists and satisfies:
   - `HasFiniteProducts (Int C) ↔ HasFiniteCoproducts (Int C)`,
   - `HasFiniteCoproducts (Int C) ↔ HasFiniteBiproducts (Int C)`,
   - `HasFiniteBiproducts (Int C) → IsSemiAdditive (Int C)`.
2. Non-degenerate positive witness: there exists a non-thin `C` whose `Int(C)` is
   non-thin and has all finite biproducts (and hence finite products and coproducts).
3. Non-degenerate negative witness (Hoshino-Katsumata 2009): there exists a non-thin
   `C` that has all finite biproducts, yet `Int(C)` has no terminal object and
   therefore has no finite products, no finite coproducts, and no finite biproducts. -/
theorem main :
    (∀ C : StrictTracedSMC, ∃ K : Cat, IsIntCat C K ∧
      (HasFiniteProducts K ↔ HasFiniteCoproducts K) ∧
      (HasFiniteCoproducts K ↔ HasFiniteBiproducts K) ∧
      (HasFiniteBiproducts K → IsSemiAdditive K)) ∧
    (∃ (C : StrictTracedSMC) (K : Cat), IsIntCat C K ∧
      IsNonThin C.toCat ∧ IsNonThin K ∧ HasFiniteBiproducts K) ∧
    (∃ (C : StrictTracedSMC) (K : Cat), IsIntCat C K ∧
      IsNonThin C.toCat ∧ HasFiniteBiproducts C.toCat ∧
      (¬ ∃ T : K.Obj, IsTerminal K T) ∧
      ¬ HasFiniteProducts K ∧ ¬ HasFiniteCoproducts K ∧ ¬ HasFiniteBiproducts K) := by
  sorry

end OMA.S_mo_514527
