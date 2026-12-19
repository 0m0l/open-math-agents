import Mathlib.Logic.Equiv.Defs

/-!
# Comonads and the category of Sets (MathOverflow #177594)

In Vicary's categorical approach to quantum mechanics, the category of internal
cocommutative comonoids `CComon(C)` in a symmetric monoidal category `C` exhibits
key Cartesian properties of the category `Set` (Fox's theorem). Because a comonad
on a category `C` satisfies the same copy/delete axioms as a comonoid inside the
strict (non-symmetric) monoidal category `End(C)`, MathOverflow #177594 asks whether
one can construct a Set-like (Cartesian) category from a comonad on an arbitrary
category, and what it means to build mini categories of sets indexed by `1, 2, 3, ...`.

We formalize four complementary results in `OMA.S_mo_177594.main`:
1. **Fox's Theorem (`CComon` is Cartesian)**: For every small symmetric monoidal
   category `C`, its category of internal cocommutative comonoids `ccomonCat C` has
   a terminal object and binary products.
2. **Negative Answer for Arbitrary Comonads**: For every small category `C`, the
   Eilenberg-Moore category of coalgebras `coalgCat (idComonad C)` is isomorphic to
   `C`; on the discrete 2-object category `disc2Cat`, `coalgCat (idComonad disc2Cat)`
   has neither a terminal object nor binary products.
3. **Sufficient Condition (Product-Preserving Comonads)**: Whenever `C` is Cartesian
   and a comonad `G` on `C` preserves the terminal object and binary products, its
   Eilenberg-Moore category `coalgCat G` is Cartesian.
4. **Mini Categories of Sets via Product Comonads (`Set^{(- × S)} ≃ Set / S`) &
   Non-Degenerate Witnesses**: For every index type `S : Type` (such as `Fin 1`,
   `Fin 2`, `Fin 3`), the Eilenberg-Moore coalgebras of the product comonad `(- × S)`
   on `Type` are explicitly isomorphic to the slice category `Set / S`, together with
   non-degenerate witnesses for `ccomonCat` on a non-thin symmetric monoidal category
   `boolGroupMonCat` and for distinct nonempty fibers in `Set / Fin 2`.
-/

namespace OMA.S_mo_177594

/-- A small category with objects and morphisms in `Type`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A functor between small categories. -/
structure SmallFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- The identity functor on a small category. -/
def idFunctor (C : SmallCat) : SmallFunctor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors `G ∘ F`. -/
def compFunctor {C D E : SmallCat} (F : SmallFunctor C D) (G : SmallFunctor D E) :
    SmallFunctor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

/-- A natural transformation between parallel functors. -/
structure NatTrans {C D : SmallCat} (F G : SmallFunctor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

/-- An explicit isomorphism of small categories. -/
structure CatIso (C D : SmallCat) where
  objEquiv : C.Obj ≃ D.Obj
  homEquiv : ∀ X Y : C.Obj, C.Hom X Y ≃ D.Hom (objEquiv X) (objEquiv Y)
  map_id : ∀ X : C.Obj, homEquiv X X (C.id X) = D.id (objEquiv X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    homEquiv X Z (C.comp f g) = D.comp (homEquiv X Y f) (homEquiv Y Z g)

/-- Witness that a specific object `T` is terminal in `C`. -/
structure TerminalAt (C : SmallCat) (T : C.Obj) where
  fromObj : ∀ X : C.Obj, C.Hom X T
  uniq : ∀ {X : C.Obj} (f g : C.Hom X T), f = g

/-- A terminal object in `C`. -/
structure TerminalObj (C : SmallCat) where
  obj : C.Obj
  isTerminal : TerminalAt C obj

/-- `C` has a terminal object. -/
def HasTerminal (C : SmallCat) : Prop :=
  Nonempty (TerminalObj C)

/-- Witness that a cone `(Z, fst, snd)` is a binary product of `A` and `B` in `C`. -/
structure ProdConeAt (C : SmallCat) (A B Z : C.Obj) (fst : C.Hom Z A) (snd : C.Hom Z B) where
  lift : ∀ {X : C.Obj}, C.Hom X A → C.Hom X B → C.Hom X Z
  lift_fst : ∀ {X : C.Obj} (f : C.Hom X A) (g : C.Hom X B), C.comp (lift f g) fst = f
  lift_snd : ∀ {X : C.Obj} (f : C.Hom X A) (g : C.Hom X B), C.comp (lift f g) snd = g
  lift_uniq : ∀ {X : C.Obj} (f : C.Hom X A) (g : C.Hom X B) (h : C.Hom X Z),
    C.comp h fst = f → C.comp h snd = g → h = lift f g

/-- A binary product of `A` and `B` in `C`. -/
structure BinaryProd (C : SmallCat) (A B : C.Obj) where
  obj : C.Obj
  fst : C.Hom obj A
  snd : C.Hom obj B
  isProd : ProdConeAt C A B obj fst snd

/-- `C` has all binary products. -/
def HasBinaryProducts (C : SmallCat) : Prop :=
  ∀ A B : C.Obj, Nonempty (BinaryProd C A B)

/-- A small category is Cartesian when it has a terminal object and all binary products. -/
def IsCartesian (C : SmallCat) : Prop :=
  HasTerminal C ∧ HasBinaryProducts C

/-- A functor preserves terminal objects. -/
def PreservesTerminal {C D : SmallCat} (F : SmallFunctor C D) : Prop :=
  ∀ T : TerminalObj C, Nonempty (TerminalAt D (F.obj T.obj))

/-- A functor preserves binary products. -/
def PreservesBinaryProducts {C D : SmallCat} (F : SmallFunctor C D) : Prop :=
  ∀ {A B : C.Obj} (P : BinaryProd C A B),
    Nonempty (ProdConeAt D (F.obj A) (F.obj B) (F.obj P.obj) (F.map P.fst) (F.map P.snd))

/-- A functor preserves finite products. -/
def PreservesFiniteProducts {C D : SmallCat} (F : SmallFunctor C D) : Prop :=
  PreservesTerminal F ∧ PreservesBinaryProducts F

/-! ### Part 1: Symmetric Monoidal Categories & Cocommutative Comonoids (Fox's Theorem) -/

/-- A small symmetric monoidal category (Mac Lane axioms). -/
structure SymMonCat extends SmallCat where
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {A B C D : Obj}, Hom A B → Hom C D → Hom (tensorObj A C) (tensorObj B D)
  tensor_id : ∀ A B : Obj, tensorHom (id A) (id B) = id (tensorObj A B)
  tensor_comp : ∀ {A B C D E F : Obj} (f₁ : Hom A B) (f₂ : Hom B C)
    (g₁ : Hom D E) (g₂ : Hom E F),
    tensorHom (comp f₁ f₂) (comp g₁ g₂) = comp (tensorHom f₁ g₁) (tensorHom f₂ g₂)
  unit : Obj
  assocIso : ∀ A B C : Obj, Hom (tensorObj (tensorObj A B) C) (tensorObj A (tensorObj B C))
  assocInv : ∀ A B C : Obj, Hom (tensorObj A (tensorObj B C)) (tensorObj (tensorObj A B) C)
  assoc_inv_right : ∀ A B C : Obj, comp (assocIso A B C) (assocInv A B C) = id _
  assoc_inv_left : ∀ A B C : Obj, comp (assocInv A B C) (assocIso A B C) = id _
  assoc_nat : ∀ {A A' B B' C C' : Obj} (f : Hom A A') (g : Hom B B') (h : Hom C C'),
    comp (tensorHom (tensorHom f g) h) (assocIso A' B' C') =
      comp (assocIso A B C) (tensorHom f (tensorHom g h))
  leftUnitor : ∀ A : Obj, Hom (tensorObj unit A) A
  leftUnitorInv : ∀ A : Obj, Hom A (tensorObj unit A)
  leftUnitor_inv_right : ∀ A : Obj, comp (leftUnitor A) (leftUnitorInv A) = id _
  leftUnitor_inv_left : ∀ A : Obj, comp (leftUnitorInv A) (leftUnitor A) = id _
  leftUnitor_nat : ∀ {A B : Obj} (f : Hom A B),
    comp (tensorHom (id unit) f) (leftUnitor B) = comp (leftUnitor A) f
  rightUnitor : ∀ A : Obj, Hom (tensorObj A unit) A
  rightUnitorInv : ∀ A : Obj, Hom A (tensorObj A unit)
  rightUnitor_inv_right : ∀ A : Obj, comp (rightUnitor A) (rightUnitorInv A) = id _
  rightUnitor_inv_left : ∀ A : Obj, comp (rightUnitorInv A) (rightUnitor A) = id _
  rightUnitor_nat : ∀ {A B : Obj} (f : Hom A B),
    comp (tensorHom f (id unit)) (rightUnitor B) = comp (rightUnitor A) f
  braid : ∀ A B : Obj, Hom (tensorObj A B) (tensorObj B A)
  braid_inv : ∀ A B : Obj, comp (braid A B) (braid B A) = id _
  braid_nat : ∀ {A A' B B' : Obj} (f : Hom A A') (g : Hom B B'),
    comp (tensorHom f g) (braid A' B') = comp (braid A B) (tensorHom g f)
  pentagon : ∀ A B C D : Obj,
    comp (tensorHom (assocIso A B C) (id D))
      (comp (assocIso A (tensorObj B C) D) (tensorHom (id A) (assocIso B C D))) =
      comp (assocIso (tensorObj A B) C D) (assocIso A B (tensorObj C D))
  triangle : ∀ A B : Obj,
    comp (assocIso A unit B) (tensorHom (id A) (leftUnitor B)) =
      tensorHom (rightUnitor A) (id B)
  hexagon : ∀ A B C : Obj,
    comp (assocIso A B C) (comp (braid A (tensorObj B C)) (assocIso B C A)) =
      comp (tensorHom (braid A B) (id C))
        (comp (assocIso B A C) (tensorHom (id B) (braid A C)))

/-- An internal cocommutative comonoid in a symmetric monoidal category `C`. -/
structure CComonObj (C : SymMonCat) where
  obj : C.Obj
  comult : C.Hom obj (C.tensorObj obj obj)
  counit : C.Hom obj C.unit
  coassoc :
    C.comp comult (C.comp (C.tensorHom comult (C.id obj)) (C.assocIso obj obj obj)) =
      C.comp comult (C.tensorHom (C.id obj) comult)
  counit_left :
    C.comp comult (C.comp (C.tensorHom counit (C.id obj)) (C.leftUnitor obj)) = C.id obj
  counit_right :
    C.comp comult (C.comp (C.tensorHom (C.id obj) counit) (C.rightUnitor obj)) = C.id obj
  cocomm :
    C.comp comult (C.braid obj obj) = comult

/-- A morphism of internal cocommutative comonoids in `C`. -/
structure CComonHom {C : SymMonCat} (A B : CComonObj C) where
  hom : C.Hom A.obj B.obj
  hom_comult : C.comp hom B.comult = C.comp A.comult (C.tensorHom hom hom)
  hom_counit : C.comp hom B.counit = A.counit

/-- The category `CComon(C)` of internal cocommutative comonoids in `C`. -/
def ccomonCat (C : SymMonCat) : SmallCat where
  Obj := CComonObj C
  Hom := CComonHom
  id := fun A =>
    { hom := C.id A.obj
      hom_comult := by rw [C.id_comp, C.tensor_id, C.comp_id]
      hom_counit := C.id_comp A.counit }
  comp := fun f g =>
    { hom := C.comp f.hom g.hom
      hom_comult := by
        rw [C.assoc, g.hom_comult, ← C.assoc, f.hom_comult, C.assoc, ← C.tensor_comp]
      hom_counit := by rw [C.assoc, g.hom_counit, f.hom_counit] }
  id_comp := fun f => by cases f; congr 1; exact C.id_comp _
  comp_id := fun f => by cases f; congr 1; exact C.comp_id _
  assoc := fun f g h => by cases f; cases g; cases h; congr 1; exact C.assoc _ _ _

/-! ### Part 2: Comonads & Eilenberg-Moore Coalgebras -/

/-- A comonad `(F, ε, δ)` on a small category `C`. -/
structure Comonad (C : SmallCat) where
  F : SmallFunctor C C
  counit : NatTrans F (idFunctor C)
  comult : NatTrans F (compFunctor F F)
  counit_left : ∀ X : C.Obj, C.comp (comult.app X) (counit.app (F.obj X)) = C.id (F.obj X)
  counit_right : ∀ X : C.Obj, C.comp (comult.app X) (F.map (counit.app X)) = C.id (F.obj X)
  coassoc : ∀ X : C.Obj,
    C.comp (comult.app X) (comult.app (F.obj X)) =
      C.comp (comult.app X) (F.map (comult.app X))

/-- The identity comonad on any small category `C`. -/
def idComonad (C : SmallCat) : Comonad C where
  F := idFunctor C
  counit := { app := fun X => C.id X, naturality := fun f => by simp [idFunctor, C.id_comp, C.comp_id] }
  comult := { app := fun X => C.id X, naturality := fun f => by simp [idFunctor, compFunctor, C.id_comp, C.comp_id] }
  counit_left := fun X => C.id_comp (C.id X)
  counit_right := fun X => C.id_comp (C.id X)
  coassoc := fun _ => rfl

/-- An Eilenberg-Moore coalgebra for a comonad `G` on `C`. -/
structure CoalgObj {C : SmallCat} (G : Comonad C) where
  obj : C.Obj
  coalg : C.Hom obj (G.F.obj obj)
  coalg_counit : C.comp coalg (G.counit.app obj) = C.id obj
  coalg_coassoc : C.comp coalg (G.F.map coalg) = C.comp coalg (G.comult.app obj)

/-- A morphism of Eilenberg-Moore coalgebras. -/
structure CoalgHom {C : SmallCat} {G : Comonad C} (A B : CoalgObj G) where
  hom : C.Hom A.obj B.obj
  comm : C.comp hom B.coalg = C.comp A.coalg (G.F.map hom)

/-- The Eilenberg-Moore category `C^G` of coalgebras for a comonad `G`. -/
def coalgCat {C : SmallCat} (G : Comonad C) : SmallCat where
  Obj := CoalgObj G
  Hom := CoalgHom
  id := fun A =>
    { hom := C.id A.obj
      comm := by rw [C.id_comp, G.F.map_id, C.comp_id] }
  comp := fun f g =>
    { hom := C.comp f.hom g.hom
      comm := by
        rw [C.assoc, g.comm, ← C.assoc, f.comm, C.assoc, ← G.F.map_comp] }
  id_comp := fun f => by cases f; congr 1; exact C.id_comp _
  comp_id := fun f => by cases f; congr 1; exact C.comp_id _
  assoc := fun f g h => by cases f; cases g; cases h; congr 1; exact C.assoc _ _ _

/-- The discrete 2-object category (`Obj = Bool`, only identity morphisms). -/
def disc2Cat : SmallCat where
  Obj := Bool
  Hom := fun x y => PLift (x = y)
  id := fun _ => ⟨rfl⟩
  comp := fun f g => ⟨f.down.trans g.down⟩
  id_comp := fun ⟨h⟩ => by cases h; rfl
  comp_id := fun ⟨h⟩ => by cases h; rfl
  assoc := fun ⟨h₁⟩ ⟨h₂⟩ ⟨h₃⟩ => by cases h₁; cases h₂; cases h₃; rfl

/-! ### Part 3: Concrete Non-Thin Symmetric Monoidal Witness (`boolGroupMonCat`) -/

/-- A concrete non-thin symmetric monoidal category with 2 objects (`Bool`),
    2 morphisms per hom-set (`Bool`, with `id = true` and `comp = &&`),
    and tensor product `xor` (the group `Z/2Z` on objects, `&&` on morphisms). -/
def boolGroupMonCat : SymMonCat where
  Obj := Bool
  Hom := fun _ _ => Bool
  id := fun _ => true
  comp := fun f g => f && g
  id_comp := fun _ => rfl
  comp_id := fun f => Bool.and_true f
  assoc := fun f g h => Bool.and_assoc f g h
  tensorObj := fun a b => xor a b
  tensorHom := fun f g => f && g
  tensor_id := fun _ _ => rfl
  tensor_comp := fun f₁ f₂ g₁ g₂ => by cases f₁ <;> cases f₂ <;> cases g₁ <;> cases g₂ <;> rfl
  unit := false
  assocIso := fun _ _ _ => true
  assocInv := fun _ _ _ => true
  assoc_inv_right := fun _ _ _ => rfl
  assoc_inv_left := fun _ _ _ => rfl
  assoc_nat := fun f g h => by cases f <;> cases g <;> cases h <;> rfl
  leftUnitor := fun _ => true
  leftUnitorInv := fun _ => true
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_nat := fun f => by cases f <;> rfl
  rightUnitor := fun _ => true
  rightUnitorInv := fun _ => true
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_nat := fun f => by cases f <;> rfl
  braid := fun _ _ => true
  braid_inv := fun _ _ => rfl
  braid_nat := fun f g => by cases f <;> cases g <;> rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl
  hexagon := fun _ _ _ => rfl

/-! ### Part 4: Product Comonad Coalgebras on `Set` (`Type`) and Slice Categories `Set / S` -/

/-- An Eilenberg-Moore coalgebra for the product comonad `(- × S)` on `Type`. -/
structure SetCoalgObj (S : Type) where
  carrier : Type
  coalg : carrier → carrier × S
  coalg_counit : ∀ x : carrier, (coalg x).1 = x
  coalg_coassoc : ∀ x : carrier, (coalg (coalg x).1, (coalg x).2) = (coalg x, (coalg x).2)

/-- A morphism of `(- × S)`-coalgebras on `Type`. -/
structure SetCoalgHom {S : Type} (A B : SetCoalgObj S) where
  toFun : A.carrier → B.carrier
  comm : ∀ x : A.carrier, B.coalg (toFun x) = (toFun (A.coalg x).1, (A.coalg x).2)

/-- An object of the slice category `Set / S` (a type indexed over `S`). -/
structure SetSliceObj (S : Type) where
  carrier : Type
  proj : carrier → S

/-- A morphism in the slice category `Set / S`. -/
structure SetSliceHom {S : Type} (A B : SetSliceObj S) where
  toFun : A.carrier → B.carrier
  comm : ∀ x : A.carrier, B.proj (toFun x) = A.proj x

/-- Explicit isomorphism between `Set^{(- × S)}` and `Set / S`. -/
structure SetCoalgSliceIso (S : Type) where
  objEquiv : SetCoalgObj S ≃ SetSliceObj S
  homEquiv : ∀ A B : SetCoalgObj S,
    SetCoalgHom A B ≃ SetSliceHom (objEquiv A) (objEquiv B)
  map_id : ∀ A : SetCoalgObj S,
    (homEquiv A A ⟨fun x => x, fun x => rfl⟩).toFun = fun x => x
  map_comp : ∀ {A B C : SetCoalgObj S} (f : SetCoalgHom A B) (g : SetCoalgHom B C),
    (homEquiv A C ⟨fun x => g.toFun (f.toFun x), fun x => by
      rw [g.comm, f.comm]⟩).toFun =
      fun x => (homEquiv B C g).toFun ((homEquiv A B f).toFun x)

/-- Main theorem for MathOverflow #177594:
1. Fox's theorem: `ccomonCat C` is Cartesian for every symmetric monoidal category `C`.
2. Negative answer for arbitrary comonads: `coalgCat (idComonad C) ≅ C`, and on
   `disc2Cat` the coalgebra category has neither a terminal object nor binary products.
3. Sufficient condition: if `C` is Cartesian and `G` preserves finite products,
   then `coalgCat G` is Cartesian.
4. Product comonads on `Set`: for every index type `S`, `Set^{(- × S)} ≃ Set / S`,
   plus non-degenerate witnesses on `boolGroupMonCat` and `Set / Fin 2`. -/
theorem main :
    (∀ C : SymMonCat, IsCartesian (ccomonCat C)) ∧
    ((∀ C : SmallCat, Nonempty (CatIso (coalgCat (idComonad C)) C)) ∧
      ¬ HasTerminal (coalgCat (idComonad disc2Cat)) ∧
      ¬ HasBinaryProducts (coalgCat (idComonad disc2Cat))) ∧
    (∀ (C : SmallCat) (G : Comonad C),
      IsCartesian C → PreservesFiniteProducts G.F → IsCartesian (coalgCat G)) ∧
    ((∀ S : Type, Nonempty (SetCoalgSliceIso S)) ∧
      (∃ (f g : boolGroupMonCat.Hom false true), f ≠ g) ∧
      (∃ (A B : CComonObj boolGroupMonCat), A ≠ B ∧
        (∃ h : CComonHom A B, h.hom = true) ∧
        (∀ h : CComonHom A B, h.hom ≠ false)) ∧
      (∃ (X Y : SetSliceObj (Fin 2)),
        Nonempty X.carrier ∧ Nonempty Y.carrier ∧ (SetSliceHom X Y → False))) := by
  sorry

end OMA.S_mo_177594
