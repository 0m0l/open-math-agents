import Mathlib.Logic.Equiv.Defs

/-!
# Symmetric Monoidal and Dagger Compact Endofunctor Categories (MO 177663)

Given a base category `C`, we study the conditions on `C` and on endofunctors
`F : C → C` under which an endofunctor category `End(C)` carries:
1. a symmetric monoidal structure,
2. a dagger (and dagger symmetric monoidal) structure, and
3. a dagger compact closed structure (Abramsky–Coecke / Selinger semantics).

Main results formalized in `main`:
1. **Symmetric monoidal structure on `End(C)`**:
   - Positive (pointwise): Any symmetric monoidal category `C` induces a pointwise
     symmetric monoidal structure on `End(C)` (and on any full subcategory containing
     the constant unit functor and closed under pointwise tensor).
   - Positive (composition / Cayley): For any symmetric monoidal `C`, the translation
     endofunctors `A ⊗ (-)` commute up to coherent involutive natural isomorphism
     `(A ⊗ -) ∘ (B ⊗ -) ≅ (B ⊗ -) ∘ (A ⊗ -)`.
   - Negative (composition): Composition `∘` on `End(C)` is NOT symmetric in general,
     witnessed concretely on the 2-object discrete category `Bool`.
2. **Dagger structure on `End(C)`**:
   - Negative: Even when `C` is a dagger category, componentwise dagger
     `(η†)_X := (η_X)†` fails to preserve naturality on all of `End(C)`, witnessed
     concretely on the 1-object dagger category `B(Bool × Bool, ∧, swap)`.
   - Positive: Restricting to **dagger endofunctors** `End_†(C)` (those satisfying
     `F(f†) = F(f)†`), componentwise dagger yields a dagger category `End_†(C)`,
     and when `C` is dagger symmetric monoidal, `End_†(C)` is dagger symmetric monoidal.
3. **Dagger compactness of `End_†(C)`**:
   - Positive: If `C` is a **unitary** dagger compact closed category (every morphism
     satisfies `f† ∘ f = id` and `f ∘ f† = id`), then `End_†(C)` is dagger compact
     closed under pointwise tensor and pointwise duals `F*(X) = F(X)*`,
     `F*(f) = (F(f†))*`.
   - Negative: Dropping unitarity of `C`, `End_†(C)` need NOT be compact closed even
     when `C` is strict dagger compact closed, witnessed concretely by `C = B(Bool, ∧)`
     where `Id_C` admits no dual in `(End_†(C), ⊗_pt, K_I)`.
4. **Non-degenerate positive witness**:
   - The 1-object unitary dagger compact closed category `B(ℤ/2ℤ)` has two distinct
     morphisms, and its dagger endofunctor category `End_†(B(ℤ/2ℤ))` is dagger compact
     closed with two distinct dagger endofunctors.
-/

namespace OMA.S_mo_177663

/-- A small category (all objects and hom-sets in `Type`). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- An isomorphism in a small category. -/
structure Iso (C : SmallCat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id Y
  inv_hom : C.comp inv hom = C.id X

/-- An endofunctor on a small category `C`. -/
structure Endofunctor (C : SmallCat) where
  obj : C.Obj → C.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = C.comp (map g) (map f)

/-- Identity endofunctor. -/
def idEndo (C : SmallCat) : Endofunctor C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of endofunctors. -/
def compEndo {C : SmallCat} (F G : Endofunctor C) : Endofunctor C where
  obj := fun X => F.obj (G.obj X)
  map := fun f => F.map (G.map f)
  map_id := fun X => by rw [G.map_id, F.map_id]
  map_comp := fun g f => by rw [G.map_comp, F.map_comp]

/-- A natural transformation between endofunctors. -/
structure NatTrans {C : SmallCat} (F G : Endofunctor C) where
  app : ∀ X : C.Obj, C.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (G.map f) (app X) = C.comp (app Y) (F.map f)

/-- A natural isomorphism between endofunctors. -/
structure NatIso {C : SmallCat} (F G : Endofunctor C) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv : ∀ X : C.Obj, C.comp (hom.app X) (inv.app X) = C.id (G.obj X)
  inv_hom : ∀ X : C.Obj, C.comp (inv.app X) (hom.app X) = C.id (F.obj X)

/-- A small symmetric monoidal category. -/
structure SymMonCat extends SmallCat where
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj}, Hom X₁ Y₁ → Hom X₂ Y₂ →
    Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (g₁ : Hom Y₁ Z₁) (f₁ : Hom X₁ Y₁) (g₂ : Hom Y₂ Z₂) (f₂ : Hom X₂ Y₂),
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  unit : Obj
  assoc : ∀ X Y Z : Obj,
    Iso toSmallCat (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj}
    (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) (h : Hom X₃ Y₃),
    comp (tensorHom f (tensorHom g h)) (assoc X₁ X₂ X₃).hom =
      comp (assoc Y₁ Y₂ Y₃).hom (tensorHom (tensorHom f g) h)
  leftUnitor : ∀ X : Obj, Iso toSmallCat (tensorObj unit X) X
  leftUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp f (leftUnitor X).hom = comp (leftUnitor Y).hom (tensorHom (id unit) f)
  rightUnitor : ∀ X : Obj, Iso toSmallCat (tensorObj X unit) X
  rightUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp f (rightUnitor X).hom = comp (rightUnitor Y).hom (tensorHom f (id unit))
  braiding : ∀ X Y : Obj, Iso toSmallCat (tensorObj X Y) (tensorObj Y X)
  braiding_nat : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (f : Hom X₁ Y₁) (g : Hom X₂ Y₂),
    comp (tensorHom g f) (braiding X₁ X₂).hom =
      comp (braiding Y₁ Y₂).hom (tensorHom f g)
  braiding_symm : ∀ X Y : Obj,
    comp (braiding Y X).hom (braiding X Y).hom = id (tensorObj X Y)
  pentagon : ∀ W X Y Z : Obj,
    comp (tensorHom (id W) (assoc X Y Z).hom)
      (comp (assoc W (tensorObj X Y) Z).hom (tensorHom (assoc W X Y).hom (id Z))) =
    comp (assoc W X (tensorObj Y Z)).hom (assoc (tensorObj W X) Y Z).hom
  triangle : ∀ X Y : Obj,
    comp (tensorHom (id X) (leftUnitor Y).hom) (assoc X unit Y).hom =
      tensorHom (rightUnitor X).hom (id Y)
  hexagon : ∀ X Y Z : Obj,
    comp (assoc Y Z X).hom
      (comp (braiding X (tensorObj Y Z)).hom (assoc X Y Z).hom) =
    comp (tensorHom (id Y) (braiding X Z).hom)
      (comp (assoc Y X Z).hom (tensorHom (braiding X Y).hom (id Z)))

/-- Translation endofunctor `A ⊗ (-)` on a symmetric monoidal category `C`. -/
def leftTensorEndo (C : SymMonCat) (A : C.Obj) : Endofunctor C.toSmallCat where
  obj := fun X => C.tensorObj A X
  map := fun f => C.tensorHom (C.id A) f
  map_id := fun X => C.tensor_id A X
  map_comp := fun g f => by
    rw [← C.tensor_comp (C.id A) (C.id A) g f, C.id_comp]

/-- Constant endofunctor at an object `A`. -/
def constEndo (C : SmallCat) (A : C.Obj) : Endofunctor C where
  obj := fun _ => A
  map := fun _ => C.id A
  map_id := fun _ => rfl
  map_comp := fun _ _ => (C.id_comp (C.id A)).symm

/-- Pointwise tensor of two endofunctors on a symmetric monoidal category. -/
def ptTensorEndo (C : SymMonCat) (F G : Endofunctor C.toSmallCat) :
    Endofunctor C.toSmallCat where
  obj := fun X => C.tensorObj (F.obj X) (G.obj X)
  map := fun f => C.tensorHom (F.map f) (G.map f)
  map_id := fun X => by rw [F.map_id, G.map_id, C.tensor_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp, C.tensor_comp]

/-- A small dagger category: an identity-on-objects contravariant involutive functor `†`. -/
structure DaggerCat extends SmallCat where
  dag : ∀ {X Y : Obj}, Hom X Y → Hom Y X
  dag_id : ∀ X : Obj, dag (id X) = id X
  dag_comp : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y),
    dag (comp g f) = comp (dag f) (dag g)
  dag_dag : ∀ {X Y : Obj} (f : Hom X Y), dag (dag f) = f

/-- A dagger endofunctor preserves `†` on morphisms. -/
structure DaggerEndofunctor (C : DaggerCat) extends Endofunctor C.toSmallCat where
  map_dag : ∀ {X Y : C.Obj} (f : C.Hom X Y), map (C.dag f) = C.dag (map f)

/-- A dagger symmetric monoidal category (Selinger / Abramsky–Coecke). -/
structure DaggerSymMonCat extends SymMonCat where
  dag : ∀ {X Y : Obj}, Hom X Y → Hom Y X
  dag_id : ∀ X : Obj, dag (id X) = id X
  dag_comp : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y),
    dag (comp g f) = comp (dag f) (dag g)
  dag_dag : ∀ {X Y : Obj} (f : Hom X Y), dag (dag f) = f
  dag_tensor : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (f : Hom X₁ Y₁) (g : Hom X₂ Y₂),
    dag (tensorHom f g) = tensorHom (dag f) (dag g)
  assoc_unitary : ∀ X Y Z : Obj, dag (assoc X Y Z).hom = (assoc X Y Z).inv
  leftUnitor_unitary : ∀ X : Obj, dag (leftUnitor X).hom = (leftUnitor X).inv
  rightUnitor_unitary : ∀ X : Obj, dag (rightUnitor X).hom = (rightUnitor X).inv
  braiding_unitary : ∀ X Y : Obj, dag (braiding X Y).hom = (braiding X Y).inv

/-- Underlying dagger category of a dagger symmetric monoidal category. -/
def DaggerSymMonCat.toDaggerCat (C : DaggerSymMonCat) : DaggerCat where
  toSmallCat := C.toSmallCat
  dag := C.dag
  dag_id := C.dag_id
  dag_comp := C.dag_comp
  dag_dag := C.dag_dag

/-- A dagger compact closed category (Abramsky–Coecke). -/
structure DaggerCompactCat extends DaggerSymMonCat where
  dual : Obj → Obj
  dualHom : ∀ {X Y : Obj}, Hom X Y → Hom (dual Y) (dual X)
  dualHom_id : ∀ X : Obj, dualHom (id X) = id (dual X)
  dualHom_comp : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y),
    dualHom (comp g f) = comp (dualHom f) (dualHom g)
  dualHom_dag : ∀ {X Y : Obj} (f : Hom X Y), dualHom (dag f) = dag (dualHom f)
  eta : ∀ X : Obj, Hom unit (tensorObj (dual X) X)
  eps : ∀ X : Obj, Hom (tensorObj X (dual X)) unit
  snake_left : ∀ X : Obj,
    comp (leftUnitor X).hom
      (comp (tensorHom (eps X) (id X))
        (comp (assoc X (dual X) X).inv
          (comp (tensorHom (id X) (eta X)) (rightUnitor X).inv))) = id X
  snake_right : ∀ X : Obj,
    comp (rightUnitor (dual X)).hom
      (comp (tensorHom (id (dual X)) (eps X))
        (comp (assoc (dual X) X (dual X)).hom
          (comp (tensorHom (eta X) (id (dual X))) (leftUnitor (dual X)).inv))) = id (dual X)
  eps_dag_compat : ∀ X : Obj,
    eps X = comp (dag (eta X)) (braiding X (dual X)).hom
  sliding_eta : ∀ {X Y : Obj} (f : Hom X Y),
    comp (tensorHom (dualHom f) (id Y)) (eta Y) =
      comp (tensorHom (id (dual X)) f) (eta X)
  sliding_eps : ∀ {X Y : Obj} (f : Hom X Y),
    comp (eps Y) (tensorHom f (id (dual Y))) =
      comp (eps X) (tensorHom (id X) (dualHom f))

/-- A dagger category is unitary (a dagger groupoid) if every morphism is unitary. -/
def IsUnitaryDaggerCat (C : DaggerCat) : Prop :=
  ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (C.dag f) f = C.id X ∧ C.comp f (C.dag f) = C.id Y

/-- Discrete category on `Bool`: objects are `Bool`, only identity morphisms. -/
def BoolDiscCat : SmallCat where
  Obj := Bool
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun g f => ⟨f.down.trans g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- One-object dagger category on `(Bool × Bool, ∧)` with swap dagger `(x, y)† = (y, x)`. -/
def BoolPairDagCat : DaggerCat where
  Obj := Unit
  Hom := fun _ _ => Bool × Bool
  id := fun _ => (true, true)
  comp := fun g f => (g.1 && f.1, g.2 && f.2)
  id_comp := fun f => by cases f with | mk a b => cases a <;> cases b <;> rfl
  comp_id := fun f => by cases f with | mk a b => cases a <;> cases b <;> rfl
  comp_assoc := fun h g f => by
    cases h; cases g; cases f
    simp only [Bool.and_assoc]
  dag := fun f => (f.2, f.1)
  dag_id := fun _ => rfl
  dag_comp := fun g f => by
    cases g; cases f
    simp only [Bool.and_comm]
  dag_dag := fun f => by cases f; rfl

/-- One-object strict dagger compact closed category `B(Bool, ∧)` (non-unitary: `false` is zero). -/
def BoolAndCompactCat : DaggerCompactCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => true
  comp := fun g f => g && f
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl
  tensorObj := fun _ _ => ()
  tensorHom := fun f g => f && g
  tensor_id := fun _ _ => rfl
  tensor_comp := fun g₁ f₁ g₂ f₂ => by
    cases g₁ <;> cases f₁ <;> cases g₂ <;> cases f₂ <;> rfl
  unit := ()
  assoc := fun _ _ _ => ⟨true, true, rfl, rfl⟩
  assoc_nat := fun f g h => by cases f <;> cases g <;> cases h <;> rfl
  leftUnitor := fun _ => ⟨true, true, rfl, rfl⟩
  leftUnitor_nat := fun f => by cases f <;> rfl
  rightUnitor := fun _ => ⟨true, true, rfl, rfl⟩
  rightUnitor_nat := fun f => by cases f <;> rfl
  braiding := fun _ _ => ⟨true, true, rfl, rfl⟩
  braiding_nat := fun f g => by cases f <;> cases g <;> rfl
  braiding_symm := fun _ _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl
  hexagon := fun _ _ _ => rfl
  dag := fun f => f
  dag_id := fun _ => rfl
  dag_comp := fun g f => by cases g <;> cases f <;> rfl
  dag_dag := fun _ => rfl
  dag_tensor := fun _ _ => rfl
  assoc_unitary := fun _ _ _ => rfl
  leftUnitor_unitary := fun _ => rfl
  rightUnitor_unitary := fun _ => rfl
  braiding_unitary := fun _ _ => rfl
  dual := fun _ => ()
  dualHom := fun f => f
  dualHom_id := fun _ => rfl
  dualHom_comp := fun g f => by cases g <;> cases f <;> rfl
  dualHom_dag := fun _ => rfl
  eta := fun _ => true
  eps := fun _ => true
  snake_left := fun _ => rfl
  snake_right := fun _ => rfl
  eps_dag_compat := fun _ => rfl
  sliding_eta := fun f => by cases f <;> rfl
  sliding_eps := fun f => by cases f <;> rfl

/-- One-object unitary dagger compact closed category `B(ℤ/2ℤ)` with composition `xor`. -/
def Z2UnitaryCompactCat : DaggerCompactCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun g f => xor g f
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl
  tensorObj := fun _ _ => ()
  tensorHom := fun f g => xor f g
  tensor_id := fun _ _ => rfl
  tensor_comp := fun g₁ f₁ g₂ f₂ => by
    cases g₁ <;> cases f₁ <;> cases g₂ <;> cases f₂ <;> rfl
  unit := ()
  assoc := fun _ _ _ => ⟨false, false, rfl, rfl⟩
  assoc_nat := fun f g h => by cases f <;> cases g <;> cases h <;> rfl
  leftUnitor := fun _ => ⟨false, false, rfl, rfl⟩
  leftUnitor_nat := fun f => by cases f <;> rfl
  rightUnitor := fun _ => ⟨false, false, rfl, rfl⟩
  rightUnitor_nat := fun f => by cases f <;> rfl
  braiding := fun _ _ => ⟨false, false, rfl, rfl⟩
  braiding_nat := fun f g => by cases f <;> cases g <;> rfl
  braiding_symm := fun _ _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl
  hexagon := fun _ _ _ => rfl
  dag := fun f => f
  dag_id := fun _ => rfl
  dag_comp := fun g f => by cases g <;> cases f <;> rfl
  dag_dag := fun _ => rfl
  dag_tensor := fun _ _ => rfl
  assoc_unitary := fun _ _ _ => rfl
  leftUnitor_unitary := fun _ => rfl
  rightUnitor_unitary := fun _ => rfl
  braiding_unitary := fun _ _ => rfl
  dual := fun _ => ()
  dualHom := fun f => f
  dualHom_id := fun _ => rfl
  dualHom_comp := fun g f => by cases g <;> cases f <;> rfl
  dualHom_dag := fun _ => rfl
  eta := fun _ => false
  eps := fun _ => false
  snake_left := fun _ => rfl
  snake_right := fun _ => rfl
  eps_dag_compat := fun _ => rfl
  sliding_eta := fun f => by cases f <;> rfl
  sliding_eps := fun f => by cases f <;> rfl

/-- Identity dagger endofunctor on a dagger category. -/
def idDaggerEndo (C : DaggerCat) : DaggerEndofunctor C where
  toEndofunctor := idEndo C.toSmallCat
  map_dag := fun _ => rfl

/-- Pointwise tensor of dagger endofunctors on a dagger symmetric monoidal category. -/
def ptTensorDaggerEndo (C : DaggerSymMonCat)
    (F G : DaggerEndofunctor C.toDaggerCat) : DaggerEndofunctor C.toDaggerCat where
  toEndofunctor := ptTensorEndo C.toSymMonCat F.toEndofunctor G.toEndofunctor
  map_dag := fun f => by
    have hF : F.map (C.dag f) = C.dag (F.map f) := F.map_dag f
    have hG : G.map (C.dag f) = C.dag (G.map f) := G.map_dag f
    change C.tensorHom (F.map (C.dag f)) (G.map (C.dag f)) =
      C.dag (C.tensorHom (F.map f) (G.map f))
    rw [hF, hG]; exact (C.dag_tensor (F.map f) (G.map f)).symm

/-- Constant unit dagger endofunctor on a dagger symmetric monoidal category. -/
def constUnitDaggerEndo (C : DaggerSymMonCat) : DaggerEndofunctor C.toDaggerCat where
  toEndofunctor := constEndo C.toSmallCat C.unit
  map_dag := fun _ => (C.dag_id C.unit).symm

/--
Main theorem answering MO 177663:
1. **Symmetric monoidal `End(C)`**:
   (a) Any symmetric monoidal category `C` induces a pointwise symmetric monoidal
       category structure on `End(C)` whose objects are `Endofunctor C.toSmallCat`,
       morphisms are `NatTrans`, tensor is `ptTensorEndo`, and unit is `constEndo C.unit`.
   (b) For any symmetric monoidal `C`, the translation endofunctors `A ⊗ (-)` pairwise
       commute under composition via a coherent involutive natural isomorphism
       `(A ⊗ -) ∘ (B ⊗ -) ≅ (B ⊗ -) ∘ (A ⊗ -)`.
   (c) Composition `∘` on `End(C)` is not symmetric in general: on `BoolDiscCat`,
       there exist endofunctors `F, G` with no natural transformation `F ∘ G ⇒ G ∘ F`.
2. **Dagger and dagger symmetric monoidal `End(C)`**:
   (a) Componentwise dagger `(η†)_X = (η_X)†` fails to preserve naturality on all of
       `End(C)` in general: on `BoolPairDagCat`, there exist endofunctors `F, G` and a
       natural transformation `η : F ⇒ G` whose componentwise dagger fails naturality.
   (b) For any dagger symmetric monoidal category `C`, restricting to dagger endofunctors
       `DaggerEndofunctor C.toDaggerCat` yields a dagger symmetric monoidal category
       with componentwise dagger `(η†)_X = (η_X)†` and pointwise tensor `ptTensorDaggerEndo`.
3. **Dagger compactness of `End_†(C)`**:
   (a) For any unitary dagger compact closed category `C`, the dagger symmetric monoidal
       category `End_†(C)` extends to a dagger compact closed category with pointwise
       duals `F*(X) = C.dual (F.obj X)`, `F*(f) = C.dualHom (F.map (C.dag f))`,
       pointwise `eta`, and pointwise `eps`.
   (b) Without unitarity of `C`, `End_†(C)` need not be compact closed even when `C` is
       dagger compact closed: for `BoolAndCompactCat`, the identity dagger endofunctor
       admits no dual in any pointwise symmetric monoidal structure on `End_†(BoolAndCompactCat)`.
4. **Non-trivial positive witness**:
   `Z2UnitaryCompactCat` is unitary, has two distinct morphisms, and admits two distinct
   dagger endofunctors in its dagger compact closed category `End_†(Z2UnitaryCompactCat)`.
-/
theorem main :
    -- 1(a): Pointwise symmetric monoidal structure on End(C) for any symmetric monoidal C
    (∀ C : SymMonCat,
      ∃ E : SymMonCat,
        ∃ (eObj : E.Obj ≃ Endofunctor C.toSmallCat),
          (∀ F G : E.Obj, eObj (E.tensorObj F G) = ptTensorEndo C (eObj F) (eObj G)) ∧
          eObj E.unit = constEndo C.toSmallCat C.unit ∧
          ∀ F G : E.Obj, Nonempty (E.Hom F G ≃ NatTrans (eObj F) (eObj G))) ∧
    -- 1(b): Coherent involutive commutativity of translation endofunctors under composition
    (∀ (C : SymMonCat) (A B : C.Obj),
      ∃ s : NatIso (compEndo (leftTensorEndo C A) (leftTensorEndo C B))
                   (compEndo (leftTensorEndo C B) (leftTensorEndo C A)),
        ∀ X : C.Obj, C.comp (s.hom.app X) (s.inv.app X) = C.id (C.tensorObj B (C.tensorObj A X)) ∧
          ∀ Y : C.Obj, ∀ (f : C.Hom X Y),
            C.comp (C.tensorHom (C.id B) (C.tensorHom (C.id A) f)) (s.hom.app X) =
              C.comp (s.hom.app Y) (C.tensorHom (C.id A) (C.tensorHom (C.id B) f))) ∧
    -- 1(c): Negative witness — composition on End(BoolDiscCat) is not symmetric
    (∃ F G : Endofunctor BoolDiscCat, IsEmpty (NatTrans (compEndo F G) (compEndo G F))) ∧
    -- 2(a): Negative witness — componentwise dagger fails naturality on non-dagger endofunctors
    (∃ (F G : Endofunctor BoolPairDagCat.toSmallCat) (η : NatTrans F G),
      ¬ (∀ {X Y : BoolPairDagCat.Obj} (f : BoolPairDagCat.Hom X Y),
          BoolPairDagCat.comp (F.map f) (BoolPairDagCat.dag (η.app X)) =
            BoolPairDagCat.comp (BoolPairDagCat.dag (η.app Y)) (G.map f))) ∧
    -- 2(b): Positive — dagger symmetric monoidal structure on End_†(C) with componentwise †
    (∀ C : DaggerSymMonCat,
      ∃ E : DaggerSymMonCat,
        ∃ (eObj : E.Obj ≃ DaggerEndofunctor C.toDaggerCat)
          (eHom : ∀ F G : E.Obj, E.Hom F G ≃ NatTrans (eObj F).toEndofunctor (eObj G).toEndofunctor),
          (∀ F G : E.Obj, eObj (E.tensorObj F G) = ptTensorDaggerEndo C (eObj F) (eObj G)) ∧
          eObj E.unit = constUnitDaggerEndo C ∧
          (∀ (F G : E.Obj) (η : E.Hom F G) (X : C.Obj),
            (eHom G F (E.dag η)).app X = C.dag ((eHom F G η).app X))) ∧
    -- 3(a): Positive — dagger compact closed structure on End_†(C) when C is unitary dagger compact
    (∀ C : DaggerCompactCat, IsUnitaryDaggerCat C.toDaggerSymMonCat.toDaggerCat →
      ∃ E : DaggerCompactCat,
        ∃ (eObj : E.Obj ≃ DaggerEndofunctor C.toDaggerSymMonCat.toDaggerCat)
          (eHom : ∀ F G : E.Obj, E.Hom F G ≃ NatTrans (eObj F).toEndofunctor (eObj G).toEndofunctor),
          (∀ F G : E.Obj,
            eObj (E.tensorObj F G) = ptTensorDaggerEndo C.toDaggerSymMonCat (eObj F) (eObj G)) ∧
          eObj E.unit = constUnitDaggerEndo C.toDaggerSymMonCat ∧
          (∀ (F G : E.Obj) (η : E.Hom F G) (X : C.Obj),
            (eHom G F (E.dag η)).app X = C.dag ((eHom F G η).app X)) ∧
          (∀ F : E.Obj, ∀ X : C.Obj, (eObj (E.dual F)).obj X = C.dual ((eObj F).obj X))) ∧
    -- 3(b): Negative witness — without unitarity, Id_C has no dual in End_†(BoolAndCompactCat)
    (∀ (G : DaggerEndofunctor BoolAndCompactCat.toDaggerSymMonCat.toDaggerCat)
       (η : NatTrans (constUnitDaggerEndo BoolAndCompactCat.toDaggerSymMonCat).toEndofunctor
              (ptTensorDaggerEndo BoolAndCompactCat.toDaggerSymMonCat G
                (idDaggerEndo BoolAndCompactCat.toDaggerSymMonCat.toDaggerCat)).toEndofunctor),
      η.app () = false ∧
      ¬ ∃ (ε : NatTrans (ptTensorDaggerEndo BoolAndCompactCat.toDaggerSymMonCat
                  (idDaggerEndo BoolAndCompactCat.toDaggerSymMonCat.toDaggerCat) G).toEndofunctor
                (constUnitDaggerEndo BoolAndCompactCat.toDaggerSymMonCat).toEndofunctor),
        BoolAndCompactCat.comp (BoolAndCompactCat.tensorHom (ε.app ()) (BoolAndCompactCat.id ()))
          (BoolAndCompactCat.tensorHom (BoolAndCompactCat.id ()) (η.app ())) =
          BoolAndCompactCat.id ()) ∧
    -- 4: Concrete non-degenerate positive witness on Z2UnitaryCompactCat
    (IsUnitaryDaggerCat Z2UnitaryCompactCat.toDaggerSymMonCat.toDaggerCat ∧
      (∃ f g : Z2UnitaryCompactCat.Hom () (), f ≠ g) ∧
      (∃ F G : DaggerEndofunctor Z2UnitaryCompactCat.toDaggerSymMonCat.toDaggerCat,
        ∃ f : Z2UnitaryCompactCat.Hom () (), F.map f ≠ G.map f)) := by
  sorry

end OMA.S_mo_177663
