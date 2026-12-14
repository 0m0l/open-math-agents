import Mathlib.Logic.Equiv.Defs

/-!
# Grothendieck construction over a monoidal base (MathOverflow #346012)

Given a category `C`, its endofunctor category `[C, C]` is a strict monoidal category under
composition. More generally, for any strict monoidal category `M`:

1. Via the Grothendieck construction (category of elements `∫ F → M`), strict monoidal structures
   on a discrete fibration `∫ F → M` making the projection a strict monoidal functor correspond
   bijectively (`Equiv`) to lax monoidal structures on the associated presheaf `F : M^op → Type`.
2. Dually, strict monoidal structures on a discrete opfibration `∫_op F → M` strictly lifting `M`
   correspond bijectively (`Equiv`) to lax monoidal structures on the associated covariant functor
   `F : M → Type`.
3. Over `M = [C, C]`, a monoidal discrete opfibration `∫_op F → [C, C]` sends every monad on `C`
   to a monoid in `Type`, while a monoidal discrete fibration `∫ F → [C, C]` sends every comonad
   on `C` to a monoid in `Type`.
4. Concrete non-degenerate positive and negative witnesses on small categories (`arrowCat` and
   `boolCat`) show that both non-trivial monoids from monads/comonads and obstructed discrete
   fibrations (even with nonempty fiber over the unit `Id`) occur.
-/

namespace OMA.S_mo_346012

/-- A small category with objects and morphisms in `Type`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An endofunctor `C → C` on a small category `C`. -/
structure EndoFunctor (C : SmallCat) where
  obj : C.Obj → C.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = C.comp (map f) (map g)

/-- Identity endofunctor on `C`. -/
def endoId (C : SmallCat) : EndoFunctor C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of endofunctors `(F ∘ G)(X) = F(G(X))`. -/
def endoComp {C : SmallCat} (F G : EndoFunctor C) : EndoFunctor C where
  obj := fun X => F.obj (G.obj X)
  map := fun f => F.map (G.map f)
  map_id := fun X => by rw [G.map_id, F.map_id]
  map_comp := fun f g => by rw [G.map_comp, F.map_comp]

/-- Natural transformation between endofunctors on `C`. -/
structure EndoNatTrans {C : SmallCat} (F G : EndoFunctor C) where
  app : ∀ X : C.Obj, C.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (F.map f) (app Y) = C.comp (app X) (G.map f)

/-- Identity natural transformation. -/
def endoNatId {C : SmallCat} (F : EndoFunctor C) : EndoNatTrans F F where
  app := fun X => C.id (F.obj X)
  naturality := fun f => by rw [C.comp_id, C.id_comp]

/-- Vertical composition of natural transformations. -/
def endoNatComp {C : SmallCat} {F G H : EndoFunctor C}
    (α : EndoNatTrans F G) (β : EndoNatTrans G H) : EndoNatTrans F H where
  app := fun X => C.comp (α.app X) (β.app X)
  naturality := fun f => by
    rw [← C.comp_assoc, α.naturality f, C.comp_assoc, β.naturality f, ← C.comp_assoc]

/-- Horizontal composition of natural transformations. -/
def endoNatHComp {C : SmallCat} {F F' G G' : EndoFunctor C}
    (α : EndoNatTrans F F') (β : EndoNatTrans G G') :
    EndoNatTrans (endoComp F G) (endoComp F' G') where
  app := fun X => C.comp (α.app (G.obj X)) (F'.map (β.app X))
  naturality := fun {X Y} f => by
    dsimp [endoComp]
    rw [← C.comp_assoc, α.naturality (G.map f), C.comp_assoc]
    rw [← F'.map_comp, β.naturality f, F'.map_comp, ← C.comp_assoc]

/-- A strict monoidal small category. -/
structure StrictMonCat extends SmallCat where
  unit : Obj
  tensor : Obj → Obj → Obj
  tensorMap : ∀ {X' X Y' Y : Obj}, Hom X' X → Hom Y' Y → Hom (tensor X' Y') (tensor X Y)
  tensorMap_id : ∀ X Y : Obj, tensorMap (id X) (id Y) = id (tensor X Y)
  tensorMap_comp : ∀ {X1 X2 X3 Y1 Y2 Y3 : Obj}
    (f1 : Hom X1 X2) (f2 : Hom X2 X3) (g1 : Hom Y1 Y2) (g2 : Hom Y2 Y3),
    tensorMap (comp f1 f2) (comp g1 g2) = comp (tensorMap f1 g1) (tensorMap f2 g2)
  tensor_assoc : ∀ X Y Z : Obj, tensor (tensor X Y) Z = tensor X (tensor Y Z)
  unit_tensor : ∀ X : Obj, tensor unit X = X
  tensor_unit : ∀ X : Obj, tensor X unit = X

/-- The strict monoidal category `[C, C]` of endofunctors of `C`. -/
def EndMonCat (C : SmallCat) : StrictMonCat where
  Obj := EndoFunctor C
  Hom := EndoNatTrans
  id := endoNatId
  comp := endoNatComp
  id_comp := fun α => by
    cases α
    dsimp [endoNatComp, endoNatId]
    congr
    funext X
    exact C.id_comp _
  comp_id := fun α => by
    cases α
    dsimp [endoNatComp, endoNatId]
    congr
    funext X
    exact C.comp_id _
  comp_assoc := fun α β γ => by
    cases α; cases β; cases γ
    dsimp [endoNatComp]
    congr
    funext X
    exact C.comp_assoc _ _ _
  unit := endoId C
  tensor := endoComp
  tensorMap := endoNatHComp
  tensorMap_id := fun F G => by
    dsimp [endoNatHComp, endoNatId, endoComp]
    congr
    funext X
    rw [F.map_id, C.id_comp]
  tensorMap_comp := fun {X1 X2 X3 Y1 Y2 Y3} f1 f2 g1 g2 => by
    dsimp [endoNatHComp, endoNatComp, endoComp]
    congr
    funext X
    rw [X3.map_comp, C.comp_assoc (f1.app (Y1.obj X)), ← C.comp_assoc (f2.app (Y1.obj X)),
        ← f2.naturality (g1.app X), C.comp_assoc (X2.map (g1.app X)), ← C.comp_assoc (f1.app (Y1.obj X))]
  tensor_assoc := fun _ _ _ => rfl
  unit_tensor := fun _ => rfl
  tensor_unit := fun _ => rfl

/-- A presheaf `M^op → Type` on a strict monoidal category `M`. -/
structure Presheaf (M : StrictMonCat) where
  obj : M.Obj → Type
  map : ∀ {X Y : M.Obj}, M.Hom X Y → obj Y → obj X
  map_id : ∀ (X : M.Obj) (x : obj X), map (M.id X) x = x
  map_comp : ∀ {X Y Z : M.Obj} (f : M.Hom X Y) (g : M.Hom Y Z) (z : obj Z),
    map (M.comp f g) z = map f (map g z)

/-- A covariant functor `M → Type` on a strict monoidal category `M`. -/
structure CoPresheaf (M : StrictMonCat) where
  obj : M.Obj → Type
  map : ∀ {X Y : M.Obj}, M.Hom X Y → obj X → obj Y
  map_id : ∀ (X : M.Obj) (x : obj X), map (M.id X) x = x
  map_comp : ∀ {X Y Z : M.Obj} (f : M.Hom X Y) (g : M.Hom Y Z) (x : obj X),
    map (M.comp f g) x = map g (map f x)

/-- A lax monoidal structure on a presheaf `F : M^op → Type`. -/
structure LaxMonoidalPresheaf (M : StrictMonCat) (F : Presheaf M) where
  e : F.obj M.unit
  μ : ∀ (X Y : M.Obj), F.obj X → F.obj Y → F.obj (M.tensor X Y)
  μ_nat : ∀ {X' X Y' Y : M.Obj} (f : M.Hom X' X) (g : M.Hom Y' Y)
    (x : F.obj X) (y : F.obj Y),
    F.map (M.tensorMap f g) (μ X Y x y) = μ X' Y' (F.map f x) (F.map g y)
  μ_assoc : ∀ (X Y Z : M.Obj) (x : F.obj X) (y : F.obj Y) (z : F.obj Z),
    (M.tensor_assoc X Y Z) ▸ μ (M.tensor X Y) Z (μ X Y x y) z =
      μ X (M.tensor Y Z) x (μ Y Z y z)
  μ_left_unit : ∀ (X : M.Obj) (x : F.obj X),
    (M.unit_tensor X) ▸ μ M.unit X e x = x
  μ_right_unit : ∀ (X : M.Obj) (x : F.obj X),
    (M.tensor_unit X) ▸ μ X M.unit x e = x

/-- A strict monoidal structure on the discrete fibration `∫ F → M` strictly lifting the
monoidal structure of `M`. -/
structure StrictMonoidalFibLift (M : StrictMonCat) (F : Presheaf M) where
  unitElem : F.obj M.unit
  tensorObj : ∀ {X Y : M.Obj}, F.obj X → F.obj Y → F.obj (M.tensor X Y)
  tensorMor_closed : ∀ {X' X Y' Y : M.Obj}
    {x' : F.obj X'} {x : F.obj X} {y' : F.obj Y'} {y : F.obj Y}
    (f : M.Hom X' X) (g : M.Hom Y' Y),
    F.map f x = x' → F.map g y = y' →
    F.map (M.tensorMap f g) (tensorObj x y) = tensorObj x' y'
  tensor_assoc_obj : ∀ (X Y Z : M.Obj) (x : F.obj X) (y : F.obj Y) (z : F.obj Z),
    (⟨M.tensor (M.tensor X Y) Z, tensorObj (tensorObj x y) z⟩ : Σ A : M.Obj, F.obj A) =
      ⟨M.tensor X (M.tensor Y Z), tensorObj x (tensorObj y z)⟩
  unit_tensor_obj : ∀ (X : M.Obj) (x : F.obj X),
    (⟨M.tensor M.unit X, tensorObj unitElem x⟩ : Σ A : M.Obj, F.obj A) = ⟨X, x⟩
  tensor_unit_obj : ∀ (X : M.Obj) (x : F.obj X),
    (⟨M.tensor X M.unit, tensorObj x unitElem⟩ : Σ A : M.Obj, F.obj A) = ⟨X, x⟩

/-- A lax monoidal structure on a covariant functor `F : M → Type`. -/
structure LaxMonoidalCoPresheaf (M : StrictMonCat) (F : CoPresheaf M) where
  e : F.obj M.unit
  μ : ∀ (X Y : M.Obj), F.obj X → F.obj Y → F.obj (M.tensor X Y)
  μ_nat : ∀ {X' X Y' Y : M.Obj} (f : M.Hom X' X) (g : M.Hom Y' Y)
    (x' : F.obj X') (y' : F.obj Y'),
    F.map (M.tensorMap f g) (μ X' Y' x' y') = μ X Y (F.map f x') (F.map g y')
  μ_assoc : ∀ (X Y Z : M.Obj) (x : F.obj X) (y : F.obj Y) (z : F.obj Z),
    (M.tensor_assoc X Y Z) ▸ μ (M.tensor X Y) Z (μ X Y x y) z =
      μ X (M.tensor Y Z) x (μ Y Z y z)
  μ_left_unit : ∀ (X : M.Obj) (x : F.obj X),
    (M.unit_tensor X) ▸ μ M.unit X e x = x
  μ_right_unit : ∀ (X : M.Obj) (x : F.obj X),
    (M.tensor_unit X) ▸ μ X M.unit x e = x

/-- A strict monoidal structure on the discrete opfibration `∫_op F → M` strictly lifting `M`. -/
structure StrictMonoidalOpFibLift (M : StrictMonCat) (F : CoPresheaf M) where
  unitElem : F.obj M.unit
  tensorObj : ∀ {X Y : M.Obj}, F.obj X → F.obj Y → F.obj (M.tensor X Y)
  tensorMor_closed : ∀ {X' X Y' Y : M.Obj}
    {x' : F.obj X'} {x : F.obj X} {y' : F.obj Y'} {y : F.obj Y}
    (f : M.Hom X' X) (g : M.Hom Y' Y),
    F.map f x' = x → F.map g y' = y →
    F.map (M.tensorMap f g) (tensorObj x' y') = tensorObj x y
  tensor_assoc_obj : ∀ (X Y Z : M.Obj) (x : F.obj X) (y : F.obj Y) (z : F.obj Z),
    (⟨M.tensor (M.tensor X Y) Z, tensorObj (tensorObj x y) z⟩ : Σ A : M.Obj, F.obj A) =
      ⟨M.tensor X (M.tensor Y Z), tensorObj x (tensorObj y z)⟩
  unit_tensor_obj : ∀ (X : M.Obj) (x : F.obj X),
    (⟨M.tensor M.unit X, tensorObj unitElem x⟩ : Σ A : M.Obj, F.obj A) = ⟨X, x⟩
  tensor_unit_obj : ∀ (X : M.Obj) (x : F.obj X),
    (⟨M.tensor X M.unit, tensorObj x unitElem⟩ : Σ A : M.Obj, F.obj A) = ⟨X, x⟩

/-- A monoid structure on a type `A`. -/
structure MonoidData (A : Type) where
  one : A
  mul : A → A → A
  mul_assoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : A, mul one a = a
  mul_one : ∀ a : A, mul a one = a

/-- A monad on a small category `C`, i.e. a monoid object in `[C, C]`. -/
structure MonadOn (C : SmallCat) where
  T : EndoFunctor C
  η : EndoNatTrans (endoId C) T
  m : EndoNatTrans (endoComp T T) T
  assoc : endoNatComp (endoNatHComp m (endoNatId T)) m =
          endoNatComp (endoNatHComp (endoNatId T) m) m
  left_unit : endoNatComp (endoNatHComp η (endoNatId T)) m = endoNatId T
  right_unit : endoNatComp (endoNatHComp (endoNatId T) η) m = endoNatId T

/-- A comonad on a small category `C`, i.e. a comonoid object in `[C, C]`. -/
structure ComonadOn (C : SmallCat) where
  W : EndoFunctor C
  ε : EndoNatTrans W (endoId C)
  δ : EndoNatTrans W (endoComp W W)
  coassoc : endoNatComp δ (endoNatHComp δ (endoNatId W)) =
            endoNatComp δ (endoNatHComp (endoNatId W) δ)
  left_counit : endoNatComp δ (endoNatHComp ε (endoNatId W)) = endoNatId W
  right_counit : endoNatComp δ (endoNatHComp (endoNatId W) ε) = endoNatId W

/-- The walking arrow category `0 → 1` (`false ≤ true`). -/
def arrowCat : SmallCat where
  Obj := Bool
  Hom := fun a b =>
    match a, b with
    | true, false => PEmpty
    | _, _ => PUnit
  id := fun a => match a with | false => PUnit.unit | true => PUnit.unit
  comp := fun {X Y Z} f g =>
    match X, Y, Z, f, g with
    | false, false, false, _, _ => PUnit.unit
    | false, false, true, _, _ => PUnit.unit
    | false, true, true, _, _ => PUnit.unit
    | true, true, true, _, _ => PUnit.unit
  id_comp := fun {X Y} f => by cases X <;> cases Y <;> cases f <;> rfl
  comp_id := fun {X Y} f => by cases X <;> cases Y <;> cases f <;> rfl
  comp_assoc := fun {W X Y Z} f g h => by
    cases W <;> cases X <;> cases Y <;> cases Z <;> cases f <;> cases g <;> cases h <;> rfl

/-- Non-trivial idempotent monad `b ↦ true` on `arrowCat`. -/
def constTrueEndo : EndoFunctor arrowCat where
  obj := fun _ => true
  map := fun _ => PUnit.unit
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def constTrueMonad : MonadOn arrowCat where
  T := constTrueEndo
  η :=
    { app := fun b => match b with | false => PUnit.unit | true => PUnit.unit
      naturality := fun {X Y} f => by cases X <;> cases Y <;> cases f <;> rfl }
  m :=
    { app := fun _ => PUnit.unit
      naturality := fun {X Y} f => by cases X <;> cases Y <;> cases f <;> rfl }
  assoc := rfl
  left_unit := rfl
  right_unit := rfl

/-- Non-trivial idempotent comonad `b ↦ false` on `arrowCat`. -/
def constFalseEndo : EndoFunctor arrowCat where
  obj := fun _ => false
  map := fun _ => PUnit.unit
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def constFalseComonad : ComonadOn arrowCat where
  W := constFalseEndo
  ε :=
    { app := fun b => match b with | false => PUnit.unit | true => PUnit.unit
      naturality := fun {X Y} f => by cases X <;> cases Y <;> cases f <;> rfl }
  δ :=
    { app := fun _ => PUnit.unit
      naturality := fun {X Y} f => by cases X <;> cases Y <;> cases f <;> rfl }
  coassoc := rfl
  left_counit := rfl
  right_counit := rfl

/-- Constant `Nat`-valued covariant functor on `[arrowCat, arrowCat]`. -/
def natCoPresheaf : CoPresheaf (EndMonCat arrowCat) where
  obj := fun _ => Nat
  map := fun _ n => n
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Discrete 2-object category `boolCat`. -/
def boolCat : SmallCat where
  Obj := Bool
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun f g => ⟨f.down.trans g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- A presheaf on `[boolCat, boolCat]` that is nonempty on `id`, `not`, and `constFalse`,
yet empty on `constTrue` (`not ∘ constFalse`), obstructing any monoidal lift. -/
def brokenPresheaf : Presheaf (EndMonCat boolCat) where
  obj := fun F => PLift (¬ (F.obj false = true ∧ F.obj true = true))
  map := fun α x =>
    ⟨fun ⟨h0, h1⟩ => x.down ⟨(α.app false).down.symm.trans h0, (α.app true).down.symm.trans h1⟩⟩
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Main theorem for MathOverflow #346012:
1. Monoidal discrete fibrations over any strict monoidal category `M` correspond bijectively to
   lax monoidal presheaves `M^op → Type`.
2. Monoidal discrete opfibrations over `M` correspond bijectively to lax monoidal covariant
   functors `M → Type`.
3. Over `M = [C, C]`, a monoidal discrete opfibration maps every monad on `C` to a monoid in
   `Type`, and a monoidal discrete fibration maps every comonad on `C` to a monoid in `Type`.
4. Concrete non-degenerate positive and negative witnesses on `arrowCat` and `boolCat`. -/
theorem main :
    (∀ (M : StrictMonCat) (F : Presheaf M),
      Nonempty (StrictMonoidalFibLift M F ≃ LaxMonoidalPresheaf M F)) ∧
    (∀ (M : StrictMonCat) (F : CoPresheaf M),
      Nonempty (StrictMonoidalOpFibLift M F ≃ LaxMonoidalCoPresheaf M F)) ∧
    (∀ (C : SmallCat) (F : CoPresheaf (EndMonCat C)),
      StrictMonoidalOpFibLift (EndMonCat C) F →
      ∀ (T : MonadOn C), Nonempty (MonoidData (F.obj T.T))) ∧
    (∀ (C : SmallCat) (F : Presheaf (EndMonCat C)),
      StrictMonoidalFibLift (EndMonCat C) F →
      ∀ (W : ComonadOn C), Nonempty (MonoidData (F.obj W.W))) ∧
    ((constTrueMonad.T.obj false ≠ false ∧
      constFalseComonad.W.obj true ≠ true ∧
      ∃ (_ : StrictMonoidalOpFibLift (EndMonCat arrowCat) natCoPresheaf)
        (M : MonoidData (natCoPresheaf.obj constTrueMonad.T)),
        M.one ≠ (1 : Nat) ∧ M.mul (1 : Nat) (1 : Nat) ≠ (1 : Nat)) ∧
     (Nonempty (brokenPresheaf.obj (endoId boolCat)) ∧
      (StrictMonoidalFibLift (EndMonCat boolCat) brokenPresheaf → False) ∧
      (LaxMonoidalPresheaf (EndMonCat boolCat) brokenPresheaf → False))) := by
  sorry

end OMA.S_mo_346012
