import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_362426

/-!
# Mixed Distributive Laws `!? -> ?!` and Mixed Kleisli Categories (`mo-362426`)

Given a comonad `!` (`Comonad`) and a monad `?` (`MonadData`) on a category `C`,
a mixed distributive law `lam : !(?A) -> ?(!A)` (Beck / Power-Watanabe):
1. Induces a mixed Kleisli category `MK(lam)` whose morphisms `A -> B` are
   morphisms `!A -> ?B` in `C`, together with canonical identity-on-objects
   functors from `C`, the co-Kleisli category `C_!`, and the Kleisli category `C_?`.
2. Corresponds bijectively (via explicit canonical `Equiv`) to liftings of the
   comonad `!` to the Kleisli category `C_?`, with co-Kleisli composition matching `MK(lam)`.
3. Corresponds bijectively (via explicit canonical `Equiv`) to liftings of the
   monad `?` to the co-Kleisli category `C_!`, with Kleisli composition matching `MK(lam)`.
4. On an involutive (`*`-autonomous-style) category `C` with De Morgan dual monad
   `?A = (!A^perp)^perp`, `lam` is self-dual iff the De Morgan transpose gives a
   contravariant involution on `MK(lam)`.
5. Admits a non-degenerate self-dual witness (`swapDistLaw` on `relCat` with `boolComonad`).
6. Admits a non-degenerate negative witness (`idLam` on `relCat` with `boolComonad`),
   violating both the distributive law axioms and the mixed Kleisli left-identity law.
-/

/-! ### 1. Categories, Isomorphisms, Comonads, and Monads -/

structure SmallCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

structure CatIso (C : SmallCat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id X
  inv_hom : C.comp inv hom = C.id Y

structure Comonad (C : SmallCat) where
  obj : C.Obj → C.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = C.comp (map f) (map g)
  eps : ∀ X : C.Obj, C.Hom (obj X) X
  delta : ∀ X : C.Obj, C.Hom (obj X) (obj (obj X))
  eps_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (map f) (eps Y) = C.comp (eps X) f
  delta_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (map f) (delta Y) = C.comp (delta X) (map (map f))
  counit_left : ∀ X : C.Obj, C.comp (delta X) (eps (obj X)) = C.id (obj X)
  counit_right : ∀ X : C.Obj, C.comp (delta X) (map (eps X)) = C.id (obj X)
  coassoc : ∀ X : C.Obj,
    C.comp (delta X) (delta (obj X)) = C.comp (delta X) (map (delta X))

structure MonadData (C : SmallCat) where
  obj : C.Obj → C.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = C.comp (map f) (map g)
  eta : ∀ X : C.Obj, C.Hom X (obj X)
  mul : ∀ X : C.Obj, C.Hom (obj (obj X)) (obj X)
  eta_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp f (eta Y) = C.comp (eta X) (map f)
  mul_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (map (map f)) (mul Y) = C.comp (mul X) (map f)
  unit_left : ∀ X : C.Obj, C.comp (eta (obj X)) (mul X) = C.id (obj X)
  unit_right : ∀ X : C.Obj, C.comp (map (eta X)) (mul X) = C.id (obj X)
  assoc : ∀ X : C.Obj,
    C.comp (mul (obj X)) (mul X) = C.comp (map (mul X)) (mul X)

/-! ### 2. Mixed Distributive Laws `!? -> ?!` and Mixed Kleisli Operations -/

def IsMixedDistLaw {C : SmallCat} (B : Comonad C) (W : MonadData C)
    (lam : ∀ X : C.Obj, C.Hom (B.obj (W.obj X)) (W.obj (B.obj X))) : Prop :=
  (∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (B.map (W.map f)) (lam Y) = C.comp (lam X) (W.map (B.map f))) ∧
  (∀ X : C.Obj, C.comp (B.map (W.eta X)) (lam X) = W.eta (B.obj X)) ∧
  (∀ X : C.Obj, C.comp (lam X) (W.map (B.eps X)) = B.eps (W.obj X)) ∧
  (∀ X : C.Obj,
    C.comp (B.map (W.mul X)) (lam X) =
      C.comp (lam (W.obj X)) (C.comp (W.map (lam X)) (W.mul (B.obj X)))) ∧
  (∀ X : C.Obj,
    C.comp (lam X) (W.map (B.delta X)) =
      C.comp (B.delta (W.obj X)) (C.comp (B.map (lam X)) (lam (B.obj X))))

structure MixedDistLaw {C : SmallCat} (B : Comonad C) (W : MonadData C) where
  lam : ∀ X : C.Obj, C.Hom (B.obj (W.obj X)) (W.obj (B.obj X))
  lam_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (B.map (W.map f)) (lam Y) = C.comp (lam X) (W.map (B.map f))
  lam_unit : ∀ X : C.Obj, C.comp (B.map (W.eta X)) (lam X) = W.eta (B.obj X)
  lam_counit : ∀ X : C.Obj, C.comp (lam X) (W.map (B.eps X)) = B.eps (W.obj X)
  lam_mul : ∀ X : C.Obj,
    C.comp (B.map (W.mul X)) (lam X) =
      C.comp (lam (W.obj X)) (C.comp (W.map (lam X)) (W.mul (B.obj X)))
  lam_comul : ∀ X : C.Obj,
    C.comp (lam X) (W.map (B.delta X)) =
      C.comp (B.delta (W.obj X)) (C.comp (B.map (lam X)) (lam (B.obj X)))

def kleisliId {C : SmallCat} (W : MonadData C) (X : C.Obj) :
    C.Hom X (W.obj X) :=
  W.eta X

def kleisliComp {C : SmallCat} (W : MonadData C) {X Y Z : C.Obj}
    (f : C.Hom X (W.obj Y)) (g : C.Hom Y (W.obj Z)) : C.Hom X (W.obj Z) :=
  C.comp f (C.comp (W.map g) (W.mul Z))

def coKleisliId {C : SmallCat} (B : Comonad C) (X : C.Obj) :
    C.Hom (B.obj X) X :=
  B.eps X

def coKleisliComp {C : SmallCat} (B : Comonad C) {X Y Z : C.Obj}
    (f : C.Hom (B.obj X) Y) (g : C.Hom (B.obj Y) Z) : C.Hom (B.obj X) Z :=
  C.comp (B.delta X) (C.comp (B.map f) g)

def rawMixedId {C : SmallCat} (B : Comonad C) (W : MonadData C) (X : C.Obj) :
    C.Hom (B.obj X) (W.obj X) :=
  C.comp (B.eps X) (W.eta X)

def rawMixedComp {C : SmallCat} (B : Comonad C) (W : MonadData C)
    (lam : ∀ X : C.Obj, C.Hom (B.obj (W.obj X)) (W.obj (B.obj X)))
    {X Y Z : C.Obj} (f : C.Hom (B.obj X) (W.obj Y)) (g : C.Hom (B.obj Y) (W.obj Z)) :
    C.Hom (B.obj X) (W.obj Z) :=
  C.comp (B.delta X)
    (C.comp (B.map f) (C.comp (lam Y) (C.comp (W.map g) (W.mul Z))))

def baseToMixed {C : SmallCat} (B : Comonad C) (W : MonadData C)
    {X Y : C.Obj} (f : C.Hom X Y) : C.Hom (B.obj X) (W.obj Y) :=
  C.comp (B.eps X) (C.comp f (W.eta Y))

def coKleisliToMixed {C : SmallCat} (B : Comonad C) (W : MonadData C)
    {X Y : C.Obj} (f : C.Hom (B.obj X) Y) : C.Hom (B.obj X) (W.obj Y) :=
  C.comp f (W.eta Y)

def kleisliToMixed {C : SmallCat} (B : Comonad C) (W : MonadData C)
    {X Y : C.Obj} (f : C.Hom X (W.obj Y)) : C.Hom (B.obj X) (W.obj Y) :=
  C.comp (B.eps X) f

/-! ### 3. Liftings to Kleisli and Co-Kleisli Categories -/

structure KleisliComonadLifting {C : SmallCat} (B : Comonad C) (W : MonadData C) where
  lmap : ∀ {X Y : C.Obj}, C.Hom X (W.obj Y) → C.Hom (B.obj X) (W.obj (B.obj Y))
  lmap_id : ∀ X : C.Obj, lmap (kleisliId W X) = kleisliId W (B.obj X)
  lmap_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X (W.obj Y)) (g : C.Hom Y (W.obj Z)),
    lmap (kleisliComp W f g) = kleisliComp W (lmap f) (lmap g)
  lmap_extend : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    lmap (C.comp f (W.eta Y)) = C.comp (B.map f) (W.eta (B.obj Y))
  eps_nat : ∀ {X Y : C.Obj} (f : C.Hom X (W.obj Y)),
    kleisliComp W (lmap f) (C.comp (B.eps Y) (W.eta Y)) =
      kleisliComp W (C.comp (B.eps X) (W.eta X)) f
  delta_nat : ∀ {X Y : C.Obj} (f : C.Hom X (W.obj Y)),
    kleisliComp W (lmap f) (C.comp (B.delta Y) (W.eta (B.obj (B.obj Y)))) =
      kleisliComp W (C.comp (B.delta X) (W.eta (B.obj (B.obj X)))) (lmap (lmap f))

structure CoKleisliMonadLifting {C : SmallCat} (B : Comonad C) (W : MonadData C) where
  lmap : ∀ {X Y : C.Obj}, C.Hom (B.obj X) Y → C.Hom (B.obj (W.obj X)) (W.obj Y)
  lmap_id : ∀ X : C.Obj, lmap (coKleisliId B X) = coKleisliId B (W.obj X)
  lmap_comp : ∀ {X Y Z : C.Obj} (f : C.Hom (B.obj X) Y) (g : C.Hom (B.obj Y) Z),
    lmap (coKleisliComp B f g) = coKleisliComp B (lmap f) (lmap g)
  lmap_extend : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    lmap (C.comp (B.eps X) f) = C.comp (B.eps (W.obj X)) (W.map f)
  eta_nat : ∀ {X Y : C.Obj} (f : C.Hom (B.obj X) Y),
    coKleisliComp B f (C.comp (B.eps Y) (W.eta Y)) =
      coKleisliComp B (C.comp (B.eps X) (W.eta X)) (lmap f)
  mul_nat : ∀ {X Y : C.Obj} (f : C.Hom (B.obj X) Y),
    coKleisliComp B (lmap (lmap f)) (C.comp (B.eps (W.obj (W.obj Y))) (W.mul Y)) =
      coKleisliComp B (C.comp (B.eps (W.obj (W.obj X))) (W.mul X)) (lmap f)

def kleisliLiftingToLam {C : SmallCat} {B : Comonad C} {W : MonadData C}
    (L : KleisliComonadLifting B W) (X : C.Obj) :
    C.Hom (B.obj (W.obj X)) (W.obj (B.obj X)) :=
  L.lmap (C.id (W.obj X))

def distLawToKleisliLmap {C : SmallCat} {B : Comonad C} {W : MonadData C}
    (D : MixedDistLaw B W) {X Y : C.Obj} (f : C.Hom X (W.obj Y)) :
    C.Hom (B.obj X) (W.obj (B.obj Y)) :=
  C.comp (B.map f) (D.lam Y)

def coKleisliLiftingToLam {C : SmallCat} {B : Comonad C} {W : MonadData C}
    (L : CoKleisliMonadLifting B W) (X : C.Obj) :
    C.Hom (B.obj (W.obj X)) (W.obj (B.obj X)) :=
  L.lmap (C.id (B.obj X))

def distLawToCoKleisliLmap {C : SmallCat} {B : Comonad C} {W : MonadData C}
    (D : MixedDistLaw B W) {X Y : C.Obj} (f : C.Hom (B.obj X) Y) :
    C.Hom (B.obj (W.obj X)) (W.obj Y) :=
  C.comp (D.lam X) (W.map f)

/-! ### 4. Involutive Categories, De Morgan Dual Monad, and Self-Dual Distributive Laws -/

structure InvolutiveCat extends SmallCat where
  dualObj : Obj → Obj
  dualHom : ∀ {X Y : Obj}, Hom X Y → Hom (dualObj Y) (dualObj X)
  dual_id : ∀ X : Obj, dualHom (id X) = id (dualObj X)
  dual_comp : ∀ {X Y Z : Obj} (f : Hom X Y) (g : Hom Y Z),
    dualHom (comp f g) = comp (dualHom g) (dualHom f)
  dn : ∀ X : Obj, CatIso toSmallCat X (dualObj (dualObj X))
  dn_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp f (dn Y).hom = comp (dn X).hom (dualHom (dualHom f))
  dn_dual : ∀ X : Obj, dualHom (dn X).hom = (dn (dualObj X)).inv

abbrev dualMonadObj (C : InvolutiveCat) (B : Comonad C.toSmallCat) (X : C.Obj) :
    C.Obj :=
  C.dualObj (B.obj (C.dualObj X))

def dualMonadMap (C : InvolutiveCat) (B : Comonad C.toSmallCat)
    {X Y : C.Obj} (f : C.Hom X Y) :
    C.Hom (dualMonadObj C B X) (dualMonadObj C B Y) :=
  C.dualHom (B.map (C.dualHom f))

def dualMonadEta (C : InvolutiveCat) (B : Comonad C.toSmallCat) (X : C.Obj) :
    C.Hom X (dualMonadObj C B X) :=
  C.comp (C.dn X).hom (C.dualHom (B.eps (C.dualObj X)))

def dualMonadMul (C : InvolutiveCat) (B : Comonad C.toSmallCat) (X : C.Obj) :
    C.Hom (dualMonadObj C B (dualMonadObj C B X)) (dualMonadObj C B X) :=
  C.dualHom (C.comp (B.delta (C.dualObj X)) (B.map (C.dn (B.obj (C.dualObj X))).hom))

def dualMonadData (C : InvolutiveCat) (B : Comonad C.toSmallCat) :
    MonadData C.toSmallCat where
  obj := dualMonadObj C B
  map := dualMonadMap C B
  map_id := fun X => by
    unfold dualMonadMap
    rw [C.dual_id, B.map_id, C.dual_id]
  map_comp := fun f g => by
    unfold dualMonadMap
    rw [C.dual_comp, B.map_comp, C.dual_comp]
  eta := dualMonadEta C B
  mul := dualMonadMul C B
  eta_nat := fun {X Y} f => by
    unfold dualMonadEta dualMonadMap
    rw [← C.comp_assoc, C.dn_nat, C.comp_assoc, ← C.dual_comp, ← B.eps_nat, C.dual_comp,
      ← C.comp_assoc]
  mul_nat := fun {X Y} f => by
    unfold dualMonadMul dualMonadMap
    rw [← C.dual_comp, ← C.dual_comp, C.comp_assoc, ← B.map_comp,
      ← C.comp_assoc (B.map _), B.delta_nat, C.comp_assoc, ← B.map_comp]
    apply congrArg C.dualHom
    apply congrArg (C.comp (B.delta (C.dualObj Y)))
    apply congrArg B.map
    exact (C.dn_nat (B.map (C.dualHom f))).symm
  unit_left := fun X => by
    unfold dualMonadEta dualMonadMul dualMonadObj
    have hdn : (C.dn (C.dualObj (B.obj (C.dualObj X)))).hom =
        C.dualHom (C.dn (B.obj (C.dualObj X))).inv := by
      have h1 : C.comp (C.dn (C.dualObj (B.obj (C.dualObj X)))).inv
          (C.dualHom (C.dn (B.obj (C.dualObj X))).inv) = C.id _ := by
        rw [← C.dn_dual, ← C.dual_comp, (C.dn _).inv_hom, C.dual_id]
      calc
        (C.dn (C.dualObj (B.obj (C.dualObj X)))).hom
            = C.comp (C.dn _).hom (C.id _) := (C.comp_id _).symm
        _ = C.comp (C.dn _).hom (C.comp (C.dn _).inv (C.dualHom (C.dn _).inv)) := by rw [h1]
        _ = C.comp (C.comp (C.dn _).hom (C.dn _).inv) (C.dualHom (C.dn _).inv) :=
              (C.comp_assoc _ _ _).symm
        _ = C.dualHom (C.dn (B.obj (C.dualObj X))).inv := by rw [(C.dn _).hom_inv, C.id_comp]
    rw [hdn, ← C.dual_comp, ← C.dual_comp, C.comp_assoc,
      ← C.comp_assoc (B.map (C.dn _).hom), B.eps_nat, C.comp_assoc,
      (C.dn _).hom_inv, C.comp_id, B.counit_left, C.dual_id]
  unit_right := fun X => by
    unfold dualMonadEta dualMonadMul dualMonadMap
    rw [← C.dual_comp, C.dual_comp (C.dn X).hom, C.comp_assoc, ← B.map_comp,
      ← C.comp_assoc (C.dn (B.obj (C.dualObj X))).hom, ← C.dn_nat,
      C.comp_assoc, C.dn_dual, (C.dn (C.dualObj X)).hom_inv, C.comp_id,
      B.counit_right, C.dual_id]
  assoc := fun X => by
    unfold dualMonadMul dualMonadMap
    rw [← C.dual_comp, ← C.dual_comp, C.comp_assoc, ← C.comp_assoc (B.map (C.dn _).hom),
      B.delta_nat, C.comp_assoc (B.delta (B.obj (C.dualObj X))),
      ← C.comp_assoc (B.delta (C.dualObj X)) (B.delta _), B.coassoc,
      C.comp_assoc, C.comp_assoc, ← B.map_comp, ← B.map_comp, ← B.map_comp,
      ← C.dn_nat (C.comp (B.delta (C.dualObj X)) (B.map (C.dn (B.obj (C.dualObj X))).hom)),
      C.comp_assoc]

def mixedKleisliDual (C : InvolutiveCat) (B : Comonad C.toSmallCat)
    {X Y : C.Obj} (f : C.Hom (B.obj X) (dualMonadObj C B Y)) :
    C.Hom (B.obj (C.dualObj Y)) (dualMonadObj C B (C.dualObj X)) :=
  C.comp (C.dn (B.obj (C.dualObj Y))).hom
    (C.comp (C.dualHom f) (C.dualHom (B.map (C.dn X).inv)))

def lamDual (C : InvolutiveCat) (B : Comonad C.toSmallCat)
    (lam : ∀ X : C.Obj, C.Hom (B.obj (dualMonadObj C B X)) (dualMonadObj C B (B.obj X)))
    (X : C.Obj) :
    C.Hom (B.obj (dualMonadObj C B X)) (dualMonadObj C B (B.obj X)) :=
  C.comp (C.dn (B.obj (dualMonadObj C B X))).hom
    (C.comp (C.dualHom (lam (C.dualObj X)))
      (C.dualHom (B.map (C.dualHom (B.map (C.dn X).inv)))))

def IsSelfDualDistLaw (C : InvolutiveCat) (B : Comonad C.toSmallCat)
    (lam : ∀ X : C.Obj, C.Hom (B.obj (dualMonadObj C B X)) (dualMonadObj C B (B.obj X))) : Prop :=
  ∀ X : C.Obj, lamDual C B lam X = lam X

/-! ### 5. Concrete Positive and Negative Witnesses on `relCat` -/

def relCat : InvolutiveCat where
  Obj := Type
  Hom := fun X Y => X → Y → Prop
  id := fun _ x y => x = y
  comp := fun R S x z => ∃ y, R x y ∧ S y z
  id_comp := fun R => by
    funext x y
    apply propext
    exact ⟨fun ⟨z, hz, h⟩ => hz ▸ h, fun h => ⟨x, rfl, h⟩⟩
  comp_id := fun R => by
    funext x y
    apply propext
    exact ⟨fun ⟨z, h, hz⟩ => hz ▸ h, fun h => ⟨y, h, rfl⟩⟩
  comp_assoc := fun R S T => by
    funext w z
    apply propext
    exact ⟨fun ⟨y, ⟨x, h1, h2⟩, h3⟩ => ⟨x, h1, y, h2, h3⟩,
           fun ⟨x, h1, y, h2, h3⟩ => ⟨y, ⟨x, h1, h2⟩, h3⟩⟩
  dualObj := fun X => X
  dualHom := fun R y x => R x y
  dual_id := fun _ => by
    funext x y
    apply propext
    exact ⟨Eq.symm, Eq.symm⟩
  dual_comp := fun R S => by
    funext z x
    apply propext
    exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩⟩
  dn := fun X =>
    { hom := fun x y => x = y
      inv := fun x y => x = y
      hom_inv := by
        funext x y
        apply propext
        exact ⟨fun ⟨z, h1, h2⟩ => h1.trans h2, fun h => ⟨x, rfl, h⟩⟩
      inv_hom := by
        funext x y
        apply propext
        exact ⟨fun ⟨z, h1, h2⟩ => h1.trans h2, fun h => ⟨x, rfl, h⟩⟩ }
  dn_nat := fun R => by
    funext x y
    apply propext
    exact ⟨fun ⟨z, h1, h2⟩ => ⟨x, rfl, h2 ▸ h1⟩, fun ⟨z, h1, h2⟩ => ⟨y, h1 ▸ h2, rfl⟩⟩
  dn_dual := fun _ => by
    funext x y
    apply propext
    exact ⟨Eq.symm, Eq.symm⟩

def boolComonad : Comonad relCat.toSmallCat where
  obj := fun X => Bool × X
  map := fun R p q => p.1 = q.1 ∧ R p.2 q.2
  map_id := fun _ => by
    funext ⟨b1, x1⟩ ⟨b2, x2⟩
    apply propext
    exact ⟨fun ⟨hb, hx⟩ => by cases hb; cases hx; rfl,
           fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  map_comp := fun R S => by
    funext ⟨b1, x1⟩ ⟨b3, x3⟩
    apply propext
    exact ⟨fun ⟨hb, y, h1, h2⟩ => ⟨(b1, y), ⟨rfl, h1⟩, ⟨hb, h2⟩⟩,
           fun ⟨⟨b2, y⟩, ⟨hb1, h1⟩, ⟨hb2, h2⟩⟩ => ⟨hb1.trans hb2, y, h1, h2⟩⟩
  eps := fun _ p x => p.2 = x
  delta := fun _ p q => p.1 = q.1 ∧ p.1 = q.2.1 ∧ p.2 = q.2.2
  eps_nat := fun R => by
    funext ⟨b, x⟩ y
    apply propext
    exact ⟨fun ⟨⟨b', x'⟩, ⟨_, hR⟩, hx⟩ => ⟨x, rfl, hx ▸ hR⟩,
           fun ⟨x', hx, hR⟩ => ⟨(b, y), ⟨rfl, hx ▸ hR⟩, rfl⟩⟩
  delta_nat := fun R => by
    funext ⟨b1, x1⟩ ⟨b2, b3, x3⟩
    apply propext
    exact ⟨fun ⟨⟨b', x'⟩, ⟨hb, hR⟩, h1, h2, hx⟩ =>
             ⟨(b1, (b1, x1)), ⟨rfl, rfl, rfl⟩, hb.trans h1, hb.trans h2, hx ▸ hR⟩,
           fun ⟨⟨b', b'', x'⟩, ⟨h1, h2, hx⟩, hb1, hb2, hR⟩ =>
             ⟨(b2, x3), ⟨h1.trans hb1, hx ▸ hR⟩, rfl, (h1.trans hb1).symm.trans (h2.trans hb2), rfl⟩⟩
  counit_left := fun _ => by
    funext ⟨b1, x1⟩ ⟨b2, x2⟩
    apply propext
    exact ⟨fun ⟨⟨_, b', x'⟩, ⟨_, h2, hx⟩, hq⟩ => by
             cases hq; cases h2; cases hx; rfl,
           fun h => by cases h; exact ⟨(b1, (b1, x1)), ⟨rfl, rfl, rfl⟩, rfl⟩⟩
  counit_right := fun _ => by
    funext ⟨b1, x1⟩ ⟨b2, x2⟩
    apply propext
    exact ⟨fun ⟨⟨b', b'', x'⟩, ⟨h1, _, hx⟩, hb, hy⟩ => by
             cases h1; cases hb; cases hx; cases hy; rfl,
           fun h => by cases h; exact ⟨(b1, (b1, x1)), ⟨rfl, rfl, rfl⟩, rfl, rfl⟩⟩
  coassoc := fun _ => by
    funext ⟨b1, x1⟩ ⟨b2, b3, b4, x4⟩
    apply propext
    exact ⟨fun ⟨⟨b', b'', x'⟩, ⟨h1, h2, hx⟩, k1, k2, kx⟩ => by
             cases k1; cases k2; cases kx; cases h1; cases h2; cases hx
             exact ⟨(b1, (b1, x1)), ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
           fun ⟨⟨b', b'', x'⟩, ⟨h1, h2, hx⟩, k1, k2, k3, kx⟩ => by
             cases h1; cases h2; cases hx; cases k1; cases k2; cases k3; cases kx
             exact ⟨(b1, (b1, x1)), ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩⟩

def swapLam (X : relCat.Obj) :
    relCat.Hom (boolComonad.obj (dualMonadObj relCat boolComonad X))
      (dualMonadObj relCat boolComonad (boolComonad.obj X)) :=
  fun p q => p.1 = q.2.1 ∧ p.2.1 = q.1 ∧ p.2.2 = q.2.2

def idLam (X : relCat.Obj) :
    relCat.Hom (boolComonad.obj (dualMonadObj relCat boolComonad X))
      (dualMonadObj relCat boolComonad (boolComonad.obj X)) :=
  relCat.id _

/-! ### 6. Main Theorem -/

theorem main :
    -- Part 1: Mixed Kleisli category laws and canonical embeddings from C, C_!, C_?
    (∀ (C : SmallCat) (B : Comonad C) (W : MonadData C) (D : MixedDistLaw B W),
      (∀ {X Y : C.Obj} (f : C.Hom (B.obj X) (W.obj Y)),
        rawMixedComp B W D.lam (rawMixedId B W X) f = f) ∧
      (∀ {X Y : C.Obj} (f : C.Hom (B.obj X) (W.obj Y)),
        rawMixedComp B W D.lam f (rawMixedId B W Y) = f) ∧
      (∀ {W' X Y Z : C.Obj} (f : C.Hom (B.obj W') (W.obj X))
          (g : C.Hom (B.obj X) (W.obj Y)) (h : C.Hom (B.obj Y) (W.obj Z)),
        rawMixedComp B W D.lam (rawMixedComp B W D.lam f g) h =
          rawMixedComp B W D.lam f (rawMixedComp B W D.lam g h)) ∧
      (∀ X : C.Obj, coKleisliToMixed B W (coKleisliId B X) = rawMixedId B W X) ∧
      (∀ {X Y Z : C.Obj} (f : C.Hom (B.obj X) Y) (g : C.Hom (B.obj Y) Z),
        coKleisliToMixed B W (coKleisliComp B f g) =
          rawMixedComp B W D.lam (coKleisliToMixed B W f) (coKleisliToMixed B W g)) ∧
      (∀ X : C.Obj, kleisliToMixed B W (kleisliId W X) = rawMixedId B W X) ∧
      (∀ {X Y Z : C.Obj} (f : C.Hom X (W.obj Y)) (g : C.Hom Y (W.obj Z)),
        kleisliToMixed B W (kleisliComp W f g) =
          rawMixedComp B W D.lam (kleisliToMixed B W f) (kleisliToMixed B W g)) ∧
      (∀ {X Y : C.Obj} (f : C.Hom X Y),
        coKleisliToMixed B W (C.comp (B.eps X) f) = baseToMixed B W f ∧
        kleisliToMixed B W (C.comp f (W.eta Y)) = baseToMixed B W f)) ∧
    -- Part 2: Canonical Equiv between mixed distributive laws and Kleisli comonad liftings
    (∀ (C : SmallCat) (B : Comonad C) (W : MonadData C),
      ∃ e : MixedDistLaw B W ≃ KleisliComonadLifting B W,
        (∀ (D : MixedDistLaw B W) {X Y : C.Obj} (f : C.Hom X (W.obj Y)),
          (e D).lmap f = distLawToKleisliLmap D f) ∧
        (∀ (L : KleisliComonadLifting B W) (X : C.Obj),
          (e.symm L).lam X = kleisliLiftingToLam L X) ∧
        (∀ (D : MixedDistLaw B W) {X Y Z : C.Obj}
            (f : C.Hom (B.obj X) (W.obj Y)) (g : C.Hom (B.obj Y) (W.obj Z)),
          kleisliComp W (kleisliComp W (C.comp (B.delta X) (W.eta (B.obj (B.obj X)))) ((e D).lmap f)) g =
            rawMixedComp B W D.lam f g)) ∧
    -- Part 3: Canonical Equiv between mixed distributive laws and co-Kleisli monad liftings
    (∀ (C : SmallCat) (B : Comonad C) (W : MonadData C),
      ∃ e : MixedDistLaw B W ≃ CoKleisliMonadLifting B W,
        (∀ (D : MixedDistLaw B W) {X Y : C.Obj} (f : C.Hom (B.obj X) Y),
          (e D).lmap f = distLawToCoKleisliLmap D f) ∧
        (∀ (L : CoKleisliMonadLifting B W) (X : C.Obj),
          (e.symm L).lam X = coKleisliLiftingToLam L X) ∧
        (∀ (D : MixedDistLaw B W) {X Y Z : C.Obj}
            (f : C.Hom (B.obj X) (W.obj Y)) (g : C.Hom (B.obj Y) (W.obj Z)),
          coKleisliComp B f (coKleisliComp B ((e D).lmap g) (C.comp (B.eps (W.obj (W.obj Z))) (W.mul Z))) =
            rawMixedComp B W D.lam f g)) ∧
    -- Part 4: Self-duality of lam iff De Morgan transpose is a contravariant functor on MK(lam)
    (∀ (C : InvolutiveCat) (B : Comonad C.toSmallCat)
        (D : MixedDistLaw B (dualMonadData C B)),
      IsSelfDualDistLaw C B D.lam ↔
        (∀ {X Y Z : C.Obj}
            (f : C.Hom (B.obj X) (dualMonadObj C B Y))
            (g : C.Hom (B.obj Y) (dualMonadObj C B Z)),
          mixedKleisliDual C B (rawMixedComp B (dualMonadData C B) D.lam f g) =
            rawMixedComp B (dualMonadData C B) D.lam
              (mixedKleisliDual C B g) (mixedKleisliDual C B f))) ∧
    -- Part 5: Non-degenerate positive witness on relCat
    (IsMixedDistLaw boolComonad (dualMonadData relCat boolComonad) swapLam ∧
      IsSelfDualDistLaw relCat boolComonad swapLam ∧
      swapLam PUnit ≠ relCat.id _ ∧
      ∃ (f g : relCat.Hom (boolComonad.obj PUnit) (dualMonadObj relCat boolComonad PUnit)),
        f ≠ g) ∧
    -- Part 6: Non-degenerate negative witness on relCat
    (¬ IsMixedDistLaw boolComonad (dualMonadData relCat boolComonad) idLam ∧
      ∃ f : relCat.Hom (boolComonad.obj PUnit) (dualMonadObj relCat boolComonad PUnit),
        rawMixedComp boolComonad (dualMonadData relCat boolComonad) idLam
          (rawMixedId boolComonad (dualMonadData relCat boolComonad) PUnit) f ≠ f) := by
  sorry

end OMA.S_mo_362426
