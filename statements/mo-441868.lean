import Mathlib.Init

/-!
# Formalization of MathOverflow 441868: (Co)cartesian fibrations and left Kan extensions

Let `p : C → D` be a finite-product-preserving functor between small categories with finite
products, and let `E` be a category with finite products. We formalize the full resolution of
MathOverflow 441868 in the setting of ordinary categories (as noted in the question, where `p`
is a cartesian fibration of ordinary categories):

1. **Right-adjoint fully faithful section**: Any cartesian fibration `p : C → D` preserving
   finite products admits a fully faithful right-adjoint section `t : D → C` (`p ⊣ t` with
   `p ∘ t ≅ id_D`) constructed from cartesian lifts of terminal morphisms `d → 1_D` at `1_C`,
   and `t` preserves finite products.
2. **Left Kan extension on `Fun^×`**: Precomposition `t*` is the exact left Kan extension
   `Lan_p ⊣ p*` and restricts to an adjunction `Lan_p^× : Fun^×(C, E) ⇄ Fun^×(D, E) : p*^×`
   with `Lan_p^× ∘ p*^× ≅ id`.
3. **Adjoint-triple cocartesian fibration criterion**: Any functor `U : A → B` with `L ⊣ U ⊣ R`,
   `U ∘ R ≅ id_B`, and pushouts in `A` satisfies `id_B ≅ U ∘ L`, preserves pushouts, and is a
   cocartesian fibration.
4. **Main theorem**: Whenever `E` has pushouts, `t* : Fun(C, E) → Fun(D, E)` admits a left
   adjoint `Lan_t`, and `Fun^×(C, E)` is reflective in `Fun(C, E)`, any left Kan extension
   `Lan_p^× : Fun^×(C, E) → Fun^×(D, E)` (left adjoint to `p*^×`) is a cocartesian fibration.
5. **Necessity of the cartesian fibration hypothesis**: Without the cartesian fibration
   assumption, there exist finite-product categories `C0, D0` and a finite-product-preserving
   functor `p0 : C0 → D0` (namely `1 → {0 → 1}`, `* ↦ 1`) for which `Lan_{p0}^×` exists on
   `Set`-valued functors yet fails to be a cocartesian fibration.
-/

namespace OMA.S_mo_441868

universe u v w

-- ============================================================================
-- 1. Categories, Functors, Natural Transformations, Isomorphisms, Adjunctions
-- ============================================================================

/-- A category at universe level `u`. -/
structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between categories. -/
structure Functor (C : Cat.{u}) (D : Cat.{v}) where
  obj : C.Obj → D.Obj
  map : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x : C.Obj, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor. -/
def Functor.id (C : Cat.{u}) : Functor C C where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors. -/
def Functor.comp {C : Cat.{u}} {D : Cat.{v}} {E : Cat.{w}}
    (G : Functor D E) (F : Functor C D) : Functor C E where
  obj := fun x => G.obj (F.obj x)
  map := fun f => G.map (F.map f)
  map_id := fun x => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- A natural transformation between functors. -/
structure NatTrans {C : Cat.{u}} {D : Cat.{v}} (F G : Functor C D) where
  app : ∀ x : C.Obj, D.Hom (F.obj x) (G.obj x)
  naturality : ∀ {x y : C.Obj} (f : C.Hom x y),
    D.comp (G.map f) (app x) = D.comp (app y) (F.map f)

/-- Isomorphism in a category. -/
structure Iso (C : Cat.{u}) (x y : C.Obj) where
  hom : C.Hom x y
  inv : C.Hom y x
  hom_inv : C.comp hom inv = C.id y
  inv_hom : C.comp inv hom = C.id x

/-- Natural isomorphism between functors. -/
structure NatIso {C : Cat.{u}} {D : Cat.{v}} (F G : Functor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv : ∀ x : C.Obj, D.comp (hom.app x) (inv.app x) = D.id (G.obj x)
  inv_hom : ∀ x : C.Obj, D.comp (inv.app x) (hom.app x) = D.id (F.obj x)

/-- A functor is fully faithful if its action on each hom-set is bijective. -/
def IsFullyFaithful {C : Cat.{u}} {D : Cat.{v}} (F : Functor C D) : Prop :=
  ∀ x y : C.Obj,
    (∀ f g : C.Hom x y, F.map f = F.map g → f = g) ∧
    (∀ h : D.Hom (F.obj x) (F.obj y), ∃ f : C.Hom x y, F.map f = h)

/-- An adjunction `L ⊣ R` given by unit, counit, and triangle identities. -/
structure Adjunction {C : Cat.{u}} {D : Cat.{v}}
    (L : Functor C D) (R : Functor D C) where
  unit : NatTrans (Functor.id C) (Functor.comp R L)
  counit : NatTrans (Functor.comp L R) (Functor.id D)
  left_triangle : ∀ x : C.Obj,
    D.comp (counit.app (L.obj x)) (L.map (unit.app x)) = D.id (L.obj x)
  right_triangle : ∀ y : D.Obj,
    C.comp (R.map (counit.app y)) (unit.app (R.obj y)) = C.id (R.obj y)

-- ============================================================================
-- 2. Finite Products and Pushouts
-- ============================================================================

/-- Universal property of a terminal object in `C`. -/
def IsTerminal (C : Cat.{u}) (t : C.Obj) : Prop :=
  ∀ x : C.Obj, ∃ f : C.Hom x t, ∀ g : C.Hom x t, g = f

/-- Universal property of a binary product cone `(p, π₁, π₂)` of `x` and `y` in `C`. -/
def IsBinaryProduct (C : Cat.{u}) (x y p : C.Obj)
    (π₁ : C.Hom p x) (π₂ : C.Hom p y) : Prop :=
  ∀ (w : C.Obj) (f : C.Hom w x) (g : C.Hom w y),
    ∃ u : C.Hom w p,
      C.comp π₁ u = f ∧ C.comp π₂ u = g ∧
      ∀ v : C.Hom w p, C.comp π₁ v = f → C.comp π₂ v = g → v = u

/-- Chosen finite products (terminal object and binary products) in a category. -/
structure HasFiniteProducts (C : Cat.{u}) where
  term : C.Obj
  termHom : ∀ x : C.Obj, C.Hom x term
  term_uniq : ∀ (x : C.Obj) (f : C.Hom x term), f = termHom x
  prod : C.Obj → C.Obj → C.Obj
  fst : ∀ x y : C.Obj, C.Hom (prod x y) x
  snd : ∀ x y : C.Obj, C.Hom (prod x y) y
  pair : ∀ {w x y : C.Obj}, C.Hom w x → C.Hom w y → C.Hom w (prod x y)
  fst_pair : ∀ {w x y : C.Obj} (f : C.Hom w x) (g : C.Hom w y),
    C.comp (fst x y) (pair f g) = f
  snd_pair : ∀ {w x y : C.Obj} (f : C.Hom w x) (g : C.Hom w y),
    C.comp (snd x y) (pair f g) = g
  pair_uniq : ∀ {w x y : C.Obj} (f : C.Hom w x) (g : C.Hom w y) (u : C.Hom w (prod x y)),
    C.comp (fst x y) u = f → C.comp (snd x y) u = g → u = pair f g

/-- A functor preserves finite products if it preserves terminal objects and binary products. -/
def PreservesFiniteProducts {C : Cat.{u}} {D : Cat.{v}} (F : Functor C D) : Prop :=
  (∀ t : C.Obj, IsTerminal C t → IsTerminal D (F.obj t)) ∧
  (∀ (x y p : C.Obj) (π₁ : C.Hom p x) (π₂ : C.Hom p y),
    IsBinaryProduct C x y p π₁ π₂ →
    IsBinaryProduct D (F.obj x) (F.obj y) (F.obj p) (F.map π₁) (F.map π₂))

/-- Universal property of a pushout cocone `(q, inl, inr)` of `b ← a → c`. -/
def IsPushout (C : Cat.{u}) {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom a c)
    (q : C.Obj) (inl : C.Hom b q) (inr : C.Hom c q) : Prop :=
  C.comp inl f = C.comp inr g ∧
  ∀ (w : C.Obj) (u : C.Hom b w) (v : C.Hom c w),
    C.comp u f = C.comp v g →
    ∃ h : C.Hom q w,
      C.comp h inl = u ∧ C.comp h inr = v ∧
      ∀ h' : C.Hom q w, C.comp h' inl = u → C.comp h' inr = v → h' = h

/-- Chosen pushouts in a category. -/
structure HasPushouts (C : Cat.{u}) where
  poObj : ∀ {a b c : C.Obj}, C.Hom a b → C.Hom a c → C.Obj
  inl : ∀ {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom a c), C.Hom b (poObj f g)
  inr : ∀ {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom a c), C.Hom c (poObj f g)
  comm : ∀ {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom a c),
    C.comp (inl f g) f = C.comp (inr f g) g
  desc : ∀ {a b c w : C.Obj} (f : C.Hom a b) (g : C.Hom a c)
    (u : C.Hom b w) (v : C.Hom c w),
    C.comp u f = C.comp v g → C.Hom (poObj f g) w
  desc_inl : ∀ {a b c w : C.Obj} (f : C.Hom a b) (g : C.Hom a c)
    (u : C.Hom b w) (v : C.Hom c w) (h : C.comp u f = C.comp v g),
    C.comp (desc f g u v h) (inl f g) = u
  desc_inr : ∀ {a b c w : C.Obj} (f : C.Hom a b) (g : C.Hom a c)
    (u : C.Hom b w) (v : C.Hom c w) (h : C.comp u f = C.comp v g),
    C.comp (desc f g u v h) (inr f g) = v
  desc_uniq : ∀ {a b c w : C.Obj} (f : C.Hom a b) (g : C.Hom a c)
    (u : C.Hom b w) (v : C.Hom c w) (h : C.comp u f = C.comp v g)
    (k : C.Hom (poObj f g) w),
    C.comp k (inl f g) = u → C.comp k (inr f g) = v → k = desc f g u v h

/-- A functor preserves pushouts if it sends every pushout square to a pushout square. -/
def PreservesPushouts {C : Cat.{u}} {D : Cat.{v}} (F : Functor C D) : Prop :=
  ∀ {a b c q : C.Obj} (f : C.Hom a b) (g : C.Hom a c) (inl : C.Hom b q) (inr : C.Hom c q),
    IsPushout C f g q inl inr →
    IsPushout D (F.map f) (F.map g) (F.obj q) (F.map inl) (F.map inr)

-- ============================================================================
-- 3. Functor Categories Fun(C, E) and Fun^×(C, E)
-- ============================================================================

/-- Identity natural transformation. -/
def NatTrans.id {C : Cat.{u}} {D : Cat.{v}} (F : Functor C D) : NatTrans F F where
  app := fun x => D.id (F.obj x)
  naturality := fun f => by rw [D.comp_id, D.id_comp]

/-- Vertical composition of natural transformations. -/
def NatTrans.comp {C : Cat.{u}} {D : Cat.{v}} {F G H : Functor C D}
    (β : NatTrans G H) (α : NatTrans F G) : NatTrans F H where
  app := fun x => D.comp (β.app x) (α.app x)
  naturality := fun f => by
    rw [← D.assoc, β.naturality f, D.assoc, α.naturality f, ← D.assoc]

/-- The functor category `Fun(C, E)`. -/
def FunCat (C : Cat.{0}) (E : Cat.{u}) : Cat.{u} where
  Obj := Functor C E
  Hom := fun F G => NatTrans F G
  id := fun F => NatTrans.id F
  comp := fun β α => NatTrans.comp β α
  id_comp := fun α => by
    cases α with
    | mk app nat =>
      dsimp [NatTrans.comp, NatTrans.id]
      congr 1
      funext x
      exact E.id_comp (app x)
  comp_id := fun α => by
    cases α with
    | mk app nat =>
      dsimp [NatTrans.comp, NatTrans.id]
      congr 1
      funext x
      exact E.comp_id (app x)
  assoc := fun γ β α => by
    dsimp [NatTrans.comp]
    congr 1
    funext x
    exact E.assoc (γ.app x) (β.app x) (α.app x)

/-- Objects of `Fun^×(C, E)`: finite-product-preserving functors `C → E`. -/
structure ProdPresFunctor (C : Cat.{0}) (E : Cat.{u}) where
  toFunctor : Functor C E
  preserves : PreservesFiniteProducts toFunctor

/-- The full subcategory `Fun^×(C, E)` of finite-product-preserving functors. -/
def FunTimes (C : Cat.{0}) (E : Cat.{u}) : Cat.{u} where
  Obj := ProdPresFunctor C E
  Hom := fun F G => NatTrans F.toFunctor G.toFunctor
  id := fun F => NatTrans.id F.toFunctor
  comp := fun β α => NatTrans.comp β α
  id_comp := fun α => (FunCat C E).id_comp α
  comp_id := fun α => (FunCat C E).comp_id α
  assoc := fun γ β α => (FunCat C E).assoc γ β α

/-- Full inclusion `Fun^×(C, E) ↪ Fun(C, E)`. -/
def inclTimes (C : Cat.{0}) (E : Cat.{u}) : Functor (FunTimes C E) (FunCat C E) where
  obj := fun F => F.toFunctor
  map := fun α => α
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Precomposition functor `p* : Fun(D, E) → Fun(C, E)`. -/
def precomp {C D : Cat.{0}} (p : Functor C D) (E : Cat.{u}) :
    Functor (FunCat D E) (FunCat C E) where
  obj := fun G => Functor.comp G p
  map := fun α =>
    { app := fun c => α.app (p.obj c)
      naturality := fun f => α.naturality (p.map f) }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Precomposition functor `p*^× : Fun^×(D, E) → Fun^×(C, E)` when `p` preserves finite products. -/
def precompTimes {C D : Cat.{0}} (p : Functor C D)
    (hp : PreservesFiniteProducts p) (E : Cat.{u}) :
    Functor (FunTimes D E) (FunTimes C E) where
  obj := fun G =>
    { toFunctor := Functor.comp G.toFunctor p
      preserves :=
        ⟨fun t ht => G.preserves.1 (p.obj t) (hp.1 t ht),
         fun x y q π₁ π₂ hq => G.preserves.2 _ _ _ _ _ (hp.2 x y q π₁ π₂ hq)⟩ }
  map := fun α =>
    { app := fun c => α.app (p.obj c)
      naturality := fun f => α.naturality (p.map f) }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

-- ============================================================================
-- 4. Cartesian and Cocartesian Fibrations (equivalence-invariant / Street form)
-- ============================================================================

/-- Universal property of a `p`-cartesian morphism `g : c1 → c2` in `C`. -/
def IsCartesian {C : Cat.{u}} {D : Cat.{v}} (p : Functor C D)
    {c1 c2 : C.Obj} (g : C.Hom c1 c2) : Prop :=
  ∀ (x : C.Obj) (k : C.Hom x c2) (u : D.Hom (p.obj x) (p.obj c1)),
    D.comp (p.map g) u = p.map k →
    ∃ w : C.Hom x c1,
      C.comp g w = k ∧ p.map w = u ∧
      ∀ w' : C.Hom x c1, C.comp g w' = k → p.map w' = u → w' = w

/-- A (cloven) cartesian fibration `p : C → D`: every morphism `f : d1 → p(c2)` admits a
    cartesian lift `g : c1 → c2` with an isomorphism `p(c1) ≅ d1` commuting with `f`. -/
structure CartesianFibration {C : Cat.{u}} {D : Cat.{v}} (p : Functor C D) where
  liftObj : ∀ (d1 : D.Obj) (c2 : C.Obj), D.Hom d1 (p.obj c2) → C.Obj
  liftIso : ∀ (d1 : D.Obj) (c2 : C.Obj) (f : D.Hom d1 (p.obj c2)),
    Iso D (p.obj (liftObj d1 c2 f)) d1
  liftHom : ∀ (d1 : D.Obj) (c2 : C.Obj) (f : D.Hom d1 (p.obj c2)),
    C.Hom (liftObj d1 c2 f) c2
  lift_comm : ∀ (d1 : D.Obj) (c2 : C.Obj) (f : D.Hom d1 (p.obj c2)),
    D.comp f (liftIso d1 c2 f).hom = p.map (liftHom d1 c2 f)
  lift_cartesian : ∀ (d1 : D.Obj) (c2 : C.Obj) (f : D.Hom d1 (p.obj c2)),
    IsCartesian p (liftHom d1 c2 f)

/-- Universal property of a `U`-cocartesian morphism `g : a1 → a2` in `A`. -/
def IsCocartesian {A : Cat.{u}} {B : Cat.{v}} (U : Functor A B)
    {a1 a2 : A.Obj} (g : A.Hom a1 a2) : Prop :=
  ∀ (x : A.Obj) (k : A.Hom a1 x) (u : B.Hom (U.obj a2) (U.obj x)),
    B.comp u (U.map g) = U.map k →
    ∃ w : A.Hom a2 x,
      A.comp w g = k ∧ U.map w = u ∧
      ∀ w' : A.Hom a2 x, A.comp w' g = k → U.map w' = u → w' = w

/-- A functor `U : A → B` is a cocartesian fibration if every morphism `f : U(a1) → b2`
    admits a cocartesian lift `g : a1 → a2` with an isomorphism `U(a2) ≅ b2` commuting with `f`. -/
def IsCocartesianFibration {A : Cat.{u}} {B : Cat.{v}} (U : Functor A B) : Prop :=
  ∀ (a1 : A.Obj) (b2 : B.Obj) (f : B.Hom (U.obj a1) b2),
    ∃ (a2 : A.Obj) (e : Iso B (U.obj a2) b2) (g : A.Hom a1 a2),
      B.comp e.hom (U.map g) = f ∧ IsCocartesian U g

-- ============================================================================
-- 5. Category of Sets (for the Sharp Counterexample without Cartesian Fibration)
-- ============================================================================

/-- The category of small types (`Set`), living in `Cat.{1}`. -/
def SetCat : Cat.{1} where
  Obj := Type
  Hom := fun A B => ULift.{1} (A → B)
  id := fun _ => ULift.up (fun a => a)
  comp := fun g f => ULift.up (fun a => g.down (f.down a))
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

-- ============================================================================
-- 6. Main Theorem
-- ============================================================================

/-- Complete resolution of MathOverflow 441868:
    (1) Any cartesian fibration `p : C → D` preserving finite products has a fully faithful
        right-adjoint section `t : D → C` preserving finite products;
    (2) Left Kan extension along `p` restricts to `Lan_p^× : Fun^×(C, E) → Fun^×(D, E)`,
        left adjoint to `p*^×` with `Lan_p^× ∘ p*^× ≅ id`;
    (3) General adjoint-triple cocartesian fibration criterion (`L ⊣ U ⊣ R`, `U ∘ R ≅ id`,
        pushouts in `A` ⇒ `id ≅ U ∘ L`, `U` preserves pushouts, and `U` is a cocartesian
        fibration);
    (4) Under standard cocompleteness/reflectivity assumptions on `E` (pushouts in `E`,
        left Kan extension `Lan_t ⊣ t*`, and reflectivity of `Fun^×(C, E) ↪ Fun(C, E)`),
        any left Kan extension `Lan_p^× : Fun^×(C, E) → Fun^×(D, E)` is a cocartesian fibration;
    (5) Sharpness: without the cartesian fibration hypothesis, there exist finite-product
        categories `C0, D0` and a finite-product-preserving functor `p0 : C0 → D0` whose left
        Kan extension `Lan_{p0}^× : Fun^×(C0, Set) → Fun^×(D0, Set)` exists yet is not a
        cocartesian fibration. -/
theorem main :
    -- (1) Right-adjoint fully faithful section t : D → C preserving finite products
    (∀ (C D : Cat.{0}), HasFiniteProducts C → HasFiniteProducts D →
      ∀ (p : Functor C D), PreservesFiniteProducts p → CartesianFibration p →
      ∃ (t : Functor D C),
        Nonempty (Adjunction p t) ∧
        Nonempty (NatIso (Functor.comp p t) (Functor.id D)) ∧
        IsFullyFaithful t ∧
        PreservesFiniteProducts t) ∧
    -- (2) Left Kan extension along p restricts to Fun^×(C, E) → Fun^×(D, E), left adjoint to p*^×
    (∀ (C D : Cat.{0}) (E : Cat.{u}),
      HasFiniteProducts C → HasFiniteProducts D →
      ∀ (p : Functor C D) (hp : PreservesFiniteProducts p), CartesianFibration p →
      ∃ (Lan : Functor (FunTimes C E) (FunTimes D E)),
        Nonempty (Adjunction Lan (precompTimes p hp E)) ∧
        Nonempty (NatIso (Functor.comp Lan (precompTimes p hp E)) (Functor.id (FunTimes D E)))) ∧
    -- (3) Adjoint-triple cocartesian fibration theorem
    (∀ (A B : Cat.{u}), HasPushouts A →
      ∀ (U : Functor A B) (L R : Functor B A),
        Adjunction L U → Adjunction U R →
        NatIso (Functor.comp U R) (Functor.id B) →
        Nonempty (NatIso (Functor.id B) (Functor.comp U L)) ∧
        PreservesPushouts U ∧
        IsCocartesianFibration U) ∧
    -- (4) Main MO 441868 theorem: Lan_p^× : Fun^×(C, E) → Fun^×(D, E) is a cocartesian fibration
    (∀ (C D : Cat.{0}) (E : Cat.{u}),
      HasFiniteProducts C → HasFiniteProducts D → HasPushouts E →
      ∀ (p : Functor C D) (hp : PreservesFiniteProducts p), CartesianFibration p →
      ∀ (reflC : Functor (FunCat C E) (FunTimes C E)),
        Adjunction reflC (inclTimes C E) →
        NatIso (Functor.comp reflC (inclTimes C E)) (Functor.id (FunTimes C E)) →
      ∀ (Lan : Functor (FunTimes C E) (FunTimes D E)),
        Adjunction Lan (precompTimes p hp E) →
        NatIso (Functor.comp Lan (precompTimes p hp E)) (Functor.id (FunTimes D E)) →
      (∀ (t : Functor D C), Adjunction p t →
        ∃ (LanT : Functor (FunCat D E) (FunCat C E)), Nonempty (Adjunction LanT (precomp t E))) →
      IsCocartesianFibration Lan) ∧
    -- (5) Necessity of the cartesian fibration hypothesis (sharp counterexample in Set)
    (∃ (C0 D0 : Cat.{0}) (_ : HasFiniteProducts C0) (_ : HasFiniteProducts D0)
       (p0 : Functor C0 D0) (hp0 : PreservesFiniteProducts p0)
       (Lan0 : Functor (FunTimes C0 SetCat) (FunTimes D0 SetCat)),
      ¬ Nonempty (CartesianFibration p0) ∧
      Nonempty (Adjunction Lan0 (precompTimes p0 hp0 SetCat)) ∧
      ¬ IsCocartesianFibration Lan0) := by
  sorry

end OMA.S_mo_441868
