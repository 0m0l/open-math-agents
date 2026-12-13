import Mathlib.Logic.Equiv.Defs

/-!
# Generators, Effective Epimorphisms, and Colimit-Closures in 1- and 2-Categories (MO 345485)

Formalizes MathOverflow question 345485 (*Generators and colimit-closures in higher categories*,
referencing Mike Shulman's *Generators*):
1. **1-Categorical Generator-to-Colimit-Generator Theorem (Shulman)**:
   - Every effective epimorphism `p : E → C` (coequalizer of its kernel pair) is an epimorphism.
   - Precomposing a coequalizer's parallel pair `(π₁, π₂ : K ⇉ E)` with any epimorphism
     `q : F → K` yields the same coequalizer `p : E → C`.
   - **Main 1-cat theorem**: if every object `X` of `C` admits an effective epimorphism
     `p : E → X` from a small coproduct `E = ∐ X_i` of objects in `G` (`HasEffectiveEpiGen C G`),
     then every object is a coequalizer of a parallel pair between two small coproducts of `G`
     (`IsTwoStepColimGen C G`), and hence `G` generates `C` under small colimits
     (`IsColimGenerator C G`).
2. **2-Categorical Analogue (Strict 2-Categories, 2-Effective Epimorphisms, and 2-Colimits)**:
   - Every 2-effective epimorphism `p : E → C` (2-coequalizer of its kernel pair, satisfying
     both 1-dimensional and 2-dimensional universal properties) is a 2-epimorphism (`Is2Epi`,
     cancelling both 1-morphisms and 2-cells on the right).
   - Precomposing a 2-coequalizer's parallel pair with any 2-epimorphism preserves the
     2-coequalizer.
   - **Main 2-cat theorem**: if `HasEffective2EpiGen B G`, then `IsTwoStep2ColimGen B G` and
     `Is2ColimGenerator B G` (every object lies in the iterated 2-colimit closure of `G`).
3. **Non-Degenerate Positive & Negative Witnesses**:
   - **1-cat positive witness (`finSetCat`, `G = {1}`)**: `HasEffectiveEpiGen` and
     `IsColimGenerator` hold.
   - **Non-discrete 2-cat positive witness (`finSetBool2Cat`, `G = {1}`)**: has genuinely
     distinct 2-cells `α ≠ β`, and satisfies `HasEffective2EpiGen` and `Is2ColimGenerator`.
   - **Sharp negative witness (`walkingArrowCat`, `G = {false}`)**: satisfies `HasEpiGen`
     (every object receives a mere epimorphism from `G`), yet fails both `HasEffectiveEpiGen`
     and `IsColimGenerator`, proving that effectiveness cannot be dropped.
-/

namespace OMA.S_mo_345485

/-! ## Section 1: Small 1-Categories, Colimits, Epimorphisms, and Effective Epimorphisms -/

/-- A small 1-category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A diagram (functor) `D : I → C` between small categories. -/
structure Diagram (I C : SmallCat) where
  obj : I.Obj → C.Obj
  map : ∀ {i j : I.Obj}, I.Hom i j → C.Hom (obj i) (obj j)
  map_id : ∀ i : I.Obj, map (I.id i) = C.id (obj i)
  map_comp : ∀ {i j k : I.Obj} (g : I.Hom j k) (f : I.Hom i j),
    map (I.comp g f) = C.comp (map g) (map f)

/-- A cocone under `D : I → C` with apex `X`. -/
structure Cocone {I C : SmallCat} (D : Diagram I C) (X : C.Obj) where
  leg : ∀ i : I.Obj, C.Hom (D.obj i) X
  comm : ∀ {i j : I.Obj} (f : I.Hom i j), C.comp (leg j) (D.map f) = leg i

/-- Universal property of a colimit cocone. -/
def IsColimitCocone {I C : SmallCat} {D : Diagram I C} {X : C.Obj} (c : Cocone D X) : Prop :=
  ∀ (Y : C.Obj) (d : Cocone D Y),
    ∃! (u : C.Hom X Y), ∀ i : I.Obj, C.comp u (c.leg i) = d.leg i

/-- `X` is a colimit of `D : I → C`. -/
def IsColimit {I C : SmallCat} (D : Diagram I C) (X : C.Obj) : Prop :=
  ∃ c : Cocone D X, IsColimitCocone c

/-- The smallest colimit-closed class of objects in `C` containing `G`. -/
inductive ColimClosure (C : SmallCat) (G : C.Obj → Prop) : C.Obj → Prop
  | base {X : C.Obj} : G X → ColimClosure C G X
  | colim {I : SmallCat} (D : Diagram I C) {X : C.Obj} :
      (∀ i : I.Obj, ColimClosure C G (D.obj i)) →
      IsColimit D X →
      ColimClosure C G X

/-- `G` is a colimit-generator for `C`. -/
def IsColimGenerator (C : SmallCat) (G : C.Obj → Prop) : Prop :=
  ∀ X : C.Obj, ColimClosure C G X

/-- `f : X → Y` is an epimorphism in `C`. -/
def IsEpi (C : SmallCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} (g₁ g₂ : C.Hom Y Z), C.comp g₁ f = C.comp g₂ f → g₁ = g₂

/-- `(K, π₁, π₂)` is a kernel pair (self-pullback) of `p : E → X`. -/
def IsKernelPair (C : SmallCat) {E X : C.Obj} (p : C.Hom E X)
    (K : C.Obj) (π₁ π₂ : C.Hom K E) : Prop :=
  C.comp p π₁ = C.comp p π₂ ∧
  ∀ (T : C.Obj) (a b : C.Hom T E), C.comp p a = C.comp p b →
    ∃! (h : C.Hom T K), C.comp π₁ h = a ∧ C.comp π₂ h = b

/-- `p : E → X` is a coequalizer of the parallel pair `(π₁, π₂ : K ⇉ E)`. -/
def IsCoequalizer (C : SmallCat) {K E X : C.Obj} (π₁ π₂ : C.Hom K E) (p : C.Hom E X) : Prop :=
  C.comp p π₁ = C.comp p π₂ ∧
  ∀ (Z : C.Obj) (f : C.Hom E Z), C.comp f π₁ = C.comp f π₂ →
    ∃! (u : C.Hom X Z), C.comp u p = f

/-- `p : E → X` is an effective epimorphism (coequalizer of its kernel pair). -/
def IsEffectiveEpi (C : SmallCat) {E X : C.Obj} (p : C.Hom E X) : Prop :=
  ∃ (K : C.Obj) (π₁ π₂ : C.Hom K E), IsKernelPair C p K π₁ π₂ ∧ IsCoequalizer C π₁ π₂ p

/-- `E` is a small coproduct of the family `F : I → C.Obj`. -/
def IsSmallCoprod (C : SmallCat) {I : Type} (F : I → C.Obj) (E : C.Obj) : Prop :=
  ∃ inj : ∀ i : I, C.Hom (F i) E,
    ∀ (Z : C.Obj) (f : ∀ i : I, C.Hom (F i) Z),
      ∃! (u : C.Hom E Z), ∀ i : I, C.comp u (inj i) = f i

/-- `E` is a small coproduct of objects belonging to `G`. -/
def IsCoprodOf (C : SmallCat) (G : C.Obj → Prop) (E : C.Obj) : Prop :=
  ∃ (I : Type) (F : I → C.Obj), (∀ i : I, G (F i)) ∧ IsSmallCoprod C F E

/-- Every object of `C` admits an effective epimorphism from a small coproduct of `G`. -/
def HasEffectiveEpiGen (C : SmallCat) (G : C.Obj → Prop) : Prop :=
  ∀ X : C.Obj, ∃ (E : C.Obj) (p : C.Hom E X), IsCoprodOf C G E ∧ IsEffectiveEpi C p

/-- Every object of `C` admits a (not necessarily effective) epimorphism from a small coproduct of `G`. -/
def HasEpiGen (C : SmallCat) (G : C.Obj → Prop) : Prop :=
  ∀ X : C.Obj, ∃ (E : C.Obj) (p : C.Hom E X), IsCoprodOf C G E ∧ IsEpi C p

/-- Every object of `C` is a coequalizer of a parallel pair between two small coproducts of `G`. -/
def IsTwoStepColimGen (C : SmallCat) (G : C.Obj → Prop) : Prop :=
  ∀ X : C.Obj, ∃ (F E : C.Obj) (a b : C.Hom F E) (p : C.Hom E X),
    IsCoprodOf C G F ∧ IsCoprodOf C G E ∧ IsCoequalizer C a b p

/-! ## Section 2: Strict 2-Categories, 2-Effective Epimorphisms, and 2-Colimit Closure -/

/-- Cast a 2-cell along equalities of source and target 1-morphisms. -/
def hom2Cast {α : Type} {R : α → α → Type} {f₁ f₂ g₁ g₂ : α}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (a : R f₁ g₁) : R f₂ g₂ :=
  hf ▸ hg ▸ a

/-- A small strict 2-category (minimal presentation with vertical composition and whiskering). -/
structure Strict2Cat where
  Obj : Type
  Hom1 : Obj → Obj → Type
  id1 : ∀ x : Obj, Hom1 x x
  comp1 : ∀ {x y z : Obj}, Hom1 y z → Hom1 x y → Hom1 x z
  id1_comp1 : ∀ {x y : Obj} (f : Hom1 x y), comp1 (id1 y) f = f
  comp1_id1 : ∀ {x y : Obj} (f : Hom1 x y), comp1 f (id1 x) = f
  comp1_assoc : ∀ {w x y z : Obj} (h : Hom1 y z) (g : Hom1 x y) (f : Hom1 w x),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  Hom2 : ∀ {x y : Obj}, Hom1 x y → Hom1 x y → Type
  id2 : ∀ {x y : Obj} (f : Hom1 x y), Hom2 f f
  vcomp : ∀ {x y : Obj} {f g h : Hom1 x y}, Hom2 g h → Hom2 f g → Hom2 f h
  id2_vcomp : ∀ {x y : Obj} {f g : Hom1 x y} (α : Hom2 f g), vcomp (id2 g) α = α
  vcomp_id2 : ∀ {x y : Obj} {f g : Hom1 x y} (α : Hom2 f g), vcomp α (id2 f) = α
  vcomp_assoc : ∀ {x y : Obj} {f g h k : Hom1 x y}
    (γ : Hom2 h k) (β : Hom2 g h) (α : Hom2 f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  lwhisker : ∀ {x y z : Obj} (g : Hom1 y z) {f₁ f₂ : Hom1 x y},
    Hom2 f₁ f₂ → Hom2 (comp1 g f₁) (comp1 g f₂)
  rwhisker : ∀ {x y z : Obj} {g₁ g₂ : Hom1 y z},
    Hom2 g₁ g₂ → (f : Hom1 x y) → Hom2 (comp1 g₁ f) (comp1 g₂ f)
  lwhisker_id2 : ∀ {x y z : Obj} (g : Hom1 y z) (f : Hom1 x y),
    lwhisker g (id2 f) = id2 (comp1 g f)
  rwhisker_id2 : ∀ {x y z : Obj} (g : Hom1 y z) (f : Hom1 x y),
    rwhisker (id2 g) f = id2 (comp1 g f)
  lwhisker_vcomp : ∀ {x y z : Obj} (g : Hom1 y z) {f₁ f₂ f₃ : Hom1 x y}
    (β : Hom2 f₂ f₃) (α : Hom2 f₁ f₂),
    lwhisker g (vcomp β α) = vcomp (lwhisker g β) (lwhisker g α)
  rwhisker_vcomp : ∀ {x y z : Obj} {g₁ g₂ g₃ : Hom1 y z}
    (β : Hom2 g₂ g₃) (α : Hom2 g₁ g₂) (f : Hom1 x y),
    rwhisker (vcomp β α) f = vcomp (rwhisker β f) (rwhisker α f)
  rwhisker_comp1 : ∀ {w x y z : Obj} {h₁ h₂ : Hom1 y z} (γ : Hom2 h₁ h₂)
    (g : Hom1 x y) (f : Hom1 w x),
    hom2Cast (comp1_assoc h₁ g f).symm (comp1_assoc h₂ g f).symm
      (rwhisker γ (comp1 g f)) = rwhisker (rwhisker γ g) f

/-- A 2-epimorphism in `B`: cancels both 1-morphisms and 2-cells on the right. -/
def Is2Epi (B : Strict2Cat) {X Y : B.Obj} (q : B.Hom1 X Y) : Prop :=
  (∀ {Z : B.Obj} (g₁ g₂ : B.Hom1 Y Z), B.comp1 g₁ q = B.comp1 g₂ q → g₁ = g₂) ∧
  (∀ {Z : B.Obj} {g₁ g₂ : B.Hom1 Y Z} (α β : B.Hom2 g₁ g₂),
    B.rwhisker α q = B.rwhisker β q → α = β)

/-- A 1-dimensional kernel pair of `p : E → X` in `B`. -/
def IsKernelPair1 (B : Strict2Cat) {E X : B.Obj} (p : B.Hom1 E X)
    (K : B.Obj) (π₁ π₂ : B.Hom1 K E) : Prop :=
  B.comp1 p π₁ = B.comp1 p π₂ ∧
  ∀ (T : B.Obj) (a b : B.Hom1 T E), B.comp1 p a = B.comp1 p b →
    ∃! (h : B.Hom1 T K), B.comp1 π₁ h = a ∧ B.comp1 π₂ h = b

/-- A 2-coequalizer `p : E → X` of a parallel pair `(π₁, π₂ : K ⇉ E)` in `B`:
    universal for both 1-morphisms and 2-cells. -/
def Is2Coequalizer (B : Strict2Cat) {K E X : B.Obj}
    (π₁ π₂ : B.Hom1 K E) (p : B.Hom1 E X) : Prop :=
  ∃ hp : B.comp1 p π₁ = B.comp1 p π₂,
    (∀ (Z : B.Obj) (f : B.Hom1 E Z), B.comp1 f π₁ = B.comp1 f π₂ →
      ∃! (u : B.Hom1 X Z), B.comp1 u p = f) ∧
    (∀ (Z : B.Obj) (u₁ u₂ : B.Hom1 X Z) (α : B.Hom2 (B.comp1 u₁ p) (B.comp1 u₂ p)),
      hom2Cast (B.comp1_assoc u₁ p π₁) (B.comp1_assoc u₂ p π₁) (B.rwhisker α π₁) =
        hom2Cast ((B.comp1_assoc u₁ p π₂).trans (congrArg (B.comp1 u₁) hp.symm))
          ((B.comp1_assoc u₂ p π₂).trans (congrArg (B.comp1 u₂) hp.symm))
          (B.rwhisker α π₂) →
      ∃! (γ : B.Hom2 u₁ u₂), B.rwhisker γ p = α)

/-- `p : E → X` is a 2-effective epimorphism in `B` (2-coequalizer of its kernel pair). -/
def IsEffective2Epi (B : Strict2Cat) {E X : B.Obj} (p : B.Hom1 E X) : Prop :=
  ∃ (K : B.Obj) (π₁ π₂ : B.Hom1 K E), IsKernelPair1 B p K π₁ π₂ ∧ Is2Coequalizer B π₁ π₂ p

/-- `E` is a small 2-coproduct of `F : I → B.Obj` (1- and 2-universal). -/
def IsSmall2Coprod (B : Strict2Cat) {I : Type} (F : I → B.Obj) (E : B.Obj) : Prop :=
  ∃ inj : ∀ i : I, B.Hom1 (F i) E,
    (∀ (Z : B.Obj) (f : ∀ i : I, B.Hom1 (F i) Z),
      ∃! (u : B.Hom1 E Z), ∀ i : I, B.comp1 u (inj i) = f i) ∧
    (∀ (Z : B.Obj) (u₁ u₂ : B.Hom1 E Z)
      (α : ∀ i : I, B.Hom2 (B.comp1 u₁ (inj i)) (B.comp1 u₂ (inj i))),
      ∃! (γ : B.Hom2 u₁ u₂), ∀ i : I, B.rwhisker γ (inj i) = α i)

/-- `E` is a small 2-coproduct of objects in `G`. -/
def Is2CoprodOf (B : Strict2Cat) (G : B.Obj → Prop) (E : B.Obj) : Prop :=
  ∃ (I : Type) (F : I → B.Obj), (∀ i : I, G (F i)) ∧ IsSmall2Coprod B F E

/-- Iterated 2-colimit closure of `G` under small 2-coproducts and 2-coequalizers. -/
inductive Colim2Closure (B : Strict2Cat) (G : B.Obj → Prop) : B.Obj → Prop
  | base {X : B.Obj} : G X → Colim2Closure B G X
  | coprod2 {I : Type} (F : I → B.Obj) {E : B.Obj} :
      (∀ i : I, Colim2Closure B G (F i)) →
      IsSmall2Coprod B F E →
      Colim2Closure B G E
  | coeq2 {K E X : B.Obj} (π₁ π₂ : B.Hom1 K E) (p : B.Hom1 E X) :
      Colim2Closure B G K →
      Colim2Closure B G E →
      Is2Coequalizer B π₁ π₂ p →
      Colim2Closure B G X

/-- `G` is a 2-colimit-generator for `B`. -/
def Is2ColimGenerator (B : Strict2Cat) (G : B.Obj → Prop) : Prop :=
  ∀ X : B.Obj, Colim2Closure B G X

/-- Every object of `B` admits a 2-effective epimorphism from a small 2-coproduct of `G`. -/
def HasEffective2EpiGen (B : Strict2Cat) (G : B.Obj → Prop) : Prop :=
  ∀ X : B.Obj, ∃ (E : B.Obj) (p : B.Hom1 E X), Is2CoprodOf B G E ∧ IsEffective2Epi B p

/-- Every object of `B` is a 2-coequalizer of a parallel pair between two small 2-coproducts of `G`. -/
def IsTwoStep2ColimGen (B : Strict2Cat) (G : B.Obj → Prop) : Prop :=
  ∀ X : B.Obj, ∃ (F E : B.Obj) (a b : B.Hom1 F E) (p : B.Hom1 E X),
    Is2CoprodOf B G F ∧ Is2CoprodOf B G E ∧ Is2Coequalizer B a b p

/-! ## Section 3: Non-Degenerate Positive and Negative Witnesses -/

/-- Positive 1-categorical witness: skeleton of finite sets (`Obj := Nat`). -/
def finSetCat : SmallCat where
  Obj := Nat
  Hom n m := Fin n → Fin m
  id _ := id
  comp g f := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Positive non-discrete 2-categorical witness: finite sets enriched with `Fin n → Bool` 2-cells. -/
def finSetBool2Cat : Strict2Cat where
  Obj := Nat
  Hom1 n m := Fin n → Fin m
  id1 _ := id
  comp1 g f := g ∘ f
  id1_comp1 _ := rfl
  comp1_id1 _ := rfl
  comp1_assoc _ _ _ := rfl
  Hom2 {n _} f g := PLift (f = g) × (Fin n → Bool)
  id2 _ := ⟨PLift.up rfl, fun _ => true⟩
  vcomp β α := ⟨PLift.up (α.1.down.trans β.1.down), fun i => β.2 i && α.2 i⟩
  id2_vcomp α := by
    rcases α with ⟨⟨h⟩, b⟩
    rfl
  vcomp_id2 α := by
    rcases α with ⟨⟨h⟩, b⟩
    have hb : (fun i => b i && true) = b := funext (fun i => by cases b i <;> rfl)
    exact congrArg (Prod.mk (PLift.up h)) hb
  vcomp_assoc γ β α := by
    rcases γ with ⟨⟨h3⟩, c⟩; rcases β with ⟨⟨h2⟩, b⟩; rcases α with ⟨⟨h1⟩, a⟩
    have hb : (fun i => (c i && b i) && a i) = (fun i => c i && (b i && a i)) :=
      funext (fun i => by cases c i <;> cases b i <;> cases a i <;> rfl)
    exact congrArg (Prod.mk _) hb
  lwhisker := fun {_ _ _} g {_ _} α => ⟨PLift.up (congrArg (g ∘ ·) α.1.down), α.2⟩
  rwhisker β f := ⟨PLift.up (congrArg (· ∘ f) β.1.down), fun i => β.2 (f i)⟩
  lwhisker_id2 _ _ := rfl
  rwhisker_id2 _ _ := rfl
  lwhisker_vcomp := fun {_ _ _} _ {_ _ _} _ _ => rfl
  rwhisker_vcomp _ _ _ := rfl
  rwhisker_comp1 _ _ _ := rfl

/-- Negative witness: the walking-arrow category `false → true` where `false → true` is an
    epimorphism but NOT an effective epimorphism, so `{false}` is an epi-generator but NOT
    a colimit-generator. -/
def walkingArrowCat : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = true → b = true)
  id _ := PLift.up id
  comp g f := PLift.up (fun h => g.down (f.down h))
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-! ## Section 4: Main Theorem -/

/--
Main theorem for MO 345485 (*Generators and colimit-closures in higher categories*):
1. **1-Categorical Shulman Generator Theorem**:
   - Every effective epimorphism is an epimorphism.
   - Precomposing a coequalizer's parallel pair by any epimorphism preserves the coequalizer.
   - If `HasEffectiveEpiGen C G`, then `IsTwoStepColimGen C G` and `IsColimGenerator C G`.
2. **2-Categorical Generator-to-Colimit-Generator Theorem**:
   - Every 2-effective epimorphism is a 2-epimorphism (cancelling 1-morphisms and 2-cells).
   - Precomposing a 2-coequalizer's parallel pair by any 2-epimorphism preserves the 2-coequalizer.
   - If `HasEffective2EpiGen B G`, then `IsTwoStep2ColimGen B G` and `Is2ColimGenerator B G`.
3. **Non-Degenerate Positive & Negative Witnesses**:
   - `finSetCat` with `G = {1}` satisfies `HasEffectiveEpiGen` and `IsColimGenerator`.
   - `finSetBool2Cat` has genuinely distinct 2-cells (`α ≠ β`) and with `G = {1}` satisfies
     `HasEffective2EpiGen` and `Is2ColimGenerator`.
   - `walkingArrowCat` with `G = {false}` satisfies `HasEpiGen` yet fails both
     `HasEffectiveEpiGen` and `IsColimGenerator`.
-/
theorem main :
    (∀ (C : SmallCat) {E X : C.Obj} (p : C.Hom E X), IsEffectiveEpi C p → IsEpi C p) ∧
    (∀ (C : SmallCat) {F K E X : C.Obj} (π₁ π₂ : C.Hom K E) (p : C.Hom E X) (q : C.Hom F K),
      IsCoequalizer C π₁ π₂ p → IsEpi C q →
      IsCoequalizer C (C.comp π₁ q) (C.comp π₂ q) p) ∧
    (∀ (C : SmallCat) (G : C.Obj → Prop),
      HasEffectiveEpiGen C G → IsTwoStepColimGen C G ∧ IsColimGenerator C G) ∧
    (∀ (B : Strict2Cat) {E X : B.Obj} (p : B.Hom1 E X), IsEffective2Epi B p → Is2Epi B p) ∧
    (∀ (B : Strict2Cat) {F K E X : B.Obj} (π₁ π₂ : B.Hom1 K E) (p : B.Hom1 E X) (q : B.Hom1 F K),
      Is2Coequalizer B π₁ π₂ p → Is2Epi B q →
      Is2Coequalizer B (B.comp1 π₁ q) (B.comp1 π₂ q) p) ∧
    (∀ (B : Strict2Cat) (G : B.Obj → Prop),
      HasEffective2EpiGen B G → IsTwoStep2ColimGen B G ∧ Is2ColimGenerator B G) ∧
    (HasEffectiveEpiGen finSetCat (fun (n : Nat) => n = 1) ∧
      IsColimGenerator finSetCat (fun (n : Nat) => n = 1)) ∧
    ((∃ (x : finSetBool2Cat.Obj) (f : finSetBool2Cat.Hom1 x x)
        (α β : finSetBool2Cat.Hom2 f f), α ≠ β) ∧
      HasEffective2EpiGen finSetBool2Cat (fun (n : Nat) => n = 1) ∧
      Is2ColimGenerator finSetBool2Cat (fun (n : Nat) => n = 1)) ∧
    (HasEpiGen walkingArrowCat (fun (b : Bool) => b = false) ∧
      ¬ HasEffectiveEpiGen walkingArrowCat (fun (b : Bool) => b = false) ∧
      ¬ IsColimGenerator walkingArrowCat (fun (b : Bool) => b = false)) := by
  sorry

end OMA.S_mo_345485
