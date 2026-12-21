import Mathlib.Logic.Equiv.Defs

/-!
# Duskin Nerve of Bicategories / 2-Categories with Adjoints (MO 55669)

Formalizes MathOverflow question 55669 (*Nerve: Groupoids -> Kan Complexes.
Nerve: Bicategories w. adjoints -> ?*):
1. For any strict 2-category `B`, we define its 2-categorical adjunctions
   (`IsLeftAdjoint`, `HasLeftAdjoints`, `HasRightAdjoints`, `HasAdjoints`),
   invertible 2-cells (`All2CellsInvertible`), adjoint equivalences (`IsAdjointEquiv`),
   and 2-groupoids (`IsTwoGroupoid`).
2. We define the Duskin 2-nerve fillers for inner 2-horns `Λ²₁` (`HasInner2HornFiller`)
   and outer 2-horns `Λ²₀`, `Λ²₂` — both raw existence (`HasOuter2Horn0Filler`,
   `HasOuter2Horn2Filler`), stable universal (terminal) fillers
   (`HasStableUniversalOuter2Horn0`, `HasStableUniversalOuter2Horn2`), and invertible
   2-cell fillers (`HasInvertibleOuter2Horn0`, `HasInvertibleOuter2Horn2`).
3. **Main equivalence theorems**:
   - **Inner 2-horns**: every strict 2-category has canonical `Λ²₁` fillers.
   - **Left adjoints ↔ stable universal `Λ²₀` fillers**: `HasLeftAdjoints B ↔
     HasStableUniversalOuter2Horn0 B`.
   - **Right adjoints ↔ stable universal `Λ²₂` fillers**: `HasRightAdjoints B ↔
     HasStableUniversalOuter2Horn2 B`.
   - **2-Groupoid / Kan-complex collapse** (explicitly noted in MO 55669): when all
     2-cells are invertible (`All2CellsInvertible B`), having left/right adjoints is
     equivalent to `IsTwoGroupoid B`, and equivalent to having invertible `Λ²₀` and
     `Λ²₂` horn fillers in the Duskin nerve.
4. **Non-degenerate positive & negative witnesses**:
   - `monoidEndo2Cat`: a 2-category with 2 distinct 1-morphisms and non-invertible
     2-cells that has all adjoints and stable universal `Λ²₀`/`Λ²₂` fillers, yet is
     NOT a `(2,1)`-category (strictly generalizing 2-groupoids).
   - `z2Groupoid2Cat`: a non-trivial 2-groupoid (2 distinct 1-morphisms) satisfying
     `All2CellsInvertible`, `IsTwoGroupoid`, and invertible `Λ²₀`/`Λ²₂` fillers.
   - `walkingArrow2Cat`: the walking 1-morphism 2-category, which fails `HasLeftAdjoints`,
     `HasRightAdjoints`, `HasOuter2Horn0Filler`, and `HasOuter2Horn2Filler`.
-/

namespace OMA.S_mo_55669

/-! ## Section 1: Strict 2-Categories -/

/-- Cast a 2-morphism along equalities of its source and target 1-morphisms. -/
def hom2Cast {α : Type} {R : α → α → Type} {f₁ f₂ g₁ g₂ : α}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (a : R f₁ g₁) : R f₂ g₂ :=
  hf ▸ hg ▸ a

/-- A small strict 2-category presented via vertical composition and whiskering. -/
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
  interchange : ∀ {x y z : Obj} {g₁ g₂ : Hom1 y z} {f₁ f₂ : Hom1 x y}
    (β : Hom2 g₁ g₂) (α : Hom2 f₁ f₂),
    vcomp (lwhisker g₂ α) (rwhisker β f₁) = vcomp (rwhisker β f₂) (lwhisker g₁ α)
  lwhisker_id1 : ∀ {x y : Obj} {f₁ f₂ : Hom1 x y} (α : Hom2 f₁ f₂),
    hom2Cast (id1_comp1 f₁) (id1_comp1 f₂) (lwhisker (id1 y) α) = α
  rwhisker_id1 : ∀ {x y : Obj} {g₁ g₂ : Hom1 x y} (β : Hom2 g₁ g₂),
    hom2Cast (comp1_id1 g₁) (comp1_id1 g₂) (rwhisker β (id1 x)) = β
  lwhisker_comp1 : ∀ {w x y z : Obj} (h : Hom1 y z) (g : Hom1 x y) {f₁ f₂ : Hom1 w x}
    (α : Hom2 f₁ f₂),
    hom2Cast (comp1_assoc h g f₁) (comp1_assoc h g f₂)
      (lwhisker (comp1 h g) α) = lwhisker h (lwhisker g α)
  rwhisker_comp1 : ∀ {w x y z : Obj} {h₁ h₂ : Hom1 y z} (γ : Hom2 h₁ h₂)
    (g : Hom1 x y) (f : Hom1 w x),
    hom2Cast (comp1_assoc h₁ g f).symm (comp1_assoc h₂ g f).symm
      (rwhisker γ (comp1 g f)) = rwhisker (rwhisker γ g) f
  whisker_assoc : ∀ {w x y z : Obj} (h : Hom1 y z) {g₁ g₂ : Hom1 x y} (β : Hom2 g₁ g₂)
    (f : Hom1 w x),
    hom2Cast (comp1_assoc h g₁ f) (comp1_assoc h g₂ f)
      (rwhisker (lwhisker h β) f) = lwhisker h (rwhisker β f)

/-- Shorthand for casting 2-morphisms inside a fixed strict 2-category `B`. -/
def cast2 (B : Strict2Cat) {x y : B.Obj} {f₁ f₂ g₁ g₂ : B.Hom1 x y}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : B.Hom2 f₁ g₁) : B.Hom2 f₂ g₂ :=
  hom2Cast hf hg α

/-! ## Section 2: Invertible 2-Cells, Adjunctions, and 2-Groupoids -/

/-- A 2-cell `α : f ⇒ g` is invertible (a 2-isomorphism). -/
def IsIso2 (B : Strict2Cat) {x y : B.Obj} {f g : B.Hom1 x y} (α : B.Hom2 f g) : Prop :=
  ∃ β : B.Hom2 g f, B.vcomp β α = B.id2 f ∧ B.vcomp α β = B.id2 g

/-- A `(2,1)`-category: every 2-cell in `B` is invertible. -/
def All2CellsInvertible (B : Strict2Cat) : Prop :=
  ∀ {x y : B.Obj} {f g : B.Hom1 x y} (α : B.Hom2 f g), IsIso2 B α

/-- Data of an adjunction `l ⊣ r` in a strict 2-category `B`. -/
structure Adjunction (B : Strict2Cat) {x y : B.Obj} (l : B.Hom1 y x) (r : B.Hom1 x y) where
  unit : B.Hom2 (B.id1 y) (B.comp1 r l)
  counit : B.Hom2 (B.comp1 l r) (B.id1 x)
  left_triangle :
    B.vcomp
      (cast2 B (B.comp1_assoc l r l) (B.id1_comp1 l) (B.rwhisker counit l))
      (cast2 B (B.comp1_id1 l) rfl (B.lwhisker l unit)) = B.id2 l
  right_triangle :
    B.vcomp
      (cast2 B (B.comp1_assoc r l r).symm (B.comp1_id1 r) (B.lwhisker r counit))
      (cast2 B (B.id1_comp1 r) rfl (B.rwhisker unit r)) = B.id2 r

/-- Every 1-morphism in `B` has a left adjoint. -/
def HasLeftAdjoints (B : Strict2Cat) : Prop :=
  ∀ {x y : B.Obj} (f : B.Hom1 x y), Nonempty (Σ l : B.Hom1 y x, Adjunction B l f)

/-- Every 1-morphism in `B` has a right adjoint. -/
def HasRightAdjoints (B : Strict2Cat) : Prop :=
  ∀ {x y : B.Obj} (f : B.Hom1 x y), Nonempty (Σ r : B.Hom1 y x, Adjunction B f r)

/-- Every 1-morphism in `B` has both a left and a right adjoint. -/
def HasAdjoints (B : Strict2Cat) : Prop :=
  HasLeftAdjoints B ∧ HasRightAdjoints B

/-- `f : x → y` is an adjoint equivalence in `B`. -/
def IsAdjointEquiv (B : Strict2Cat) {x y : B.Obj} (f : B.Hom1 x y) : Prop :=
  ∃ (g : B.Hom1 y x) (adj : Adjunction B g f), IsIso2 B adj.unit ∧ IsIso2 B adj.counit

/-- `B` is a 2-groupoid: all 2-cells are invertible and every 1-morphism is an adjoint equivalence. -/
def IsTwoGroupoid (B : Strict2Cat) : Prop :=
  All2CellsInvertible B ∧ ∀ {x y : B.Obj} (f : B.Hom1 x y), IsAdjointEquiv B f

/-! ## Section 3: Duskin 2-Nerve Horns and Universal Fillers -/

/-- A 2-simplex in the Duskin nerve of `B`: boundary `(f : x → y, g : y → z, h : x → z)`
    with a 2-cell `α : g ∘ f ⇒ h`. -/
structure Duskin2Simplex (B : Strict2Cat) {x y z : B.Obj}
    (f : B.Hom1 x y) (g : B.Hom1 y z) (h : B.Hom1 x z) where
  cell : B.Hom2 (B.comp1 g f) h

/-- Every inner 2-horn `Λ²₁` (`f : x → y`, `g : y → z`) has a filler in the Duskin nerve. -/
def HasInner2HornFiller (B : Strict2Cat) : Prop :=
  ∀ {x y z : B.Obj} (f : B.Hom1 x y) (g : B.Hom1 y z),
    ∃ h : B.Hom1 x z, Nonempty (Duskin2Simplex B f g h)

/-- Raw `Λ²₀` outer horn filling in the Duskin nerve: given `f : x → y` and `h : x → z`,
    there exist `g : y → z` and a 2-cell `α : g ∘ f ⇒ h`. -/
def HasOuter2Horn0Filler (B : Strict2Cat) : Prop :=
  ∀ {x y z : B.Obj} (f : B.Hom1 x y) (h : B.Hom1 x z),
    ∃ g : B.Hom1 y z, Nonempty (Duskin2Simplex B f g h)

/-- Raw `Λ²₂` outer horn filling in the Duskin nerve: given `g : y → z` and `h : x → z`,
    there exist `f : x → y` and a 2-cell `α : g ∘ f ⇒ h`. -/
def HasOuter2Horn2Filler (B : Strict2Cat) : Prop :=
  ∀ {x y z : B.Obj} (g : B.Hom1 y z) (h : B.Hom1 x z),
    ∃ f : B.Hom1 x y, Nonempty (Duskin2Simplex B f g h)

/-- Universal (terminal) filler for an outer 2-horn `Λ²₀` `(f, h)`. -/
def IsUniversalOuter2Horn0 (B : Strict2Cat) {x y z : B.Obj}
    (f : B.Hom1 x y) (h : B.Hom1 x z) (g : B.Hom1 y z) (α : B.Hom2 (B.comp1 g f) h) : Prop :=
  ∀ (k : B.Hom1 y z) (β : B.Hom2 (B.comp1 k f) h),
    ∃! (γ : B.Hom2 k g), B.vcomp α (B.rwhisker γ f) = β

/-- Stability under post-composition of a universal `Λ²₀` filler (absolute right Kan extension). -/
def IsStableUniversalOuter2Horn0 (B : Strict2Cat) {x y z : B.Obj}
    (f : B.Hom1 x y) (h : B.Hom1 x z) (g : B.Hom1 y z) (α : B.Hom2 (B.comp1 g f) h) : Prop :=
  ∀ (w : B.Obj) (p : B.Hom1 z w),
    IsUniversalOuter2Horn0 B f (B.comp1 p h) (B.comp1 p g)
      (cast2 B (B.comp1_assoc p g f).symm rfl (B.lwhisker p α))

/-- Every `Λ²₀` horn in the Duskin nerve of `B` admits a post-composition-stable universal filler. -/
def HasStableUniversalOuter2Horn0 (B : Strict2Cat) : Prop :=
  ∀ {x y z : B.Obj} (f : B.Hom1 x y) (h : B.Hom1 x z),
    ∃ (g : B.Hom1 y z) (α : B.Hom2 (B.comp1 g f) h), IsStableUniversalOuter2Horn0 B f h g α

/-- Universal (terminal) filler for an outer 2-horn `Λ²₂` `(g, h)`. -/
def IsUniversalOuter2Horn2 (B : Strict2Cat) {x y z : B.Obj}
    (g : B.Hom1 y z) (h : B.Hom1 x z) (f : B.Hom1 x y) (α : B.Hom2 (B.comp1 g f) h) : Prop :=
  ∀ (k : B.Hom1 x y) (β : B.Hom2 (B.comp1 g k) h),
    ∃! (γ : B.Hom2 k f), B.vcomp α (B.lwhisker g γ) = β

/-- Stability under pre-composition of a universal `Λ²₂` filler (absolute right Kan lift). -/
def IsStableUniversalOuter2Horn2 (B : Strict2Cat) {x y z : B.Obj}
    (g : B.Hom1 y z) (h : B.Hom1 x z) (f : B.Hom1 x y) (α : B.Hom2 (B.comp1 g f) h) : Prop :=
  ∀ (w : B.Obj) (q : B.Hom1 w x),
    IsUniversalOuter2Horn2 B g (B.comp1 h q) (B.comp1 f q)
      (cast2 B (B.comp1_assoc g f q) rfl (B.rwhisker α q))

/-- Every `Λ²₂` horn in the Duskin nerve of `B` admits a pre-composition-stable universal filler. -/
def HasStableUniversalOuter2Horn2 (B : Strict2Cat) : Prop :=
  ∀ {x y z : B.Obj} (g : B.Hom1 y z) (h : B.Hom1 x z),
    ∃ (f : B.Hom1 x y) (α : B.Hom2 (B.comp1 g f) h), IsStableUniversalOuter2Horn2 B g h f α

/-- Kan-type `Λ²₀` filling: every `Λ²₀` horn has a filler with an invertible 2-cell. -/
def HasInvertibleOuter2Horn0 (B : Strict2Cat) : Prop :=
  ∀ {x y z : B.Obj} (f : B.Hom1 x y) (h : B.Hom1 x z),
    ∃ (g : B.Hom1 y z) (α : B.Hom2 (B.comp1 g f) h), IsIso2 B α

/-- Kan-type `Λ²₂` filling: every `Λ²₂` horn has a filler with an invertible 2-cell. -/
def HasInvertibleOuter2Horn2 (B : Strict2Cat) : Prop :=
  ∀ {x y z : B.Obj} (g : B.Hom1 y z) (h : B.Hom1 x z),
    ∃ (f : B.Hom1 x y) (α : B.Hom2 (B.comp1 g f) h), IsIso2 B α

/-! ## Section 4: Non-Degenerate Positive and Negative Witnesses -/

/-- Positive witness 1: a 1-object strict 2-category whose 1-morphisms form `ℤ/2` (`Bool` under
    `xor`) and whose 2-endomorphisms form `(Bool, &&, true)`. Every 1-morphism has both left
    and right adjoints, yet `false` is a non-invertible 2-cell (not a 2-groupoid). -/
def monoidEndo2Cat : Strict2Cat where
  Obj := Unit
  Hom1 _ _ := Bool
  id1 _ := false
  comp1 a b := xor a b
  id1_comp1 f := by cases f <;> rfl
  comp1_id1 f := by cases f <;> rfl
  comp1_assoc h g f := by cases h <;> cases g <;> cases f <;> rfl
  Hom2 f g := PLift (f = g) × Bool
  id2 _ := ⟨PLift.up rfl, true⟩
  vcomp β α := ⟨PLift.up (α.1.down.trans β.1.down), β.2 && α.2⟩
  id2_vcomp α := by rcases α with ⟨⟨h⟩, b⟩; cases b <;> rfl
  vcomp_id2 α := by rcases α with ⟨⟨h⟩, b⟩; cases b <;> rfl
  vcomp_assoc γ β α := by
    rcases γ with ⟨⟨h3⟩, c⟩; rcases β with ⟨⟨h2⟩, b⟩; rcases α with ⟨⟨h1⟩, a⟩
    cases a <;> cases b <;> cases c <;> rfl
  lwhisker := fun {_ _ _} g {_ _} α => ⟨PLift.up (congrArg (xor g) α.1.down), α.2⟩
  rwhisker β f := ⟨PLift.up (congrArg (fun x => xor x f) β.1.down), β.2⟩
  lwhisker_id2 _ _ := rfl
  rwhisker_id2 _ _ := rfl
  lwhisker_vcomp := fun {_ _ _} _ {_ _ _} _ _ => rfl
  rwhisker_vcomp _ _ _ := rfl
  interchange β α := by
    rcases β with ⟨⟨h1⟩, b⟩; rcases α with ⟨⟨h2⟩, a⟩
    cases a <;> cases b <;> rfl
  lwhisker_id1 {x y f₁ f₂} α := by
    rcases α with ⟨⟨h⟩, b⟩
    subst h
    cases f₁ <;> rfl
  rwhisker_id1 {x y g₁ g₂} β := by
    rcases β with ⟨⟨h⟩, b⟩
    subst h
    cases g₁ <;> rfl
  lwhisker_comp1 {w x y z} h g {f₁ f₂} α := by
    rcases α with ⟨⟨heq⟩, b⟩
    subst heq
    cases h <;> cases g <;> cases f₁ <;> rfl
  rwhisker_comp1 {w x y z} {h₁ h₂} γ g f := by
    rcases γ with ⟨⟨heq⟩, b⟩
    subst heq
    cases h₁ <;> cases g <;> cases f <;> rfl
  whisker_assoc {w x y z} h {g₁ g₂} β f := by
    rcases β with ⟨⟨heq⟩, b⟩
    subst heq
    cases h <;> cases g₁ <;> cases f <;> rfl

/-- Positive witness 2: a non-trivial strict 2-groupoid (`ℤ/2` as a locally discrete 2-category). -/
def z2Groupoid2Cat : Strict2Cat where
  Obj := Unit
  Hom1 _ _ := Bool
  id1 _ := false
  comp1 a b := xor a b
  id1_comp1 f := by cases f <;> rfl
  comp1_id1 f := by cases f <;> rfl
  comp1_assoc h g f := by cases h <;> cases g <;> cases f <;> rfl
  Hom2 f g := PLift (f = g)
  id2 _ := PLift.up rfl
  vcomp β α := PLift.up (α.down.trans β.down)
  id2_vcomp _ := rfl
  vcomp_id2 _ := rfl
  vcomp_assoc _ _ _ := rfl
  lwhisker := fun {_ _ _} g {_ _} α => PLift.up (congrArg (xor g) α.down)
  rwhisker β f := PLift.up (congrArg (fun x => xor x f) β.down)
  lwhisker_id2 _ _ := rfl
  rwhisker_id2 _ _ := rfl
  lwhisker_vcomp := fun {_ _ _} _ {_ _ _} _ _ => rfl
  rwhisker_vcomp _ _ _ := rfl
  interchange _ _ := rfl
  lwhisker_id1 {x y f₁ f₂} α := by
    rcases α with ⟨h⟩; subst h; cases f₁ <;> rfl
  rwhisker_id1 {x y g₁ g₂} β := by
    rcases β with ⟨h⟩; subst h; cases g₁ <;> rfl
  lwhisker_comp1 {w x y z} h g {f₁ f₂} α := by
    rcases α with ⟨heq⟩; subst heq; cases h <;> cases g <;> cases f₁ <;> rfl
  rwhisker_comp1 {w x y z} {h₁ h₂} γ g f := by
    rcases γ with ⟨heq⟩; subst heq; cases h₁ <;> cases g <;> cases f <;> rfl
  whisker_assoc {w x y z} h {g₁ g₂} β f := by
    rcases β with ⟨heq⟩; subst heq; cases h <;> cases g₁ <;> cases f <;> rfl

/-- Negative witness: the walking 1-morphism 2-category `false → true` with trivial 2-cells. -/
def walkingArrow2Cat : Strict2Cat where
  Obj := Bool
  Hom1 a b := PLift (a = true → b = true)
  id1 _ := PLift.up id
  comp1 g f := PLift.up (fun h => g.down (f.down h))
  id1_comp1 _ := rfl
  comp1_id1 _ := rfl
  comp1_assoc _ _ _ := rfl
  Hom2 f g := PLift (f = g)
  id2 _ := PLift.up rfl
  vcomp β α := PLift.up (α.down.trans β.down)
  id2_vcomp _ := rfl
  vcomp_id2 _ := rfl
  vcomp_assoc _ _ _ := rfl
  lwhisker := fun {_ _ _} _ {_ _} _ => PLift.up rfl
  rwhisker _ _ := PLift.up rfl
  lwhisker_id2 _ _ := rfl
  rwhisker_id2 _ _ := rfl
  lwhisker_vcomp := fun {_ _ _} _ {_ _ _} _ _ => rfl
  rwhisker_vcomp _ _ _ := rfl
  interchange _ _ := rfl
  lwhisker_id1 _ := rfl
  rwhisker_id1 _ := rfl
  lwhisker_comp1 := fun {_ _ _ _} _ _ {_ _} _ => rfl
  rwhisker_comp1 _ _ _ := rfl
  whisker_assoc := fun {_ _ _ _} _ {_ _} _ _ => rfl

/-! ## Section 5: Main Theorem -/

/--
Main theorem for MO 55669 (*Nerve: Groupoids -> Kan Complexes. Nerve: Bicategories w. adjoints -> ?*):
1. **Inner 2-horn filling**: Every strict 2-category `B` satisfies `HasInner2HornFiller B`.
2. **Outer `Λ²₀`-horn characterization**: `HasLeftAdjoints B ↔ HasStableUniversalOuter2Horn0 B`.
3. **Outer `Λ²₂`-horn characterization**: `HasRightAdjoints B ↔ HasStableUniversalOuter2Horn2 B`.
4. **2-Groupoid / Kan-complex collapse**: If `All2CellsInvertible B`, then
   `HasAdjoints B ↔ IsTwoGroupoid B` and
   `IsTwoGroupoid B ↔ (HasInvertibleOuter2Horn0 B ∧ HasInvertibleOuter2Horn2 B)`.
5. **Non-degenerate positive & negative witnesses**:
   - `monoidEndo2Cat`: has 2 distinct 1-morphisms, satisfies `HasAdjoints`,
     `HasStableUniversalOuter2Horn0`, and `HasStableUniversalOuter2Horn2`, yet
     `¬ All2CellsInvertible monoidEndo2Cat`.
   - `z2Groupoid2Cat`: satisfies `IsTwoGroupoid`, `HasInvertibleOuter2Horn0`, and
     `HasInvertibleOuter2Horn2`.
   - `walkingArrow2Cat`: fails `HasLeftAdjoints`, `HasRightAdjoints`,
     `HasOuter2Horn0Filler`, and `HasOuter2Horn2Filler`.
-/
theorem main :
    (∀ B : Strict2Cat, HasInner2HornFiller B) ∧
    (∀ B : Strict2Cat, HasLeftAdjoints B ↔ HasStableUniversalOuter2Horn0 B) ∧
    (∀ B : Strict2Cat, HasRightAdjoints B ↔ HasStableUniversalOuter2Horn2 B) ∧
    (∀ B : Strict2Cat, All2CellsInvertible B →
      (HasAdjoints B ↔ IsTwoGroupoid B) ∧
      (IsTwoGroupoid B ↔ (HasInvertibleOuter2Horn0 B ∧ HasInvertibleOuter2Horn2 B))) ∧
    ((∃ (x : monoidEndo2Cat.Obj) (f g : monoidEndo2Cat.Hom1 x x), f ≠ g) ∧
      HasAdjoints monoidEndo2Cat ∧
      HasStableUniversalOuter2Horn0 monoidEndo2Cat ∧
      HasStableUniversalOuter2Horn2 monoidEndo2Cat ∧
      ¬ All2CellsInvertible monoidEndo2Cat) ∧
    (IsTwoGroupoid z2Groupoid2Cat ∧
      HasInvertibleOuter2Horn0 z2Groupoid2Cat ∧
      HasInvertibleOuter2Horn2 z2Groupoid2Cat) ∧
    (¬ HasLeftAdjoints walkingArrow2Cat ∧
      ¬ HasRightAdjoints walkingArrow2Cat ∧
      ¬ HasOuter2Horn0Filler walkingArrow2Cat ∧
      ¬ HasOuter2Horn2Filler walkingArrow2Cat) := by
  sorry

end OMA.S_mo_55669
