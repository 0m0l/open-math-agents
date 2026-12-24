import Mathlib.Init

/-!
# MathOverflow 298299: Gurski's Definition of a Strict Functor of Tricategories

This file formalizes the mathematical question raised in MathOverflow 298299:
1. In the bicategory parallel, a strict pseudofunctor (strictly preserving 1-cell
   composition and identities with identity constraint 2-cells `χ, ι`)
   automatically preserves the associator `a` and unitors `l, r` via the
   pseudofunctor coherence axioms.
2. In a tricategory (locally strict with invertible structural 2-cells `a, l, r`
   and invertible structural 3-cell modifications `π, λ, μ, ρ` satisfying the
   Stasheff `K₅` associahedron axiom and the left/right unit axioms `TA2, TA3`),
   a strict trihomomorphism (strictly preserving `⊗, I, a, l, r` with identity
   constraint cells `χ, ι, ω, γ, δ` and satisfying Gurski's two trihomomorphism
   coherence axioms for `π` and `μ`) automatically preserves all four
   modifications `π, μ, λ, ρ` — explaining why Gurski's definition does not need
   to impose preservation of `(π, λ, μ, ρ)` as separate axioms.
3. Conversely, if one drops the trihomomorphism coherence axioms and only
   requires a strict map of underlying tricategory data preserving `⊗, I, a, l, r`,
   then preservation of `(π, λ, μ, ρ)` is NOT implied: there exist concrete
   non-degenerate counterexamples failing to preserve `π` (while preserving
   `a, l, r, λ, μ, ρ`) and failing to preserve `μ` (while preserving `a, l, r, π, λ, ρ`).
-/

namespace OMA.S_mo_298299

/-! ## Part 1: Bicategories and Strict Pseudofunctors -/

/-- A bicategory with 0-cells, 1-cells, 2-cells, vertical and horizontal
    composition, and structural associator and unitors. -/
structure Bicategory where
  Obj : Type
  Hom : Obj → Obj → Type
  Cell : ∀ {x y : Obj}, Hom x y → Hom x y → Type
  id1 : ∀ x : Obj, Hom x x
  comp1 : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id2 : ∀ {x y : Obj} (f : Hom x y), Cell f f
  vcomp : ∀ {x y : Obj} {f g h : Hom x y}, Cell g h → Cell f g → Cell f h
  hcomp : ∀ {x y z : Obj} {f₁ f₂ : Hom x y} {g₁ g₂ : Hom y z},
    Cell g₁ g₂ → Cell f₁ f₂ → Cell (comp1 g₁ f₁) (comp1 g₂ f₂)
  vcomp_id_left : ∀ {x y} {f g : Hom x y} (α : Cell f g), vcomp (id2 g) α = α
  vcomp_id_right : ∀ {x y} {f g : Hom x y} (α : Cell f g), vcomp α (id2 f) = α
  vcomp_assoc : ∀ {x y} {f g h k : Hom x y} (γ : Cell h k) (β : Cell g h) (α : Cell f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  hcomp_id : ∀ {x y z} (g : Hom y z) (f : Hom x y),
    hcomp (id2 g) (id2 f) = id2 (comp1 g f)
  interchange : ∀ {x y z} {f₁ f₂ f₃ : Hom x y} {g₁ g₂ g₃ : Hom y z}
    (β₂ : Cell g₂ g₃) (β₁ : Cell g₁ g₂) (α₂ : Cell f₂ f₃) (α₁ : Cell f₁ f₂),
    vcomp (hcomp β₂ α₂) (hcomp β₁ α₁) = hcomp (vcomp β₂ β₁) (vcomp α₂ α₁)
  a : ∀ {w x y z} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    Cell (comp1 (comp1 h g) f) (comp1 h (comp1 g f))
  l : ∀ {x y} (f : Hom x y), Cell (comp1 (id1 y) f) f
  r : ∀ {x y} (f : Hom x y), Cell (comp1 f (id1 x)) f

/-- A pseudofunctor (homomorphism of bicategories) with constraint 2-cells `χ, ι`
    and standard associativity and unit coherence laws. -/
structure Pseudofunctor (B C : Bicategory) where
  obj : B.Obj → C.Obj
  map1 : ∀ {x y}, B.Hom x y → C.Hom (obj x) (obj y)
  map2 : ∀ {x y} {f g : B.Hom x y}, B.Cell f g → C.Cell (map1 f) (map1 g)
  map2_id : ∀ {x y} (f : B.Hom x y), map2 (B.id2 f) = C.id2 (map1 f)
  map2_vcomp : ∀ {x y} {f g h : B.Hom x y} (β : B.Cell g h) (α : B.Cell f g),
    map2 (B.vcomp β α) = C.vcomp (map2 β) (map2 α)
  χ : ∀ {x y z} (g : B.Hom y z) (f : B.Hom x y),
    C.Cell (C.comp1 (map1 g) (map1 f)) (map1 (B.comp1 g f))
  ι : ∀ x : B.Obj, C.Cell (C.id1 (obj x)) (map1 (B.id1 x))
  assoc_coh : ∀ {w x y z} (h : B.Hom y z) (g : B.Hom x y) (f : B.Hom w x),
    C.vcomp (map2 (B.a h g f))
      (C.vcomp (χ (B.comp1 h g) f) (C.hcomp (χ h g) (C.id2 (map1 f)))) =
    C.vcomp (χ h (B.comp1 g f))
      (C.vcomp (C.hcomp (C.id2 (map1 h)) (χ g f)) (C.a (map1 h) (map1 g) (map1 f)))
  left_unit_coh : ∀ {x y} (f : B.Hom x y),
    C.vcomp (map2 (B.l f))
      (C.vcomp (χ (B.id1 y) f) (C.hcomp (ι y) (C.id2 (map1 f)))) =
    C.l (map1 f)
  right_unit_coh : ∀ {x y} (f : B.Hom x y),
    C.vcomp (map2 (B.r f))
      (C.vcomp (χ f (B.id1 x)) (C.hcomp (C.id2 (map1 f)) (ι x))) =
    C.r (map1 f)

/-- A pseudofunctor is strict when it strictly preserves 1-cell composition and
    identities and its constraint 2-cells `χ, ι` are identities. -/
structure IsStrictPseudofunctor {B C : Bicategory} (F : Pseudofunctor B C) : Prop where
  map1_comp : ∀ {x y z} (g : B.Hom y z) (f : B.Hom x y),
    F.map1 (B.comp1 g f) = C.comp1 (F.map1 g) (F.map1 f)
  map1_id : ∀ x, F.map1 (B.id1 x) = C.id1 (F.obj x)
  χ_id : ∀ {x y z} (g : B.Hom y z) (f : B.Hom x y),
    HEq (F.χ g f) (C.id2 (C.comp1 (F.map1 g) (F.map1 f)))
  ι_id : ∀ x, HEq (F.ι x) (C.id2 (C.id1 (F.obj x)))

/-! ## Part 2: Tricategories (Locally Strict with Weak `a, l, r` and Modifications `π, λ, μ, ρ`) -/

/-- Underlying 3-dimensional globular data and algebraic operations of a locally
    strict tricategory (strict hom-2-categories, horizontal 1-cell composition
    and whiskering, invertible structural 2-cells `a, l, r` with naturality). -/
structure TricategoryCore where
  Obj : Type
  Cell1 : Obj → Obj → Type
  Cell2 : ∀ {x y : Obj}, Cell1 x y → Cell1 x y → Type
  Cell3 : ∀ {x y : Obj} {f g : Cell1 x y}, Cell2 f g → Cell2 f g → Type
  -- Local strict 2-category structure
  id2 : ∀ {x y} (f : Cell1 x y), Cell2 f f
  comp2 : ∀ {x y} {f g h : Cell1 x y}, Cell2 g h → Cell2 f g → Cell2 f h
  comp2_id_left : ∀ {x y} {f g : Cell1 x y} (α : Cell2 f g), comp2 (id2 g) α = α
  comp2_id_right : ∀ {x y} {f g : Cell1 x y} (α : Cell2 f g), comp2 α (id2 f) = α
  comp2_assoc : ∀ {x y} {f g h k : Cell1 x y} (γ : Cell2 h k) (β : Cell2 g h) (α : Cell2 f g),
    comp2 (comp2 γ β) α = comp2 γ (comp2 β α)
  id3 : ∀ {x y} {f g : Cell1 x y} (α : Cell2 f g), Cell3 α α
  vcomp3 : ∀ {x y} {f g : Cell1 x y} {α β γ : Cell2 f g}, Cell3 β γ → Cell3 α β → Cell3 α γ
  vcomp3_id_left : ∀ {x y} {f g : Cell1 x y} {α β : Cell2 f g} (θ : Cell3 α β),
    vcomp3 (id3 β) θ = θ
  vcomp3_id_right : ∀ {x y} {f g : Cell1 x y} {α β : Cell2 f g} (θ : Cell3 α β),
    vcomp3 θ (id3 α) = θ
  vcomp3_assoc : ∀ {x y} {f g : Cell1 x y} {α β γ δ : Cell2 f g}
    (θ₃ : Cell3 γ δ) (θ₂ : Cell3 β γ) (θ₁ : Cell3 α β),
    vcomp3 (vcomp3 θ₃ θ₂) θ₁ = vcomp3 θ₃ (vcomp3 θ₂ θ₁)
  hcomp3 : ∀ {x y} {f g h : Cell1 x y} {α₁ α₂ : Cell2 f g} {β₁ β₂ : Cell2 g h},
    Cell3 β₁ β₂ → Cell3 α₁ α₂ → Cell3 (comp2 β₁ α₁) (comp2 β₂ α₂)
  hcomp3_id : ∀ {x y} {f g h : Cell1 x y} (β : Cell2 g h) (α : Cell2 f g),
    hcomp3 (id3 β) (id3 α) = id3 (comp2 β α)
  interchange3 : ∀ {x y} {f g h : Cell1 x y}
    {α₁ α₂ α₃ : Cell2 f g} {β₁ β₂ β₃ : Cell2 g h}
    (η₂ : Cell3 β₂ β₃) (η₁ : Cell3 β₁ β₂) (θ₂ : Cell3 α₂ α₃) (θ₁ : Cell3 α₁ α₂),
    vcomp3 (hcomp3 η₂ θ₂) (hcomp3 η₁ θ₁) = hcomp3 (vcomp3 η₂ η₁) (vcomp3 θ₂ θ₁)
  hcomp3_assoc : ∀ {x y} {f g h k : Cell1 x y}
    {α₁ α₂ : Cell2 f g} {β₁ β₂ : Cell2 g h} {γ₁ γ₂ : Cell2 h k}
    (ζ : Cell3 γ₁ γ₂) (η : Cell3 β₁ β₂) (θ : Cell3 α₁ α₂),
    HEq (hcomp3 (hcomp3 ζ η) θ) (hcomp3 ζ (hcomp3 η θ))
  hcomp3_id2_left : ∀ {x y} {f g : Cell1 x y} {α β : Cell2 f g} (θ : Cell3 α β),
    HEq (hcomp3 (id3 (id2 g)) θ) θ
  hcomp3_id2_right : ∀ {x y} {f g : Cell1 x y} {α β : Cell2 f g} (θ : Cell3 α β),
    HEq (hcomp3 θ (id3 (id2 f))) θ
  -- Horizontal 1-cell composition and whiskering
  id1 : ∀ x : Obj, Cell1 x x
  comp1 : ∀ {x y z : Obj}, Cell1 y z → Cell1 x y → Cell1 x z
  whiskerL2 : ∀ {x y z} (g : Cell1 y z) {f₁ f₂ : Cell1 x y},
    Cell2 f₁ f₂ → Cell2 (comp1 g f₁) (comp1 g f₂)
  whiskerR2 : ∀ {x y z} {g₁ g₂ : Cell1 y z},
    Cell2 g₁ g₂ → (f : Cell1 x y) → Cell2 (comp1 g₁ f) (comp1 g₂ f)
  whiskerL2_id : ∀ {x y z} (g : Cell1 y z) (f : Cell1 x y),
    whiskerL2 g (id2 f) = id2 (comp1 g f)
  whiskerR2_id : ∀ {x y z} (g : Cell1 y z) (f : Cell1 x y),
    whiskerR2 (id2 g) f = id2 (comp1 g f)
  whiskerL2_comp : ∀ {x y z} (g : Cell1 y z) {f₁ f₂ f₃ : Cell1 x y}
    (β : Cell2 f₂ f₃) (α : Cell2 f₁ f₂),
    whiskerL2 g (comp2 β α) = comp2 (whiskerL2 g β) (whiskerL2 g α)
  whiskerR2_comp : ∀ {x y z} {g₁ g₂ g₃ : Cell1 y z}
    (β : Cell2 g₂ g₃) (α : Cell2 g₁ g₂) (f : Cell1 x y),
    whiskerR2 (comp2 β α) f = comp2 (whiskerR2 β f) (whiskerR2 α f)
  whiskerL3 : ∀ {x y z} (g : Cell1 y z) {f₁ f₂ : Cell1 x y} {α β : Cell2 f₁ f₂},
    Cell3 α β → Cell3 (whiskerL2 g α) (whiskerL2 g β)
  whiskerR3 : ∀ {x y z} {g₁ g₂ : Cell1 y z} {α β : Cell2 g₁ g₂},
    Cell3 α β → (f : Cell1 x y) → Cell3 (whiskerR2 α f) (whiskerR2 β f)
  whiskerL3_id : ∀ {x y z} (g : Cell1 y z) {f₁ f₂ : Cell1 x y} (α : Cell2 f₁ f₂),
    whiskerL3 g (id3 α) = id3 (whiskerL2 g α)
  whiskerR3_id : ∀ {x y z} {g₁ g₂ : Cell1 y z} (α : Cell2 g₁ g₂) (f : Cell1 x y),
    whiskerR3 (id3 α) f = id3 (whiskerR2 α f)
  whiskerL3_vcomp : ∀ {x y z} (g : Cell1 y z) {f₁ f₂ : Cell1 x y} {α β γ : Cell2 f₁ f₂}
    (θ₂ : Cell3 β γ) (θ₁ : Cell3 α β),
    whiskerL3 g (vcomp3 θ₂ θ₁) = vcomp3 (whiskerL3 g θ₂) (whiskerL3 g θ₁)
  whiskerR3_vcomp : ∀ {x y z} {g₁ g₂ : Cell1 y z} {α β γ : Cell2 g₁ g₂}
    (θ₂ : Cell3 β γ) (θ₁ : Cell3 α β) (f : Cell1 x y),
    whiskerR3 (vcomp3 θ₂ θ₁) f = vcomp3 (whiskerR3 θ₂ f) (whiskerR3 θ₁ f)
  -- Structural invertible 2-cells a, l, r
  a : ∀ {w x y z} (h : Cell1 y z) (g : Cell1 x y) (f : Cell1 w x),
    Cell2 (comp1 (comp1 h g) f) (comp1 h (comp1 g f))
  a_inv : ∀ {w x y z} (h : Cell1 y z) (g : Cell1 x y) (f : Cell1 w x),
    Cell2 (comp1 h (comp1 g f)) (comp1 (comp1 h g) f)
  a_inv_left : ∀ {w x y z} (h : Cell1 y z) (g : Cell1 x y) (f : Cell1 w x),
    comp2 (a_inv h g f) (a h g f) = id2 (comp1 (comp1 h g) f)
  a_inv_right : ∀ {w x y z} (h : Cell1 y z) (g : Cell1 x y) (f : Cell1 w x),
    comp2 (a h g f) (a_inv h g f) = id2 (comp1 h (comp1 g f))
  l : ∀ {x y} (f : Cell1 x y), Cell2 (comp1 (id1 y) f) f
  l_inv : ∀ {x y} (f : Cell1 x y), Cell2 f (comp1 (id1 y) f)
  l_inv_left : ∀ {x y} (f : Cell1 x y), comp2 (l_inv f) (l f) = id2 (comp1 (id1 y) f)
  l_inv_right : ∀ {x y} (f : Cell1 x y), comp2 (l f) (l_inv f) = id2 f
  r : ∀ {x y} (f : Cell1 x y), Cell2 (comp1 f (id1 x)) f
  r_inv : ∀ {x y} (f : Cell1 x y), Cell2 f (comp1 f (id1 x))
  r_inv_left : ∀ {x y} (f : Cell1 x y), comp2 (r_inv f) (r f) = id2 (comp1 f (id1 x))
  r_inv_right : ∀ {x y} (f : Cell1 x y), comp2 (r f) (r_inv f) = id2 f
  -- 2-naturality of a, l, r
  a_nat1 : ∀ {w x y z} {h₁ h₂ : Cell1 y z} (γ : Cell2 h₁ h₂) (g : Cell1 x y) (f : Cell1 w x),
    comp2 (a h₂ g f) (whiskerR2 (whiskerR2 γ g) f) = comp2 (whiskerR2 γ (comp1 g f)) (a h₁ g f)
  a_nat2 : ∀ {w x y z} (h : Cell1 y z) {g₁ g₂ : Cell1 x y} (β : Cell2 g₁ g₂) (f : Cell1 w x),
    comp2 (a h g₂ f) (whiskerR2 (whiskerL2 h β) f) = comp2 (whiskerL2 h (whiskerR2 β f)) (a h g₁ f)
  a_nat3 : ∀ {w x y z} (h : Cell1 y z) (g : Cell1 x y) {f₁ f₂ : Cell1 w x} (α : Cell2 f₁ f₂),
    comp2 (a h g f₂) (whiskerL2 (comp1 h g) α) = comp2 (whiskerL2 h (whiskerL2 g α)) (a h g f₁)
  l_nat2 : ∀ {x y} {f₁ f₂ : Cell1 x y} (α : Cell2 f₁ f₂),
    comp2 (l f₂) (whiskerL2 (id1 y) α) = comp2 α (l f₁)
  l_nat3 : ∀ {x y} {f₁ f₂ : Cell1 x y} {α β : Cell2 f₁ f₂} (θ : Cell3 α β),
    HEq (hcomp3 (id3 (l f₂)) (whiskerL3 (id1 y) θ)) (hcomp3 θ (id3 (l f₁)))
  r_nat2 : ∀ {x y} {f₁ f₂ : Cell1 x y} (α : Cell2 f₁ f₂),
    comp2 (r f₂) (whiskerR2 α (id1 x)) = comp2 α (r f₁)
  r_nat3 : ∀ {x y} {f₁ f₂ : Cell1 x y} {α β : Cell2 f₁ f₂} (θ : Cell3 α β),
    HEq (hcomp3 (id3 (r f₂)) (whiskerR3 θ (id1 x))) (hcomp3 θ (id3 (r f₁)))

/-- Transporting a 3-cell along equalities of its boundary 2-cells. -/
def TricategoryCore.reidx3 (T : TricategoryCore) {x y : T.Obj} {f g : T.Cell1 x y}
    {α α' β β' : T.Cell2 f g} (hα : α = α') (hβ : β = β') (θ : T.Cell3 α β) :
    T.Cell3 α' β' :=
  hα ▸ hβ ▸ θ

/-- Pentagon LHS 2-cell for four composable 1-cells. -/
def TricategoryCore.pentLHS (T : TricategoryCore) {v w x y z : T.Obj}
    (k : T.Cell1 y z) (h : T.Cell1 x y) (g : T.Cell1 w x) (f : T.Cell1 v w) :
    T.Cell2 (T.comp1 (T.comp1 (T.comp1 k h) g) f) (T.comp1 k (T.comp1 h (T.comp1 g f))) :=
  T.comp2 (T.whiskerL2 k (T.a h g f))
    (T.comp2 (T.a k (T.comp1 h g) f) (T.whiskerR2 (T.a k h g) f))

/-- Pentagon RHS 2-cell for four composable 1-cells. -/
def TricategoryCore.pentRHS (T : TricategoryCore) {v w x y z : T.Obj}
    (k : T.Cell1 y z) (h : T.Cell1 x y) (g : T.Cell1 w x) (f : T.Cell1 v w) :
    T.Cell2 (T.comp1 (T.comp1 (T.comp1 k h) g) f) (T.comp1 k (T.comp1 h (T.comp1 g f))) :=
  T.comp2 (T.a k h (T.comp1 g f)) (T.a (T.comp1 k h) g f)

/-- Left triangle LHS 2-cell for `λ`. -/
def TricategoryCore.lamLHS (T : TricategoryCore) {x y z : T.Obj}
    (g : T.Cell1 y z) (f : T.Cell1 x y) :
    T.Cell2 (T.comp1 (T.comp1 (T.id1 z) g) f) (T.comp1 g f) :=
  T.whiskerR2 (T.l g) f

/-- Left triangle RHS 2-cell for `λ`. -/
def TricategoryCore.lamRHS (T : TricategoryCore) {x y z : T.Obj}
    (g : T.Cell1 y z) (f : T.Cell1 x y) :
    T.Cell2 (T.comp1 (T.comp1 (T.id1 z) g) f) (T.comp1 g f) :=
  T.comp2 (T.l (T.comp1 g f)) (T.a (T.id1 z) g f)

/-- Middle triangle LHS 2-cell for `μ`. -/
def TricategoryCore.muLHS (T : TricategoryCore) {x y z : T.Obj}
    (g : T.Cell1 y z) (f : T.Cell1 x y) :
    T.Cell2 (T.comp1 (T.comp1 g (T.id1 y)) f) (T.comp1 g f) :=
  T.whiskerR2 (T.r g) f

/-- Middle triangle RHS 2-cell for `μ`. -/
def TricategoryCore.muRHS (T : TricategoryCore) {x y z : T.Obj}
    (g : T.Cell1 y z) (f : T.Cell1 x y) :
    T.Cell2 (T.comp1 (T.comp1 g (T.id1 y)) f) (T.comp1 g f) :=
  T.comp2 (T.whiskerL2 g (T.l f)) (T.a g (T.id1 y) f)

/-- Right triangle LHS 2-cell for `ρ`. -/
def TricategoryCore.rhoLHS (T : TricategoryCore) {x y z : T.Obj}
    (g : T.Cell1 y z) (f : T.Cell1 x y) :
    T.Cell2 (T.comp1 (T.comp1 g f) (T.id1 x)) (T.comp1 g f) :=
  T.r (T.comp1 g f)

/-- Right triangle RHS 2-cell for `ρ`. -/
def TricategoryCore.rhoRHS (T : TricategoryCore) {x y z : T.Obj}
    (g : T.Cell1 y z) (f : T.Cell1 x y) :
    T.Cell2 (T.comp1 (T.comp1 g f) (T.id1 x)) (T.comp1 g f) :=
  T.comp2 (T.whiskerL2 g (T.r f)) (T.a g f (T.id1 x))

/-- An invertible 3-cell in a tricategory core. -/
structure Cell3Iso (T : TricategoryCore) {x y : T.Obj} {f g : T.Cell1 x y}
    (α β : T.Cell2 f g) where
  hom : T.Cell3 α β
  inv : T.Cell3 β α
  inv_left : T.vcomp3 inv hom = T.id3 α
  inv_right : T.vcomp3 hom inv = T.id3 β

/-- A tricategory: a `TricategoryCore` equipped with invertible modifications
    `π, λ, μ, ρ` satisfying the Stasheff `K₅` associahedron axiom and the
    left/right normalization axioms `TA2` and `TA3`. -/
structure Tricategory extends TricategoryCore where
  π : ∀ {v w x y z} (k : Cell1 y z) (h : Cell1 x y) (g : Cell1 w x) (f : Cell1 v w),
    Cell3Iso toTricategoryCore (toTricategoryCore.pentLHS k h g f) (toTricategoryCore.pentRHS k h g f)
  lam : ∀ {x y z} (g : Cell1 y z) (f : Cell1 x y),
    Cell3Iso toTricategoryCore (toTricategoryCore.lamLHS g f) (toTricategoryCore.lamRHS g f)
  mu : ∀ {x y z} (g : Cell1 y z) (f : Cell1 x y),
    Cell3Iso toTricategoryCore (toTricategoryCore.muLHS g f) (toTricategoryCore.muRHS g f)
  rho : ∀ {x y z} (g : Cell1 y z) (f : Cell1 x y),
    Cell3Iso toTricategoryCore (toTricategoryCore.rhoLHS g f) (toTricategoryCore.rhoRHS g f)
  -- Stasheff K₅ associahedron coherence axiom (6 pentagon faces)
  k5 : ∀ {u v w x y z}
    (m : Cell1 y z) (k : Cell1 x y) (h : Cell1 w x) (g : Cell1 v w) (f : Cell1 u v),
    let sL1 := hcomp3 (id3 (comp2 (whiskerL2 m (whiskerL2 k (a h g f)))
        (comp2 (whiskerL2 m (a k (comp1 h g) f)) (a m (comp1 k (comp1 h g)) f))))
      (whiskerR3 (π m k h g).hom f)
    let sL2 := hcomp3 (id3 (whiskerL2 m (whiskerL2 k (a h g f))))
      (hcomp3 (π m k (comp1 h g) f).hom (id3 (whiskerR2 (a (comp1 m k) h g) f)))
    let sL3 := hcomp3 (id3 (a m k (comp1 h (comp1 g f))))
      (π (comp1 m k) h g f).hom
    let sR1 := hcomp3 (whiskerL3 m (π k h g f).hom)
      (id3 (comp2 (a m (comp1 (comp1 k h) g) f)
        (comp2 (whiskerR2 (a m (comp1 k h) g) f) (whiskerR2 (whiskerR2 (a m k h) g) f))))
    let sR2 := hcomp3 (id3 (whiskerL2 m (a k h (comp1 g f))))
      (hcomp3 (π m (comp1 k h) g f).hom (id3 (whiskerR2 (whiskerR2 (a m k h) g) f)))
    let sR3 := hcomp3 (π m k h (comp1 g f)).hom (id3 (a (comp1 (comp1 m k) h) g f))
    ∃ (hL12 hL23 hR12 hR23 hStart hEnd : _),
      vcomp3 sL3 (vcomp3 (toTricategoryCore.reidx3 hL12 hL23 sL2) (toTricategoryCore.reidx3 hStart rfl sL1)) =
      toTricategoryCore.reidx3 rfl hEnd (vcomp3 sR3 (vcomp3 (toTricategoryCore.reidx3 hR12 hR23 sR2) sR1))
  -- Left unit coherence axiom TA2: relates π(h, 1, g, f), λ(g, f), μ(h, g), and μ(h, g·f)
  ta2 : ∀ {w x y z} (h : Cell1 y z) (g : Cell1 x y) (f : Cell1 w x),
    let pA1 := hcomp3 (id3 (a h g f)) (whiskerR3 (mu h g).hom f)
    let pA2 := hcomp3 (whiskerL3 h (lam g f).hom)
      (id3 (comp2 (a h (comp1 (id1 y) g) f) (whiskerR2 (a h (id1 y) g) f)))
    let pA3 := hcomp3 (id3 (whiskerL2 h (l (comp1 g f)))) (π h (id1 y) g f).hom
    let pB := hcomp3 (mu h (comp1 g f)).hom (id3 (a (comp1 h (id1 y)) g f))
    ∃ (h1 h2 h3 : _),
      vcomp3 (toTricategoryCore.reidx3 h2 h3 pA3) (vcomp3 (toTricategoryCore.reidx3 h1 rfl pA2) pA1) =
      toTricategoryCore.reidx3 (a_nat1 (r h) g f).symm rfl pB
  -- Right unit coherence axiom TA3: relates π(h, g, 1, f), ρ(h, g), μ(g, f), and μ(h·g, f)
  ta3 : ∀ {w x y z} (h : Cell1 y z) (g : Cell1 x y) (f : Cell1 w x),
    let qA1 := hcomp3 (id3 (a h g f)) (whiskerR3 (rho h g).hom f)
    let qA2 := hcomp3 (whiskerL3 h (mu g f).hom)
      (id3 (comp2 (a h (comp1 g (id1 x)) f) (whiskerR2 (a h g (id1 x)) f)))
    let qA3 := hcomp3 (id3 (whiskerL2 h (whiskerL2 g (l f)))) (π h g (id1 x) f).hom
    let qB := hcomp3 (id3 (a h g f)) (mu (comp1 h g) f).hom
    ∃ (h1 h2 h3 : _),
      vcomp3 (toTricategoryCore.reidx3 h2 h3 qA3) (vcomp3 (toTricategoryCore.reidx3 h1 rfl qA2) qA1) = qB

/-! ## Part 3: Strict Underlying Maps vs. Gurski's Strict Trihomomorphisms -/

/-- A strict map of underlying tricategory data: strictly preserves all 0/1/2/3-cell
    operations (`id1, comp1, id2, comp2, id3, vcomp3, hcomp3, whiskerL/R`) AND
    strictly preserves the structural 2-cells `a, l, r` (Gurski's strictness
    condition on `a, l, r`), WITHOUT assuming the trihomomorphism coherence
    axioms for `π` and `μ`. -/
structure StrictUnderlyingMap (T T' : Tricategory) where
  obj : T.Obj → T'.Obj
  map1 : ∀ {x y}, T.Cell1 x y → T'.Cell1 (obj x) (obj y)
  map2 : ∀ {x y} {f g : T.Cell1 x y}, T.Cell2 f g → T'.Cell2 (map1 f) (map1 g)
  map3 : ∀ {x y} {f g : T.Cell1 x y} {α β : T.Cell2 f g},
    T.Cell3 α β → T'.Cell3 (map2 α) (map2 β)
  map1_id : ∀ x, map1 (T.id1 x) = T'.id1 (obj x)
  map1_comp : ∀ {x y z} (g : T.Cell1 y z) (f : T.Cell1 x y),
    map1 (T.comp1 g f) = T'.comp1 (map1 g) (map1 f)
  map2_id : ∀ {x y} (f : T.Cell1 x y), map2 (T.id2 f) = T'.id2 (map1 f)
  map2_comp : ∀ {x y} {f g h : T.Cell1 x y} (β : T.Cell2 g h) (α : T.Cell2 f g),
    map2 (T.comp2 β α) = T'.comp2 (map2 β) (map2 α)
  map2_whiskerL : ∀ {x y z} (g : T.Cell1 y z) {f₁ f₂ : T.Cell1 x y} (α : T.Cell2 f₁ f₂),
    HEq (map2 (T.whiskerL2 g α)) (T'.whiskerL2 (map1 g) (map2 α))
  map2_whiskerR : ∀ {x y z} {g₁ g₂ : T.Cell1 y z} (α : T.Cell2 g₁ g₂) (f : T.Cell1 x y),
    HEq (map2 (T.whiskerR2 α f)) (T'.whiskerR2 (map2 α) (map1 f))
  map3_id : ∀ {x y} {f g : T.Cell1 x y} (α : T.Cell2 f g),
    map3 (T.id3 α) = T'.id3 (map2 α)
  map3_vcomp : ∀ {x y} {f g : T.Cell1 x y} {α β γ : T.Cell2 f g}
    (θ₂ : T.Cell3 β γ) (θ₁ : T.Cell3 α β),
    map3 (T.vcomp3 θ₂ θ₁) = T'.vcomp3 (map3 θ₂) (map3 θ₁)
  map3_hcomp : ∀ {x y} {f g h : T.Cell1 x y} {α₁ α₂ : T.Cell2 f g} {β₁ β₂ : T.Cell2 g h}
    (η : T.Cell3 β₁ β₂) (θ : T.Cell3 α₁ α₂),
    HEq (map3 (T.hcomp3 η θ)) (T'.hcomp3 (map3 η) (map3 θ))
  map3_whiskerL : ∀ {x y z} (g : T.Cell1 y z) {f₁ f₂ : T.Cell1 x y} {α β : T.Cell2 f₁ f₂}
    (θ : T.Cell3 α β),
    HEq (map3 (T.whiskerL3 g θ)) (T'.whiskerL3 (map1 g) (map3 θ))
  map3_whiskerR : ∀ {x y z} {g₁ g₂ : T.Cell1 y z} {α β : T.Cell2 g₁ g₂}
    (θ : T.Cell3 α β) (f : T.Cell1 x y),
    HEq (map3 (T.whiskerR3 θ f)) (T'.whiskerR3 (map3 θ) (map1 f))
  -- Gurski's strictness condition on a, l, r
  map2_a : ∀ {w x y z} (h : T.Cell1 y z) (g : T.Cell1 x y) (f : T.Cell1 w x),
    HEq (map2 (T.a h g f)) (T'.a (map1 h) (map1 g) (map1 f))
  map2_l : ∀ {x y} (f : T.Cell1 x y),
    HEq (map2 (T.l f)) (T'.l (map1 f))
  map2_r : ∀ {x y} (f : T.Cell1 x y),
    HEq (map2 (T.r f)) (T'.r (map1 f))

/-- A trihomomorphism of tricategories (Gurski Def. 4.10) with constraint 2-cells
    `χ, ι`, constraint 3-cells `ω, γ, δ`, and the two trihomomorphism coherence
    axioms for `π` and `μ`. -/
structure Trihomomorphism (T T' : Tricategory) where
  obj : T.Obj → T'.Obj
  map1 : ∀ {x y}, T.Cell1 x y → T'.Cell1 (obj x) (obj y)
  map2 : ∀ {x y} {f g : T.Cell1 x y}, T.Cell2 f g → T'.Cell2 (map1 f) (map1 g)
  map3 : ∀ {x y} {f g : T.Cell1 x y} {α β : T.Cell2 f g},
    T.Cell3 α β → T'.Cell3 (map2 α) (map2 β)
  map2_id : ∀ {x y} (f : T.Cell1 x y), map2 (T.id2 f) = T'.id2 (map1 f)
  map2_comp : ∀ {x y} {f g h : T.Cell1 x y} (β : T.Cell2 g h) (α : T.Cell2 f g),
    map2 (T.comp2 β α) = T'.comp2 (map2 β) (map2 α)
  map3_id : ∀ {x y} {f g : T.Cell1 x y} (α : T.Cell2 f g),
    map3 (T.id3 α) = T'.id3 (map2 α)
  map3_vcomp : ∀ {x y} {f g : T.Cell1 x y} {α β γ : T.Cell2 f g}
    (θ₂ : T.Cell3 β γ) (θ₁ : T.Cell3 α β),
    map3 (T.vcomp3 θ₂ θ₁) = T'.vcomp3 (map3 θ₂) (map3 θ₁)
  map3_hcomp : ∀ {x y} {f g h : T.Cell1 x y} {α₁ α₂ : T.Cell2 f g} {β₁ β₂ : T.Cell2 g h}
    (η : T.Cell3 β₁ β₂) (θ : T.Cell3 α₁ α₂),
    HEq (map3 (T.hcomp3 η θ)) (T'.hcomp3 (map3 η) (map3 θ))
  -- Constraint 2-cells χ, ι and naturality
  χ : ∀ {x y z} (g : T.Cell1 y z) (f : T.Cell1 x y),
    T'.Cell2 (T'.comp1 (map1 g) (map1 f)) (map1 (T.comp1 g f))
  ι : ∀ x : T.Obj, T'.Cell2 (T'.id1 (obj x)) (map1 (T.id1 x))
  χ_natL : ∀ {x y z} (g : T.Cell1 y z) {f₁ f₂ : T.Cell1 x y} (α : T.Cell2 f₁ f₂),
    T'.comp2 (map2 (T.whiskerL2 g α)) (χ g f₁) =
    T'.comp2 (χ g f₂) (T'.whiskerL2 (map1 g) (map2 α))
  χ_natR : ∀ {x y z} {g₁ g₂ : T.Cell1 y z} (β : T.Cell2 g₁ g₂) (f : T.Cell1 x y),
    T'.comp2 (map2 (T.whiskerR2 β f)) (χ g₁ f) =
    T'.comp2 (χ g₂ f) (T'.whiskerR2 (map2 β) (map1 f))
  χ_natL3 : ∀ {x y z} (g : T.Cell1 y z) {f₁ f₂ : T.Cell1 x y} {α β : T.Cell2 f₁ f₂}
    (θ : T.Cell3 α β),
    HEq (T'.hcomp3 (map3 (T.whiskerL3 g θ)) (T'.id3 (χ g f₁)))
      (T'.hcomp3 (T'.id3 (χ g f₂)) (T'.whiskerL3 (map1 g) (map3 θ)))
  χ_natR3 : ∀ {x y z} {g₁ g₂ : T.Cell1 y z} {α β : T.Cell2 g₁ g₂}
    (θ : T.Cell3 α β) (f : T.Cell1 x y),
    HEq (T'.hcomp3 (map3 (T.whiskerR3 θ f)) (T'.id3 (χ g₁ f)))
      (T'.hcomp3 (T'.id3 (χ g₂ f)) (T'.whiskerR3 (map3 θ) (map1 f)))
  -- Constraint 3-cell modifications ω, γ, δ
  ω : ∀ {w x y z} (h : T.Cell1 y z) (g : T.Cell1 x y) (f : T.Cell1 w x),
    T'.Cell3
      (T'.comp2 (map2 (T.a h g f))
        (T'.comp2 (χ (T.comp1 h g) f) (T'.whiskerR2 (χ h g) (map1 f))))
      (T'.comp2 (χ h (T.comp1 g f))
        (T'.comp2 (T'.whiskerL2 (map1 h) (χ g f)) (T'.a (map1 h) (map1 g) (map1 f))))
  γ : ∀ {x y} (f : T.Cell1 x y),
    T'.Cell3
      (T'.comp2 (map2 (T.l f))
        (T'.comp2 (χ (T.id1 y) f) (T'.whiskerR2 (ι y) (map1 f))))
      (T'.l (map1 f))
  δ : ∀ {x y} (f : T.Cell1 x y),
    T'.Cell3
      (T'.comp2 (map2 (T.r f))
        (T'.comp2 (χ f (T.id1 x)) (T'.whiskerL2 (map1 f) (ι x))))
      (T'.r (map1 f))
  -- Trihomomorphism associativity coherence axiom (relating F(π) and π' via ω)
  pi_coh : ∀ {v w x y z}
    (k : T.Cell1 y z) (h : T.Cell1 x y) (g : T.Cell1 w x) (f : T.Cell1 v w),
    let pχ := T'.comp2 (χ (T.comp1 (T.comp1 k h) g) f)
      (T'.comp2 (T'.whiskerR2 (χ (T.comp1 k h) g) (map1 f))
        (T'.whiskerR2 (T'.whiskerR2 (χ k h) (map1 g)) (map1 f)))
    let qχ := T'.comp2 (χ k (T.comp1 h (T.comp1 g f)))
      (T'.comp2 (T'.whiskerL2 (map1 k) (χ h (T.comp1 g f)))
        (T'.whiskerL2 (map1 k) (T'.whiskerL2 (map1 h) (χ g f))))
    let lhs1 := T'.hcomp3 (map3 (T.π k h g f).hom) (T'.id3 pχ)
    let lhs2 := T'.hcomp3 (T'.id3 (map2 (T.a k h (T.comp1 g f))))
      (T'.hcomp3 (ω (T.comp1 k h) g f)
        (T'.id3 (T'.whiskerR2 (T'.whiskerR2 (χ k h) (map1 g)) (map1 f))))
    let lhs3 := T'.hcomp3 (ω k h (T.comp1 g f))
      (T'.id3 (T'.comp2 (T'.whiskerL2 (T'.comp1 (map1 k) (map1 h)) (χ g f))
        (T'.a (T'.comp1 (map1 k) (map1 h)) (map1 g) (map1 f))))
    let rhs1 := T'.hcomp3 (T'.id3 (T'.comp2 (map2 (T.whiskerL2 k (T.a h g f)))
        (map2 (T.a k (T.comp1 h g) f))))
      (T'.hcomp3 (T'.id3 (χ (T.comp1 k (T.comp1 h g)) f))
        (T'.whiskerR3 (ω k h g) (map1 f)))
    let rhs2 := T'.hcomp3 (T'.id3 (map2 (T.whiskerL2 k (T.a h g f))))
      (T'.hcomp3 (ω k (T.comp1 h g) f)
        (T'.id3 (T'.comp2 (T'.whiskerR2 (T'.whiskerL2 (map1 k) (χ h g)) (map1 f))
          (T'.whiskerR2 (T'.a (map1 k) (map1 h) (map1 g)) (map1 f)))))
    let rhs3 := T'.hcomp3 (T'.id3 (χ k (T.comp1 h (T.comp1 g f))))
      (T'.hcomp3 (T'.whiskerL3 (map1 k) (ω h g f))
        (T'.id3 (T'.comp2 (T'.a (map1 k) (T'.comp1 (map1 h) (map1 g)) (map1 f))
          (T'.whiskerR2 (T'.a (map1 k) (map1 h) (map1 g)) (map1 f)))))
    let rhs4 := T'.hcomp3 (T'.id3 qχ)
      (T'.π (map1 k) (map1 h) (map1 g) (map1 f)).hom
    ∃ (hL12 hL23 hL3e hR1s hR12 hR23 hR34 : _),
      T'.vcomp3 (T'.reidx3 hL23 hL3e lhs3) (T'.vcomp3 (T'.reidx3 hL12 rfl lhs2) lhs1) =
      T'.vcomp3 (T'.reidx3 hR34 rfl rhs4)
        (T'.vcomp3 (T'.reidx3 hR23 rfl rhs3)
          (T'.vcomp3 (T'.reidx3 hR12 rfl rhs2) (T'.reidx3 hR1s rfl rhs1)))
  -- Trihomomorphism unit coherence axiom (relating F(μ) and μ' via ω, γ, δ)
  mu_coh : ∀ {x y z} (g : T.Cell1 y z) (f : T.Cell1 x y),
    let pμ := T'.comp2 (χ (T.comp1 g (T.id1 y)) f)
      (T'.whiskerR2 (T'.comp2 (χ g (T.id1 y)) (T'.whiskerL2 (map1 g) (ι y))) (map1 f))
    let lhs1 := T'.hcomp3 (map3 (T.mu g f).hom) (T'.id3 pμ)
    let lhs2 := T'.hcomp3 (T'.id3 (map2 (T.whiskerL2 g (T.l f))))
      (T'.hcomp3 (ω g (T.id1 y) f)
        (T'.id3 (T'.whiskerR2 (T'.whiskerL2 (map1 g) (ι y)) (map1 f))))
    let lhs3 := T'.hcomp3 (T'.id3 (χ g f))
      (T'.hcomp3 (T'.whiskerL3 (map1 g) (γ f))
        (T'.id3 (T'.a (map1 g) (T'.id1 (obj y)) (map1 f))))
    let rhs1 := T'.hcomp3 (T'.id3 (χ g f)) (T'.whiskerR3 (δ g) (map1 f))
    let rhs2 := T'.hcomp3 (T'.id3 (χ g f)) (T'.mu (map1 g) (map1 f)).hom
    ∃ (hL12 hL23 hR1s : _),
      T'.vcomp3 (T'.reidx3 hL23 rfl lhs3) (T'.vcomp3 (T'.reidx3 hL12 rfl lhs2) lhs1) =
      T'.vcomp3 rhs2 (T'.reidx3 hR1s rfl rhs1)

/-- Gurski's strict trihomomorphism: a `Trihomomorphism` strictly preserving
    1-cell composition, 1-cell identities, and `a, l, r`, with identity
    constraint cells `χ, ι, ω, γ, δ`. -/
structure IsStrictTrihomomorphism {T T' : Tricategory} (F : Trihomomorphism T T') : Prop where
  map1_id : ∀ x, F.map1 (T.id1 x) = T'.id1 (F.obj x)
  map1_comp : ∀ {x y z} (g : T.Cell1 y z) (f : T.Cell1 x y),
    F.map1 (T.comp1 g f) = T'.comp1 (F.map1 g) (F.map1 f)
  χ_id : ∀ {x y z} (g : T.Cell1 y z) (f : T.Cell1 x y),
    HEq (F.χ g f) (T'.id2 (T'.comp1 (F.map1 g) (F.map1 f)))
  ι_id : ∀ x, HEq (F.ι x) (T'.id2 (T'.id1 (F.obj x)))
  map2_a : ∀ {w x y z} (h : T.Cell1 y z) (g : T.Cell1 x y) (f : T.Cell1 w x),
    HEq (F.map2 (T.a h g f)) (T'.a (F.map1 h) (F.map1 g) (F.map1 f))
  map2_l : ∀ {x y} (f : T.Cell1 x y),
    HEq (F.map2 (T.l f)) (T'.l (F.map1 f))
  map2_r : ∀ {x y} (f : T.Cell1 x y),
    HEq (F.map2 (T.r f)) (T'.r (F.map1 f))
  ω_id : ∀ {w x y z} (h : T.Cell1 y z) (g : T.Cell1 x y) (f : T.Cell1 w x),
    HEq (F.ω h g f) (T'.id3 (T'.a (F.map1 h) (F.map1 g) (F.map1 f)))
  γ_id : ∀ {x y} (f : T.Cell1 x y),
    HEq (F.γ f) (T'.id3 (T'.l (F.map1 f)))
  δ_id : ∀ {x y} (f : T.Cell1 x y),
    HEq (F.δ f) (T'.id3 (T'.r (F.map1 f)))

/-- Main theorem answering MathOverflow 298299:
    (1) Bicategory parallel: every strict pseudofunctor automatically preserves `a, l, r`.
    (2) Gurski's strict trihomomorphisms: every strict trihomomorphism automatically
        preserves all four modifications `π, μ, λ, ρ` (without requiring them as
        separate axioms).
    (3) Counterexample for `π`: dropping the trihomomorphism coherence axioms, there
        exist tricategories and a strict underlying map preserving all operations and
        `a, l, r, λ, μ, ρ` that fails to preserve `π`.
    (4) Counterexample for `μ`: dropping the trihomomorphism coherence axioms, there
        exist tricategories and a strict underlying map preserving all operations and
        `a, l, r, π, λ, ρ` that fails to preserve `μ`. -/
theorem main :
    -- (1) Bicategory parallel
    (∀ (B C : Bicategory) (F : Pseudofunctor B C), IsStrictPseudofunctor F →
      (∀ {w x y z} (h : B.Hom y z) (g : B.Hom x y) (f : B.Hom w x),
        HEq (F.map2 (B.a h g f)) (C.a (F.map1 h) (F.map1 g) (F.map1 f))) ∧
      (∀ {x y} (f : B.Hom x y), HEq (F.map2 (B.l f)) (C.l (F.map1 f))) ∧
      (∀ {x y} (f : B.Hom x y), HEq (F.map2 (B.r f)) (C.r (F.map1 f)))) ∧
    -- (2) Gurski strict trihomomorphism automatically preserves π, μ, λ, ρ
    (∀ (T T' : Tricategory) (F : Trihomomorphism T T'), IsStrictTrihomomorphism F →
      (∀ {v w x y z} (k : T.Cell1 y z) (h : T.Cell1 x y) (g : T.Cell1 w x) (f : T.Cell1 v w),
        HEq (F.map3 (T.π k h g f).hom) (T'.π (F.map1 k) (F.map1 h) (F.map1 g) (F.map1 f)).hom) ∧
      (∀ {x y z} (g : T.Cell1 y z) (f : T.Cell1 x y),
        HEq (F.map3 (T.mu g f).hom) (T'.mu (F.map1 g) (F.map1 f)).hom) ∧
      (∀ {x y z} (g : T.Cell1 y z) (f : T.Cell1 x y),
        HEq (F.map3 (T.lam g f).hom) (T'.lam (F.map1 g) (F.map1 f)).hom) ∧
      (∀ {x y z} (h : T.Cell1 y z) (g : T.Cell1 x y),
        HEq (F.map3 (T.rho h g).hom) (T'.rho (F.map1 h) (F.map1 g)).hom)) ∧
    -- (3) Counterexample without trihomomorphism axioms: preserves a,l,r,λ,μ,ρ but not π
    (∃ (T₁ T₂ : Tricategory) (F : StrictUnderlyingMap T₁ T₂),
      (∀ {x y z} (g : T₁.Cell1 y z) (f : T₁.Cell1 x y),
        HEq (F.map3 (T₁.lam g f).hom) (T₂.lam (F.map1 g) (F.map1 f)).hom) ∧
      (∀ {x y z} (g : T₁.Cell1 y z) (f : T₁.Cell1 x y),
        HEq (F.map3 (T₁.mu g f).hom) (T₂.mu (F.map1 g) (F.map1 f)).hom) ∧
      (∀ {x y z} (h : T₁.Cell1 y z) (g : T₁.Cell1 x y),
        HEq (F.map3 (T₁.rho h g).hom) (T₂.rho (F.map1 h) (F.map1 g)).hom) ∧
      (∃ (v w x y z : T₁.Obj) (k : T₁.Cell1 y z) (h : T₁.Cell1 x y)
         (g : T₁.Cell1 w x) (f : T₁.Cell1 v w),
        ¬ HEq (F.map3 (T₁.π k h g f).hom)
              (T₂.π (F.map1 k) (F.map1 h) (F.map1 g) (F.map1 f)).hom)) ∧
    -- (4) Counterexample without trihomomorphism axioms: preserves a,l,r,π,λ,ρ but not μ
    (∃ (T₃ T₄ : Tricategory) (G : StrictUnderlyingMap T₃ T₄),
      (∀ {v w x y z} (k : T₃.Cell1 y z) (h : T₃.Cell1 x y) (g : T₃.Cell1 w x) (f : T₃.Cell1 v w),
        HEq (G.map3 (T₃.π k h g f).hom)
            (T₄.π (G.map1 k) (G.map1 h) (G.map1 g) (G.map1 f)).hom) ∧
      (∀ {x y z} (g : T₃.Cell1 y z) (f : T₃.Cell1 x y),
        HEq (G.map3 (T₃.lam g f).hom) (T₄.lam (G.map1 g) (G.map1 f)).hom) ∧
      (∀ {x y z} (h : T₃.Cell1 y z) (g : T₃.Cell1 x y),
        HEq (G.map3 (T₃.rho h g).hom) (T₄.rho (G.map1 h) (G.map1 g)).hom) ∧
      (∃ (x y z : T₃.Obj) (g : T₃.Cell1 y z) (f : T₃.Cell1 x y),
        ¬ HEq (G.map3 (T₃.mu g f).hom) (T₄.mu (G.map1 g) (G.map1 f)).hom)) := by
  sorry

end OMA.S_mo_298299
