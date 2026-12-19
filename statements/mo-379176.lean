import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_379176

/-!
# Coherence for Monoidal 2-Categories (Gray Monoids) vs Braided Monoidal Categories (MO 379176)

We formalize the relationship between coherence for monoidal 2-categories (via Gordon–Power–Street
Gray monoids and their interchanger 2-isomorphisms) and Joyal–Street coherence for braided
monoidal categories:

1. **Periodic-table delooping**: Every braided strict monoidal category `C` canonically deloops
   to a one-object Gray monoid `G` whose 1-morphisms are `C.base.Obj` (with 1-composition equal
   to tensor product), whose 2-morphisms are `C.base.Hom`, and whose interchanger 2-isomorphism
   agrees with `C.braiding.braid`.
2. **Gray-monoid 3-sheet / 3-morphism Yang–Baxter coherence**: In any Gray monoid `G`, for any
   three 1-morphisms `f : A₁ → A₂`, `g : B₁ → B₂`, `h : C₁ → C₂`, the two parallel 3-step
   composites of interchangers sliding `f, g, h` past each other across `A ⊗ (B ⊗ C)`
   (Path 1: swap `f,g`, then `f,h`, then `g,h`; Path 2: swap `g,h`, then `f,h`, then `f,g`)
   are strictly equal 2-morphisms.
3. **Heterogeneous braided Yang–Baxter (Reidemeister III)**: In any braided strict monoidal
   category `C`, for any three objects `X, Y, Z`, the two parallel 3-braiding composites
   `X ⊗ (Y ⊗ Z) → Z ⊗ (Y ⊗ X)` are equal.
4. **Joyal–Street Artin braid coherence**: For any braided strict monoidal category `C`,
   object `X`, and strand count `n`, equivalent words in the Artin braid group `B_n` evaluate
   to identical automorphisms of `X^{⊗ n}`.
5. **Non-degenerate positive witness**: An explicit non-symmetric braided strict monoidal
   category on `intPhaseBase` (and its one-object Gray monoid delooping) where the double
   braiding / double interchanger is strictly non-identity (`c_{1,1} ∘ c_{1,1} ≠ id`), proving
   that parallel interchanger composites with the same underlying permutation need not be equal.
6. **Non-degenerate negative witness**: An explicit natural family of isomorphisms on
   `intPhaseBase` (`c_{m,n} = 1`) that violates the hexagon axiom at `(1, 1, 1)`, proving that
   the coherence laws are non-vacuous.
-/

/-- A strict monoidal category (the base for Joyal–Street braided monoidal categories
and for one-object Gray monoids). -/
structure StrictMonoidalCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  comp_id_left : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id_right : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  tensorObj : Obj → Obj → Obj
  unitObj : Obj
  tensorObj_assoc : ∀ X Y Z : Obj, tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z)
  tensorObj_unit_left : ∀ X : Obj, tensorObj unitObj X = X
  tensorObj_unit_right : ∀ X : Obj, tensorObj X unitObj = X
  tensorHom : {X₁ Y₁ X₂ Y₂ : Obj} → Hom X₁ Y₁ → Hom X₂ Y₂ →
    Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensorHom_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensorHom_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (g₁ : Hom Y₁ Z₁) (f₁ : Hom X₁ Y₁) (g₂ : Hom Y₂ Z₂) (f₂ : Hom X₂ Y₂),
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  tensorHom_assoc : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj}
    (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) (h : Hom X₃ Y₃),
    (tensorObj_assoc X₁ X₂ X₃) ▸ (tensorObj_assoc Y₁ Y₂ Y₃) ▸
      tensorHom (tensorHom f g) h = tensorHom f (tensorHom g h)

/-- Transport a morphism along equalities of its domain and codomain objects. -/
def castHom (C : StrictMonoidalCat) {A₁ A₂ B₁ B₂ : C.Obj}
    (h₁ : A₁ = A₂) (h₂ : B₁ = B₂) (f : C.Hom A₁ B₁) : C.Hom A₂ B₂ :=
  h₁ ▸ h₂ ▸ f

/-- A braiding on a strict monoidal category (Joyal–Street): a natural family of isomorphisms
`braid X Y : X ⊗ Y → Y ⊗ X` satisfying both hexagon axioms. -/
structure Braiding (C : StrictMonoidalCat) where
  braid : (X Y : C.Obj) → C.Hom (C.tensorObj X Y) (C.tensorObj Y X)
  braidInv : (X Y : C.Obj) → C.Hom (C.tensorObj Y X) (C.tensorObj X Y)
  braid_inv_left : ∀ X Y : C.Obj, C.comp (braidInv X Y) (braid X Y) = C.id (C.tensorObj X Y)
  braid_inv_right : ∀ X Y : C.Obj, C.comp (braid X Y) (braidInv X Y) = C.id (C.tensorObj Y X)
  naturality : ∀ {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂),
    C.comp (braid Y₁ Y₂) (C.tensorHom f g) = C.comp (C.tensorHom g f) (braid X₁ X₂)
  /-- Left hexagon: `c_{X, Y ⊗ Z} = (id_Y ⊗ c_{X, Z}) ∘ (c_{X, Y} ⊗ id_Z)` on `X ⊗ (Y ⊗ Z)`. -/
  hexagon_left : ∀ X Y Z : C.Obj,
    C.comp
      (C.tensorHom (C.id Y) (braid X Z))
      (castHom C (C.tensorObj_assoc X Y Z) (C.tensorObj_assoc Y X Z)
        (C.tensorHom (braid X Y) (C.id Z))) =
      castHom C rfl (C.tensorObj_assoc Y Z X) (braid X (C.tensorObj Y Z))
  /-- Right hexagon: `c_{X ⊗ Y, Z} = (c_{X, Z} ⊗ id_Y) ∘ (id_X ⊗ c_{Y, Z})` on `(X ⊗ Y) ⊗ Z`. -/
  hexagon_right : ∀ X Y Z : C.Obj,
    C.comp
      (C.tensorHom (braid X Z) (C.id Y))
      (castHom C (C.tensorObj_assoc X Y Z).symm (C.tensorObj_assoc X Z Y).symm
        (C.tensorHom (C.id X) (braid Y Z))) =
      castHom C rfl (C.tensorObj_assoc Z X Y).symm (braid (C.tensorObj X Y) Z)

/-- A braided strict monoidal category. -/
structure BraidedStrictMonoidalCat where
  base : StrictMonoidalCat
  braiding : Braiding base

/-- A Gray monoid (semistrict monoidal 2-category in the sense of Gordon–Power–Street and
Day–Street): a strict 2-category equipped with a tensor product on objects, strict left/right
object-whiskering of 1- and 2-morphisms, and a coherent natural interchanger 2-isomorphism. -/
structure GrayMonoid where
  Obj : Type
  Hom : Obj → Obj → Type
  Hom2 : {A B : Obj} → Hom A B → Hom A B → Type
  id1 : (A : Obj) → Hom A A
  comp1 : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  comp1_id_left : ∀ {A B : Obj} (f : Hom A B), comp1 (id1 B) f = f
  comp1_id_right : ∀ {A B : Obj} (f : Hom A B), comp1 f (id1 A) = f
  comp1_assoc : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  id2 : {A B : Obj} → (f : Hom A B) → Hom2 f f
  vcomp : {A B : Obj} → {f g h : Hom A B} → Hom2 g h → Hom2 f g → Hom2 f h
  vcomp_id_left : ∀ {A B : Obj} {f g : Hom A B} (α : Hom2 f g), vcomp (id2 g) α = α
  vcomp_id_right : ∀ {A B : Obj} {f g : Hom A B} (α : Hom2 f g), vcomp α (id2 f) = α
  vcomp_assoc : ∀ {A B : Obj} {f g h k : Hom A B}
    (γ : Hom2 h k) (β : Hom2 g h) (α : Hom2 f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  whiskerL1 : {A B C : Obj} → (g : Hom B C) → {f₁ f₂ : Hom A B} →
    Hom2 f₁ f₂ → Hom2 (comp1 g f₁) (comp1 g f₂)
  whiskerR1 : {A B C : Obj} → {g₁ g₂ : Hom B C} → Hom2 g₁ g₂ → (f : Hom A B) →
    Hom2 (comp1 g₁ f) (comp1 g₂ f)
  whiskerL1_id2 : ∀ {A B C : Obj} (g : Hom B C) (f : Hom A B),
    whiskerL1 g (id2 f) = id2 (comp1 g f)
  whiskerR1_id2 : ∀ {A B C : Obj} (g : Hom B C) (f : Hom A B),
    whiskerR1 (id2 g) f = id2 (comp1 g f)
  whiskerL1_vcomp : ∀ {A B C : Obj} (g : Hom B C) {f₁ f₂ f₃ : Hom A B}
    (β : Hom2 f₂ f₃) (α : Hom2 f₁ f₂),
    whiskerL1 g (vcomp β α) = vcomp (whiskerL1 g β) (whiskerL1 g α)
  whiskerR1_vcomp : ∀ {A B C : Obj} {g₁ g₂ g₃ : Hom B C}
    (β : Hom2 g₂ g₃) (α : Hom2 g₁ g₂) (f : Hom A B),
    whiskerR1 (vcomp β α) f = vcomp (whiskerR1 β f) (whiskerR1 α f)
  interchange2 : ∀ {A B C : Obj} {g₁ g₂ : Hom B C} {f₁ f₂ : Hom A B}
    (β : Hom2 g₁ g₂) (α : Hom2 f₁ f₂),
    vcomp (whiskerR1 β f₂) (whiskerL1 g₁ α) = vcomp (whiskerL1 g₂ α) (whiskerR1 β f₁)
  tensorObj : Obj → Obj → Obj
  unitObj : Obj
  tensorL1 : (X : Obj) → {A B : Obj} → Hom A B → Hom (tensorObj X A) (tensorObj X B)
  tensorR1 : {A B : Obj} → Hom A B → (Y : Obj) → Hom (tensorObj A Y) (tensorObj B Y)
  tensorL1_id : ∀ X A : Obj, tensorL1 X (id1 A) = id1 (tensorObj X A)
  tensorR1_id : ∀ A Y : Obj, tensorR1 (id1 A) Y = id1 (tensorObj A Y)
  tensorL1_comp : ∀ (X : Obj) {A B C : Obj} (g : Hom B C) (f : Hom A B),
    tensorL1 X (comp1 g f) = comp1 (tensorL1 X g) (tensorL1 X f)
  tensorR1_comp : ∀ {A B C : Obj} (g : Hom B C) (f : Hom A B) (Y : Obj),
    tensorR1 (comp1 g f) Y = comp1 (tensorR1 g Y) (tensorR1 f Y)
  tensorL2 : (X : Obj) → {A B : Obj} → {f g : Hom A B} →
    Hom2 f g → Hom2 (tensorL1 X f) (tensorL1 X g)
  tensorR2 : {A B : Obj} → {f g : Hom A B} →
    Hom2 f g → (Y : Obj) → Hom2 (tensorR1 f Y) (tensorR1 g Y)
  tensorL2_id2 : ∀ (X : Obj) {A B : Obj} (f : Hom A B),
    tensorL2 X (id2 f) = id2 (tensorL1 X f)
  tensorR2_id2 : ∀ {A B : Obj} (f : Hom A B) (Y : Obj),
    tensorR2 (id2 f) Y = id2 (tensorR1 f Y)
  tensorL2_vcomp : ∀ (X : Obj) {A B : Obj} {f g h : Hom A B}
    (β : Hom2 g h) (α : Hom2 f g),
    tensorL2 X (vcomp β α) = vcomp (tensorL2 X β) (tensorL2 X α)
  tensorR2_vcomp : ∀ {A B : Obj} {f g h : Hom A B}
    (β : Hom2 g h) (α : Hom2 f g) (Y : Obj),
    tensorR2 (vcomp β α) Y = vcomp (tensorR2 β Y) (tensorR2 α Y)
  /-- The Gray-monoid interchanger 2-isomorphism `Σ(f, g) : (f ⊗ D) ∘ (A ⊗ g) ⇒ (B ⊗ g) ∘ (f ⊗ C)`. -/
  interchanger : {A B C D : Obj} → (f : Hom A B) → (g : Hom C D) →
    Hom2 (comp1 (tensorR1 f D) (tensorL1 A g)) (comp1 (tensorL1 B g) (tensorR1 f C))
  interchangerInv : {A B C D : Obj} → (f : Hom A B) → (g : Hom C D) →
    Hom2 (comp1 (tensorL1 B g) (tensorR1 f C)) (comp1 (tensorR1 f D) (tensorL1 A g))
  interchanger_inv_left : ∀ {A B C D : Obj} (f : Hom A B) (g : Hom C D),
    vcomp (interchangerInv f g) (interchanger f g) =
      id2 (comp1 (tensorR1 f D) (tensorL1 A g))
  interchanger_inv_right : ∀ {A B C D : Obj} (f : Hom A B) (g : Hom C D),
    vcomp (interchanger f g) (interchangerInv f g) =
      id2 (comp1 (tensorL1 B g) (tensorR1 f C))
  /-- Naturality of the interchanger in the left 2-morphism argument. -/
  interchanger_nat_left : ∀ {A B C D : Obj} {f₁ f₂ : Hom A B} (α : Hom2 f₁ f₂) (g : Hom C D),
    vcomp (whiskerL1 (tensorL1 B g) (tensorR2 α C)) (interchanger f₁ g) =
      vcomp (interchanger f₂ g) (whiskerR1 (tensorR2 α D) (tensorL1 A g))
  /-- Naturality of the interchanger in the right 2-morphism argument. -/
  interchanger_nat_right : ∀ {A B C D : Obj} (f : Hom A B) {g₁ g₂ : Hom C D} (β : Hom2 g₁ g₂),
    vcomp (whiskerR1 (tensorL2 B β) (tensorR1 f C)) (interchanger f g₁) =
      vcomp (interchanger f g₂) (whiskerL1 (tensorR1 f D) (tensorL2 A β))
  /-- Composition coherence in the right variable (Gray-monoid hexagon). -/
  interchanger_comp_right : ∀ {A B C D E : Obj} (f : Hom A B) (g₂ : Hom D E) (g₁ : Hom C D),
    interchanger f (comp1 g₂ g₁) =
      (by rw [tensorL1_comp, comp1_assoc] :
          comp1 (comp1 (tensorR1 f E) (tensorL1 A g₂)) (tensorL1 A g₁) =
          comp1 (tensorR1 f E) (tensorL1 A (comp1 g₂ g₁))) ▸
      (by rw [tensorL1_comp, ← comp1_assoc] :
          comp1 (tensorL1 B g₂) (comp1 (tensorL1 B g₁) (tensorR1 f C)) =
          comp1 (tensorL1 B (comp1 g₂ g₁)) (tensorR1 f C)) ▸
      vcomp
        ((comp1_assoc (tensorL1 B g₂) (tensorR1 f D) (tensorL1 A g₁)).symm ▸
          whiskerL1 (tensorL1 B g₂) (interchanger f g₁))
        (whiskerR1 (interchanger f g₂) (tensorL1 A g₁))
  /-- Composition coherence in the left variable (Gray-monoid hexagon). -/
  interchanger_comp_left : ∀ {A B C D E : Obj} (f₂ : Hom B C) (f₁ : Hom A B) (g : Hom D E),
    interchanger (comp1 f₂ f₁) g =
      (by rw [tensorR1_comp, comp1_assoc] :
          comp1 (tensorR1 f₂ E) (comp1 (tensorR1 f₁ E) (tensorL1 A g)) =
          comp1 (tensorR1 (comp1 f₂ f₁) E) (tensorL1 A g)) ▸
      (by rw [tensorR1_comp, ← comp1_assoc] :
          comp1 (comp1 (tensorL1 C g) (tensorR1 f₂ D)) (tensorR1 f₁ D) =
          comp1 (tensorL1 C g) (tensorR1 (comp1 f₂ f₁) D)) ▸
      vcomp
        (whiskerR1 (interchanger f₂ g) (tensorR1 f₁ D))
        ((comp1_assoc (tensorR1 f₂ E) (tensorL1 B g) (tensorR1 f₁ D)) ▸
          whiskerL1 (tensorR1 f₂ E) (interchanger f₁ g))

/-- Transport a 2-morphism in a Gray monoid along equalities of its source and target 1-morphisms. -/
def castHom2 (G : GrayMonoid) {A B : G.Obj} {f₁ f₂ g₁ g₂ : G.Hom A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : G.Hom2 f₁ g₁) : G.Hom2 f₂ g₂ :=
  hf ▸ hg ▸ α

/-- A one-object Gray monoid whose object-whiskerings `tensorL1 ()` and `tensorR1 - ()` are
strictly the identity on 1-morphisms (periodic-table delooping condition). -/
structure OneObjectGrayMonoid extends GrayMonoid where
  obj_eq_unit : Obj = PUnit
  tensorL1_eq : ∀ (X : Obj) {A B : Obj} (f : Hom A B), HEq (tensorL1 X f) f
  tensorR1_eq : ∀ {A B : Obj} (f : Hom A B) (Y : Obj), HEq (tensorR1 f Y) f

/-- Elementary Artin braid generators `σ_i` (`pos i`) and `σ_i⁻¹` (`neg i`) on `n` strands,
where `i + 1 < n`. -/
inductive BraidGen (n : Nat) where
  | pos (i : Nat) (hi : i + 1 < n) : BraidGen n
  | neg (i : Nat) (hi : i + 1 < n) : BraidGen n

/-- A braid word on `n` strands. -/
abbrev BraidWord (n : Nat) := List (BraidGen n)

/-- The Artin braid group equivalence relation on `BraidWord n` generated by inverse
cancellation, far commutativity (`|i - j| ≥ 2`), and the Yang–Baxter / Reidemeister III
braid relation (`σ_i σ_{i+1} σ_i = σ_{i+1} σ_i σ_{i+1}`). -/
inductive BraidEquiv (n : Nat) : BraidWord n → BraidWord n → Prop where
  | refl (w : BraidWord n) : BraidEquiv n w w
  | symm {w₁ w₂ : BraidWord n} : BraidEquiv n w₁ w₂ → BraidEquiv n w₂ w₁
  | trans {w₁ w₂ w₃ : BraidWord n} :
      BraidEquiv n w₁ w₂ → BraidEquiv n w₂ w₃ → BraidEquiv n w₁ w₃
  | append {u₁ u₂ v₁ v₂ : BraidWord n} :
      BraidEquiv n u₁ u₂ → BraidEquiv n v₁ v₂ → BraidEquiv n (u₁ ++ v₁) (u₂ ++ v₂)
  | inv_right (i : Nat) (hi : i + 1 < n) :
      BraidEquiv n [BraidGen.pos i hi, BraidGen.neg i hi] []
  | inv_left (i : Nat) (hi : i + 1 < n) :
      BraidEquiv n [BraidGen.neg i hi, BraidGen.pos i hi] []
  | far_comm (i j : Nat) (hi : i + 1 < n) (hj : j + 1 < n) (hfar : i + 2 ≤ j) :
      BraidEquiv n [BraidGen.pos i hi, BraidGen.pos j hj]
        [BraidGen.pos j hj, BraidGen.pos i hi]
  | yang_baxter (i : Nat) (h1 : i + 1 < n) (h2 : i + 2 < n) :
      BraidEquiv n
        [BraidGen.pos i h1, BraidGen.pos (i + 1) h2, BraidGen.pos i h1]
        [BraidGen.pos (i + 1) h2, BraidGen.pos i h1, BraidGen.pos (i + 1) h2]

/-- The `n`-fold right-associated tensor power `X^{⊗ n}` in a strict monoidal category `C`. -/
def tensorPow (C : StrictMonoidalCat) (X : C.Obj) : Nat → C.Obj
  | 0 => C.unitObj
  | n + 1 => C.tensorObj X (tensorPow C X n)

/-- Evaluate an elementary Artin braid generator on `X^{⊗ n}` inside any braided strict
monoidal category `C`. -/
def evalBraidGen (C : BraidedStrictMonoidalCat) (X : C.base.Obj) :
    (n : Nat) → BraidGen n → C.base.Hom (tensorPow C.base X n) (tensorPow C.base X n)
  | 0, g => match g with
      | .pos _ hi => absurd hi (Nat.not_lt_zero _)
      | .neg _ hi => absurd hi (Nat.not_lt_zero _)
  | 1, g => match g with
      | .pos _ hi => absurd hi (by omega)
      | .neg _ hi => absurd hi (by omega)
  | k + 2, BraidGen.pos 0 _ =>
      castHom C.base
        (C.base.tensorObj_assoc X X (tensorPow C.base X k))
        (C.base.tensorObj_assoc X X (tensorPow C.base X k))
        (C.base.tensorHom (C.braiding.braid X X) (C.base.id (tensorPow C.base X k)))
  | k + 2, BraidGen.neg 0 _ =>
      castHom C.base
        (C.base.tensorObj_assoc X X (tensorPow C.base X k))
        (C.base.tensorObj_assoc X X (tensorPow C.base X k))
        (C.base.tensorHom (C.braiding.braidInv X X) (C.base.id (tensorPow C.base X k)))
  | k + 2, BraidGen.pos (i + 1) hi =>
      C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 1) (BraidGen.pos i (by omega)))
  | k + 2, BraidGen.neg (i + 1) hi =>
      C.base.tensorHom (C.base.id X) (evalBraidGen C X (k + 1) (BraidGen.neg i (by omega)))

/-- Evaluate a braid word `w : BraidWord n` on `X^{⊗ n}` (left-to-right composition). -/
def evalBraidWord (C : BraidedStrictMonoidalCat) (X : C.base.Obj) (n : Nat) :
    BraidWord n → C.base.Hom (tensorPow C.base X n) (tensorPow C.base X n)
  | [] => C.base.id (tensorPow C.base X n)
  | g :: gs => C.base.comp (evalBraidWord C X n gs) (evalBraidGen C X n g)

/-- Positive witness base: strict monoidal category with objects `Nat`, tensor `+`,
and endomorphisms `Int` (additive composition). -/
def intPhaseBase : StrictMonoidalCat where
  Obj := Nat
  Hom m n := { v : Int // m = n }
  id m := ⟨0, rfl⟩
  comp g f := ⟨g.1 + f.1, f.2.trans g.2⟩
  comp_id_left f := by cases f; simp
  comp_id_right f := by cases f; simp
  comp_assoc h g f := by cases h; cases g; cases f; simp [Int.add_assoc]
  tensorObj m n := m + n
  unitObj := 0
  tensorObj_assoc := Nat.add_assoc
  tensorObj_unit_left := Nat.zero_add
  tensorObj_unit_right := Nat.add_zero
  tensorHom f g := ⟨f.1 + g.1, congrArg₂ Nat.add f.2 g.2⟩
  tensorHom_id _ _ := by simp
  tensorHom_comp g₁ f₁ g₂ f₂ := by
    cases g₁; cases f₁; cases g₂; cases f₂
    apply Subtype.ext; dsimp; omega
  tensorHom_assoc f g h := by
    cases f with | mk vf hf =>
    cases g with | mk vg hg =>
    cases h with | mk vh hh =>
    subst hf; subst hg; subst hh
    apply Subtype.ext
    have hval : ∀ {a₁ a₂ b₁ b₂ : Nat} (e₁ : a₁ = a₂) (e₂ : b₁ = b₂) (x : { v : Int // a₁ = b₁ }),
        (e₁ ▸ e₂ ▸ x : { v : Int // a₂ = b₂ }).1 = x.1 := by
      intro _ _ _ _ e₁ e₂ x; cases e₁; cases e₂; rfl
    rw [hval]
    dsimp; omega

/-- Main theorem for MO 379176:
1. **Periodic-table delooping**: Every braided strict monoidal category `C` deloops to a
   one-object Gray monoid `G` whose 1-morphisms are `C.base.Obj` (with composition = tensor)
   and whose 2-morphisms are `C.base.Hom` (with interchanger = braiding).
2. **Gray-monoid 3-sheet / 3-morphism Yang–Baxter coherence**: In every Gray monoid `G`,
   for any three 1-morphisms `f : A₁ → A₂`, `g : B₁ → B₂`, `h : C₁ → C₂`, the two parallel
   3-interchanger composites across `A ⊗ (B ⊗ C)` (Path 1: swap `f,g`, then `f,h`, then `g,h`;
   Path 2: swap `g,h`, then `f,h`, then `f,g`) are strictly equal 2-morphisms.
3. **Heterogeneous braided Yang–Baxter (Reidemeister III)**: In every braided strict monoidal
   category `C`, for any three objects `X, Y, Z`, the two parallel 3-braiding composites
   on `X ⊗ (Y ⊗ Z) → Z ⊗ (Y ⊗ X)` are strictly equal.
4. **Joyal–Street Artin braid coherence**: For any braided strict monoidal category `C`,
   object `X`, and `n : Nat`, equivalent Artin braid words `w₁ ~ w₂` evaluate to strictly
   equal automorphisms of `X^{⊗ n}`.
5. **Non-degenerate positive witness**: `intPhaseBase` admits a genuine non-symmetric braiding
   `b` where `b.braid 1 1 ∘ b.braid 1 1 ≠ id 2` and
   `evalBraidWord ⟨intPhaseBase, b⟩ 1 2 [σ₀, σ₀] ≠ evalBraidWord ⟨intPhaseBase, b⟩ 1 2 []`.
6. **Non-degenerate negative witness**: There exists a natural family of isomorphisms on
   `intPhaseBase` that fails the left hexagon axiom at `(1, 1, 1)`. -/
theorem main :
    -- (1) Periodic-table delooping of braided strict monoidal categories to one-object Gray monoids
    (∀ C : BraidedStrictMonoidalCat,
      ∃ G : OneObjectGrayMonoid,
        ∃ eObj : G.Obj ≃ PUnit,
        ∃ eHom : G.Hom (eObj.symm ()) (eObj.symm ()) ≃ C.base.Obj,
        (∀ X Y : C.base.Obj,
          eHom (G.comp1 (eHom.symm X) (eHom.symm Y)) = C.base.tensorObj X Y) ∧
        (eHom (G.id1 (eObj.symm ())) = C.base.unitObj) ∧
        (∀ X Y : C.base.Obj,
          Nonempty (G.Hom2 (eHom.symm (C.base.tensorObj X Y)) (eHom.symm (C.base.tensorObj Y X)) ≃
            C.base.Hom (C.base.tensorObj X Y) (C.base.tensorObj Y X)))) ∧
    -- (2) Gray-monoid 3-sheet / 3-morphism Yang–Baxter coherence (3 interchangers vs 3 interchangers)
    (∀ (G : GrayMonoid) {A₁ A₂ B₁ B₂ C₁ C₂ : G.Obj}
      (f : G.Hom A₁ A₂) (g : G.Hom B₁ B₂) (h : G.Hom C₁ C₂),
      let p1_step1 :=
        G.whiskerR1 (G.interchanger f (G.tensorR1 g C₂)) (G.tensorL1 A₁ (G.tensorL1 B₁ h))
      let p1_step2 :=
        castHom2 G (G.comp1_assoc _ _ _).symm rfl
          (G.whiskerL1 (G.tensorL1 A₂ (G.tensorR1 g C₂)) (G.interchanger f (G.tensorL1 B₁ h)))
      let p1_step3 :=
        castHom2 G (by rw [G.tensorL1_comp, ← G.comp1_assoc]) (by rw [G.tensorL1_comp, ← G.comp1_assoc])
          (G.whiskerR1 (G.tensorL2 A₂ (G.interchanger g h)) (G.tensorR1 f (G.tensorObj B₁ C₁)))
      let p2_step1 :=
        castHom2 G (by rw [G.tensorL1_comp, G.comp1_assoc]) (by rw [G.tensorL1_comp, G.comp1_assoc])
          (G.whiskerL1 (G.tensorR1 f (G.tensorObj B₂ C₂)) (G.tensorL2 A₁ (G.interchanger g h)))
      let p2_step2 :=
        G.whiskerR1 (G.interchanger f (G.tensorL1 B₂ h)) (G.tensorL1 A₁ (G.tensorR1 g C₁))
      let p2_step3 :=
        castHom2 G (G.comp1_assoc _ _ _).symm rfl
          (G.whiskerL1 (G.tensorL1 A₂ (G.tensorL1 B₂ h)) (G.interchanger f (G.tensorR1 g C₁)))
      G.vcomp p1_step3 (G.vcomp p1_step2 p1_step1) =
        G.vcomp p2_step3 (G.vcomp p2_step2 p2_step1)) ∧
    -- (3) Heterogeneous braided Yang–Baxter (Reidemeister III)
    (∀ (C : BraidedStrictMonoidalCat) (X Y Z : C.base.Obj),
      let step1 := C.base.tensorHom (C.base.id X) (C.braiding.braid Y Z)
      let step2 :=
        castHom C.base (C.base.tensorObj_assoc X Z Y) (C.base.tensorObj_assoc Z X Y)
          (C.base.tensorHom (C.braiding.braid X Z) (C.base.id Y))
      let step3 := C.base.tensorHom (C.base.id Z) (C.braiding.braid X Y)
      let alt1 :=
        castHom C.base (C.base.tensorObj_assoc X Y Z) (C.base.tensorObj_assoc Y X Z)
          (C.base.tensorHom (C.braiding.braid X Y) (C.base.id Z))
      let alt2 := C.base.tensorHom (C.base.id Y) (C.braiding.braid X Z)
      let alt3 :=
        castHom C.base (C.base.tensorObj_assoc Y Z X) (C.base.tensorObj_assoc Z Y X)
          (C.base.tensorHom (C.braiding.braid Y Z) (C.base.id X))
      C.base.comp step3 (C.base.comp step2 step1) =
        C.base.comp alt3 (C.base.comp alt2 alt1)) ∧
    -- (4) Joyal–Street Artin braid coherence
    (∀ (C : BraidedStrictMonoidalCat) (X : C.base.Obj) (n : Nat)
      (w₁ w₂ : BraidWord n),
      BraidEquiv n w₁ w₂ → evalBraidWord C X n w₁ = evalBraidWord C X n w₂) ∧
    -- (5) Non-degenerate positive witness: non-symmetric braiding on `intPhaseBase`
    (∃ b : Braiding intPhaseBase,
      let u : intPhaseBase.Obj := (1 : Nat)
      intPhaseBase.comp (b.braid u u) (b.braid u u) ≠ intPhaseBase.id (intPhaseBase.tensorObj u u) ∧
      evalBraidWord ⟨intPhaseBase, b⟩ u 2 [BraidGen.pos 0 (by decide), BraidGen.pos 0 (by decide)] ≠
        evalBraidWord ⟨intPhaseBase, b⟩ u 2 []) ∧
    -- (6) Non-degenerate negative witness: natural isomorphism family violating the hexagon axiom
    (∃ (c : (m n : intPhaseBase.Obj) →
          intPhaseBase.Hom (intPhaseBase.tensorObj m n) (intPhaseBase.tensorObj n m))
       (cInv : (m n : intPhaseBase.Obj) →
          intPhaseBase.Hom (intPhaseBase.tensorObj n m) (intPhaseBase.tensorObj m n)),
      let u : intPhaseBase.Obj := (1 : Nat)
      (∀ m n, intPhaseBase.comp (cInv m n) (c m n) = intPhaseBase.id (intPhaseBase.tensorObj m n)) ∧
      (∀ m n, intPhaseBase.comp (c m n) (cInv m n) = intPhaseBase.id (intPhaseBase.tensorObj n m)) ∧
      (∀ {m₁ n₁ m₂ n₂} (f : intPhaseBase.Hom m₁ n₁) (g : intPhaseBase.Hom m₂ n₂),
        intPhaseBase.comp (c n₁ n₂) (intPhaseBase.tensorHom f g) =
          intPhaseBase.comp (intPhaseBase.tensorHom g f) (c m₁ m₂)) ∧
      intPhaseBase.comp (intPhaseBase.tensorHom (intPhaseBase.id u) (c u u))
        (castHom intPhaseBase (intPhaseBase.tensorObj_assoc u u u)
          (intPhaseBase.tensorObj_assoc u u u)
          (intPhaseBase.tensorHom (c u u) (intPhaseBase.id u))) ≠
        castHom intPhaseBase rfl (intPhaseBase.tensorObj_assoc u u u)
          (c u (intPhaseBase.tensorObj u u))) := by
  sorry

end OMA.S_mo_379176
