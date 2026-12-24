import Mathlib

/-!
# Colimit shapes preserved by Sets -> Spaces and Sets -> 1-Groupoids

Source: https://mathoverflow.net/questions/510578

MathOverflow 510578 asks for which small categories `I` the discrete inclusion of sets into the
infinity-category of spaces (respectively, into 1-groupoids, i.e., every `I`-shaped colimit of
sets is a van Kampen colimit) preserves all `I`-shaped colimits, and specifically whether there
exist examples other than disjoint unions of filtered categories.

As confirmed in the question comments, for a small category `I`:
* `Set -> 1-Groupoids` preserves all `I`-shaped colimits iff for every functor `F : I ⥤ Type`,
  every connected component of the category of elements `F.Elements` is simply connected
  (trivial fundamental groupoid `Π₁(F.Elements)` on each connected component).
* `Set -> Spaces` preserves all `I`-shaped colimits iff for every functor `F : I ⥤ Type`, every
  connected component of the nerve `N(F.Elements)` is weakly contractible; by the Hurewicz and
  Whitehead theorems for CW complexes, a connected simplicial set is weakly contractible iff it
  is simply connected and has vanishing integral homology `H_m(-; ℤ) = 0` for all `m ≥ 1`
  (equivalently, exactness of the unnormalized simplicial nerve chain complex in all degrees
  `m ≥ 1`, by the Eilenberg-MacLane normalization theorem).

`main` states the affirmative answer: there exists a small category `I` that is not a disjoint
union of filtered categories, yet satisfies both properties.
-/

namespace OMA.S_mo_510578

open CategoryTheory

universe u v

/-- An unreduced zigzag path of forward and backward morphisms in a category `C`. -/
inductive Zigzag (C : Type u) [Category.{v} C] : C → C → Type (max u v) where
  | nil (x : C) : Zigzag C x x
  | fwd {x y z : C} (f : x ⟶ y) (p : Zigzag C y z) : Zigzag C x z
  | bwd {x y z : C} (f : y ⟶ x) (p : Zigzag C y z) : Zigzag C x z

/-- Two objects lie in the same connected component of `C` iff connected by a zigzag. -/
def ConnectedIn (C : Type u) [Category.{v} C] (x y : C) : Prop :=
  Nonempty (Zigzag C x y)

/-- A small category is a disjoint union of filtered categories iff every connected component is
filtered: any two objects in the same connected component admit a common upper bound, and any
two parallel morphisms are coequalized by some morphism. -/
def IsCoproductOfFiltered (I : Type) [SmallCategory I] : Prop :=
  (∀ a b : I, ConnectedIn I a b → ∃ c : I, Nonempty (a ⟶ c) ∧ Nonempty (b ⟶ c)) ∧
  (∀ {a b : I} (f g : a ⟶ b), ∃ (c : I) (h : b ⟶ c), f ≫ h = g ≫ h)

/-- The fundamental-groupoid congruence on zigzags in `C` (free localization inverting all
morphisms of `C`, whose automorphism group at `x` is `π₁(|N(C)|, x)`). -/
inductive PathRel (C : Type u) [Category.{v} C] :
    ∀ {x y : C}, Zigzag C x y → Zigzag C x y → Prop where
  | refl {x y : C} (p : Zigzag C x y) : PathRel C p p
  | symm {x y : C} {p q : Zigzag C x y} : PathRel C p q → PathRel C q p
  | trans {x y : C} {p q r : Zigzag C x y} :
      PathRel C p q → PathRel C q r → PathRel C p r
  | fwd_cong {x y z : C} (f : x ⟶ y) {p q : Zigzag C y z} :
      PathRel C p q → PathRel C (Zigzag.fwd f p) (Zigzag.fwd f q)
  | bwd_cong {x y z : C} (f : y ⟶ x) {p q : Zigzag C y z} :
      PathRel C p q → PathRel C (Zigzag.bwd f p) (Zigzag.bwd f q)
  | id_fwd {x y : C} (p : Zigzag C x y) :
      PathRel C (Zigzag.fwd (𝟙 x) p) p
  | comp_fwd {x y z w : C} (f : x ⟶ y) (g : y ⟶ z) (p : Zigzag C z w) :
      PathRel C (Zigzag.fwd f (Zigzag.fwd g p)) (Zigzag.fwd (f ≫ g) p)
  | fwd_bwd {x y z : C} (f : x ⟶ y) (p : Zigzag C x z) :
      PathRel C (Zigzag.fwd f (Zigzag.bwd f p)) p
  | bwd_fwd {x y z : C} (f : y ⟶ x) (p : Zigzag C x z) :
      PathRel C (Zigzag.bwd f (Zigzag.fwd f p)) p

/-- Every connected component of `C` is simply connected (`π₁(|N(C)|, x) = 1` for all `x`). -/
def AllComponentsSimplyConnected (C : Type u) [Category.{v} C] : Prop :=
  ∀ (x : C) (p : Zigzag C x x), PathRel C p (Zigzag.nil x)

/-- A `k`-simplex of the nerve `N(C)` is a functor from the linear order `Fin (k + 1)` to `C`. -/
abbrev NerveSimplex (C : Type u) [Category.{v} C] (k : ℕ) :=
  Fin (k + 1) ⥤ C

/-- The `i`-th coface functor `Fin (k + 1) ⥤ Fin (k + 2)` skipping `i`. -/
def faceFunctor {k : ℕ} (i : Fin (k + 2)) : Fin (k + 1) ⥤ Fin (k + 2) :=
  (Fin.succAboveOrderEmb i).monotone.functor

/-- The `i`-th face map `d_i` on `(k + 1)`-simplices of the nerve `N(C)`. -/
def nerveFace {C : Type u} [Category.{v} C] {k : ℕ} (i : Fin (k + 2))
    (σ : NerveSimplex C (k + 1)) : NerveSimplex C k :=
  faceFunctor i ⋙ σ

/-- Integral `k`-chains of the simplicial nerve `N(C)`. -/
abbrev NerveChain (C : Type u) [Category.{v} C] (k : ℕ) :=
  NerveSimplex C k →₀ ℤ

/-- The simplicial boundary map `∂_{k+1} : C_{k+1}(N(C); ℤ) → C_k(N(C); ℤ)`. -/
noncomputable def nerveBoundary (C : Type u) [Category.{v} C] (k : ℕ)
    (z : NerveChain C (k + 1)) : NerveChain C k :=
  z.sum fun σ c =>
    c • ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (nerveFace i σ) (1 : ℤ)

/-- Vanishing of all positive-degree integral nerve homology groups `H_{k+1}(N(C); ℤ) = 0`. -/
def VanishingNerveHomology (C : Type u) [Category.{v} C] : Prop :=
  ∀ (k : ℕ) (z : NerveChain C (k + 1)),
    nerveBoundary C k z = 0 →
      ∃ w : NerveChain C (k + 2), nerveBoundary C (k + 1) w = z

/-- `Set ↪ 1-Groupoids` preserves all `I`-shaped colimits (all `I`-colimits of sets are
van Kampen). -/
def PreservesSetColimGrpd (I : Type) [SmallCategory I] : Prop :=
  ∀ F : I ⥤ Type, AllComponentsSimplyConnected F.Elements

/-- `Set ↪ Spaces` preserves all `I`-shaped colimits (every connected component of `N(F.Elements)`
is weakly contractible, i.e., simply connected with vanishing positive integral homology). -/
def PreservesSetColimSpaces (I : Type) [SmallCategory I] : Prop :=
  ∀ F : I ⥤ Type,
    AllComponentsSimplyConnected F.Elements ∧ VanishingNerveHomology F.Elements

/-- MathOverflow 510578: there exists a small category `I` that is not a disjoint union of
filtered categories, yet the inclusions `Set ↪ 1-Groupoids` and `Set ↪ Spaces` preserve all
`I`-shaped colimits. -/
theorem main :
    ∃ (I : Type) (_ : SmallCategory I),
      ¬ IsCoproductOfFiltered I ∧
      PreservesSetColimGrpd I ∧
      PreservesSetColimSpaces I := by
  sorry

end OMA.S_mo_510578
