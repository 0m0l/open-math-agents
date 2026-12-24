import Mathlib

/-!
# Restriction of souls and nearest-point projections in ℝ-trees

Source: https://arxiv.org/abs/2403.02779, Definition `def:soul` and Lemma `lem:soul`.
Credit: @yhay81

In an ℝ-tree `(X, d)` (a geodesic metric space in which every geodesic triangle is contained in
the union of two of its sides, equivalently every pair of points is joined by a unique geodesic
segment `seg x y` with `seg x y ⊆ seg x z ∪ seg z y`):

- A set `Y ⊆ X` is geodesically convex if `∀ x ∈ Y, ∀ y ∈ Y, seg x y ⊆ Y`.
- A set `Γ ⊆ X` is a soul of `A` if `Γ` is closed, `Γ ⊆ closure A`, and `Γ` is geodesically
  convex.
- A point `y ∈ Γ` is the nearest-point projection `π_Γ(x)` if it minimizes `dist x ·` on `Γ`.

Lemma `lem:soul`: if `B ⊆ A ⊆ X` are geodesically convex (connected in the tree), `Γ ⊆ A` is a
soul of `A`, and `B ∩ Γ` is nonempty, then:
1. `closure (B ∩ Γ)` is a soul of `B`.
2. For every `x ∈ B`, there exists a unique nearest point `y ∈ Γ` to `x`, and it lies in `Γ ∩ B`.
3. Consequently, for any projection map `π : X → X` sending each `x ∈ B` to a nearest point of `Γ`,
   we have `π '' B = Γ ∩ B`.

Conventions and scope:
- Since the paper works in a tree `X` where connected subsets coincide with geodesically convex
  subsets (Definition `def:soul`(2)), we model `X` via the structure `GeodesicTree` bundling a
  `MetricSpace`, symmetric geodesic segments `seg`, isometric parameterizations, and the tripod
  inclusion `seg x y ⊆ seg x z ∪ seg z y`.
- Note: Lemma `lem:soul` does not require `X` to be complete or `Γ` to be compact; existence and
  uniqueness of nearest points in `Γ` for `x ∈ B` follow directly from `IsClosed Γ`, geodesic
  convexity, and `(B ∩ Γ).Nonempty`.
- Not formalized: the Vicsek cable system construction or the `L^p` reverse quasi-Riesz estimates.
-/

namespace OMA.S_arxiv_2403_02779

/-- A geodesic metric space satisfying the ℝ-tree inclusion property (every geodesic triangle
has each side contained in the union of the other two). -/
class GeodesicTree (X : Type*) extends MetricSpace X where
  /-- The unique geodesic segment joining two points. -/
  seg : X → X → Set X
  /-- Symmetry of geodesic segments. -/
  seg_symm : ∀ x y : X, seg x y = seg y x
  /-- Existence of an isometric parameterization of `seg x y` over `[0, dist x y]`. -/
  geod : ∀ x y : X, ∃ γ : ℝ → X,
    γ 0 = x ∧ γ (dist x y) = y ∧
    γ '' Set.Icc 0 (dist x y) = seg x y ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|
  /-- The ℝ-tree property: every geodesic side lies in the union of the other two. -/
  seg_triangle : ∀ x y z : X, seg x y ⊆ seg x z ∪ seg z y

/-- A subset is geodesically convex if it contains the geodesic segment between any two of its
points. -/
def GeodConvex {X : Type*} [GeodesicTree X] (Y : Set X) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, GeodesicTree.seg x y ⊆ Y

/-- A closed geodesically convex subset contained in the closure of `A`. -/
def IsSoul {X : Type*} [GeodesicTree X] (Γ A : Set X) : Prop :=
  IsClosed Γ ∧ Γ ⊆ closure A ∧ GeodConvex Γ

theorem main :
    ∀ {X : Type*} [GeodesicTree X] {A B Γ : Set X},
      B ⊆ A → GeodConvex A → GeodConvex B → IsSoul Γ A → Γ ⊆ A → (B ∩ Γ).Nonempty →
      IsSoul (closure (B ∩ Γ)) B ∧
      (∀ x ∈ B, ∃! y : X, y ∈ Γ ∧ ∀ w ∈ Γ, dist x y ≤ dist x w) ∧
      (∀ π : X → X, (∀ x ∈ B, π x ∈ Γ ∧ ∀ w ∈ Γ, dist x (π x) ≤ dist x w) →
        π '' B = Γ ∩ B) := by sorry

end OMA.S_arxiv_2403_02779
