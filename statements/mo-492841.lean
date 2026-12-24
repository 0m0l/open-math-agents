import Mathlib

/-!
# To partition the surface of a cube into connected congruent sets

Source: https://mathoverflow.net/questions/492841
Credit: @pankajarm

What is stated:
MathOverflow 492841 asks how to partition the surface of a cube into `n` connected, mutually
congruent sets (congruent as planar regions when flattened onto a plane, with subcase (1) ruling
out regions connected only at a single vertex), explicitly highlighting `n = 5` as the first
non-obvious case beyond multiples of 2 and 3.

The two answers settle `n = 4` (accepted answer 518039, Abel et al. 2017: four congruent Latin
crosses on a cube of side length `2`) and `n = 5` (top-voted answer 518100, Uehara and Liu: five
congruent Latin crosses on a cube of side length `Real.sqrt 5`).

We formalize the Euclidean cube surface `CubeSurface s ⊆ Fin 3 → ℝ`, the planar Latin cross
`LatinCross ⊆ ℝ × ℝ` (six unit squares), and flat isometric foldings `IsFlatFolding s φ` that map
`LatinCross` continuously onto `CubeSurface s` while preserving Euclidean distances on every
unit-square-and-face intersection. `main` asserts:
1. `IsConnected (interior LatinCross)` (each piece has a connected interior, satisfying subcase (1)
   with no vertex-only connections);
2. `HasLatinCrossPartition 4 2` (four congruent Latin crosses partition `CubeSurface 2` with
   pairwise disjoint, injective interiors);
3. `HasLatinCrossPartition 5 (Real.sqrt 5)` (five congruent Latin crosses partition
   `CubeSurface (Real.sqrt 5)` with pairwise disjoint, injective interiors).
-/

namespace OMA.S_mo_492841

/-- The surface of the axis-aligned cube `[0, s]^3` in `ℝ^3`. -/
def CubeSurface (s : ℝ) : Set (Fin 3 → ℝ) :=
  {p : Fin 3 → ℝ | (∀ i : Fin 3, 0 ≤ p i ∧ p i ≤ s) ∧ (∃ i : Fin 3, p i = 0 ∨ p i = s)}

/-- The six closed square faces of `CubeSurface s`. -/
def CubeFace (s : ℝ) (f : Fin 6) : Set (Fin 3 → ℝ) :=
  {p : Fin 3 → ℝ | p ∈ CubeSurface s ∧
    match f with
    | 0 => p 2 = 0
    | 1 => p 2 = s
    | 2 => p 1 = 0
    | 3 => p 1 = s
    | 4 => p 0 = s
    | 5 => p 0 = 0}

/-- The six unit-square integer cells forming the standard planar Latin cross. -/
def crossCells : List (ℤ × ℤ) :=
  [(0, 0), (0, 1), (-1, 0), (1, 0), (0, -1), (0, -2)]

/-- The closed unit square `[c.1, c.1 + 1] × [c.2, c.2 + 1]` in `ℝ^2`. -/
def UnitSquare (c : ℤ × ℤ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | (c.1 : ℝ) ≤ q.1 ∧ q.1 ≤ (c.1 : ℝ) + 1 ∧ (c.2 : ℝ) ≤ q.2 ∧ q.2 ≤ (c.2 : ℝ) + 1}

/-- The standard planar Latin cross made of six unit squares. -/
def LatinCross : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | ∃ c ∈ crossCells, q ∈ UnitSquare c}

/-- A continuous folding of `LatinCross` onto `CubeSurface s` that is a Euclidean isometry on every
unit-square-and-face piece. -/
def IsFlatFolding (s : ℝ) (φ : ℝ × ℝ → (Fin 3 → ℝ)) : Prop :=
  (∀ q ∈ LatinCross, φ q ∈ CubeSurface s) ∧
  ContinuousOn φ LatinCross ∧
  ∀ c ∈ crossCells, ∀ f : Fin 6, ∀ q₁ ∈ UnitSquare c, ∀ q₂ ∈ UnitSquare c,
    φ q₁ ∈ CubeFace s f → φ q₂ ∈ CubeFace s f →
    ∑ i : Fin 3, (φ q₁ i - φ q₂ i) ^ 2 = (q₁.1 - q₂.1) ^ 2 + (q₁.2 - q₂.2) ^ 2

/-- A partition of `CubeSurface s` into `n` congruent folded Latin crosses that cover the surface
and have pairwise disjoint, injective interiors. -/
def HasLatinCrossPartition (n : ℕ) (s : ℝ) : Prop :=
  ∃ φ : Fin n → (ℝ × ℝ → (Fin 3 → ℝ)),
    (∀ k : Fin n, IsFlatFolding s (φ k)) ∧
    (⋃ k : Fin n, φ k '' LatinCross) = CubeSurface s ∧
    ∀ k₁ k₂ : Fin n, ∀ q₁ ∈ interior LatinCross, ∀ q₂ ∈ interior LatinCross,
      φ k₁ q₁ = φ k₂ q₂ → k₁ = k₂ ∧ q₁ = q₂

theorem main :
    IsConnected (interior LatinCross) ∧
    HasLatinCrossPartition 4 2 ∧
    HasLatinCrossPartition 5 (Real.sqrt 5) := by
  sorry

end OMA.S_mo_492841
