import Mathlib

/-!
# Neighborly family of coins

Source: https://mathoverflow.net/questions/198847
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

The post starts from a puzzle (five identical coins can be arranged so that every coin touches
every other coin, using the third dimension) and asks: can you prove that six coins can not be
arranged to pairwise touch each other? It allows two meanings of coin:
(1) a closed unit 2-dimensional disk, where the relative interiors of the disks are disjoint;
(2) a thin coin, a copy of `B₁² × B_ε¹` for `ε` arbitrarily small, with disjoint interiors.

`main` states this claim in Euclidean three-space `ℝ³ = EuclideanSpace ℝ (Fin 3)`: six coins
can not pairwise touch, under at least one of the two readings. The post lets the reader pick
the reading, so the claim is the disjunction of the two impossibility statements; refuting
`main` refutes the claim under both readings.
* Reading (1): a coin is the image of the standard disk `{x² + y² ≤ 1, z = 0}` under an isometry
  `g : ℝ³ → ℝ³`. Its relative interior is Mathlib's `intrinsicInterior ℝ`, the interior of the
  set inside its affine span. The first disjunct says that no six such disks (indexed by
  `Fin 6`) have every two distinct members intersecting with disjoint relative interiors.
* Reading (2): a coin of half-thickness `ε` (thickness `2ε`) is the image of `{x² + y² ≤ 1, |z| ≤ ε}`, that is
  `B₁² × B_ε¹` with closed balls, under an isometry of `ℝ³`; its interior is the topological
  interior in `ℝ³`. For `ε` arbitrarily small is read as: for every sufficiently small `ε`,
  i.e. there is `ε₀ > 0` such that for every `0 < ε < ε₀` no six coins of half-thickness `ε`
  have every two distinct members intersecting with disjoint interiors.
Two coins touch when the two closed sets have a common point and the interiors (relative
interiors in reading (1)) do not meet. This is all the post requires, so a contact at a single
point counts as touching. The coins are congruent since all are copies of one set.

Not formalized: the post's second question, how many coins (or unit `k`-balls, `k < n`) can
pairwise touch in dimension `n`.
-/

namespace OMA.S_mo_198847

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The standard closed unit 2-disk `{x² + y² ≤ 1, z = 0}` in `ℝ³`. -/
def stdDisk : Set E3 := {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ p 2 = 0}

/-- The standard thin coin `B₁² × B_ε¹ = {x² + y² ≤ 1, |z| ≤ ε}` in `ℝ³`. -/
def stdThinCoin (ε : ℝ) : Set E3 := {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ |p 2| ≤ ε}

/-- A coin in reading (1): an isometric copy in `ℝ³` of the closed unit 2-disk. -/
def IsDiskCoin (D : Set E3) : Prop :=
  ∃ g : E3 → E3, Isometry g ∧ D = g '' stdDisk

/-- A coin of half-thickness `ε` in reading (2): an isometric copy in `ℝ³` of `B₁² × B_ε¹`. -/
def IsThinCoin (ε : ℝ) (C : Set E3) : Prop :=
  ∃ g : E3 → E3, Isometry g ∧ C = g '' stdThinCoin ε

theorem main :
    (¬ ∃ D : Fin 6 → Set E3, (∀ i, IsDiskCoin (D i)) ∧
        ∀ i j, i ≠ j → (D i ∩ D j).Nonempty ∧
          Disjoint (intrinsicInterior ℝ (D i)) (intrinsicInterior ℝ (D j))) ∨
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ¬ ∃ C : Fin 6 → Set E3, (∀ i, IsThinCoin ε (C i)) ∧
        ∀ i j, i ≠ j → (C i ∩ C j).Nonempty ∧
          Disjoint (interior (C i)) (interior (C j))) := by
  sorry

end OMA.S_mo_198847
