import Mathlib

/-!
# Cubing the cube with exactly one congruent pair

Source: https://mathoverflow.net/questions/469655
-/

namespace OMA.S_mo_469655

abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- The closed cube with one vertex at the origin and side length `s`. -/
def axisAlignedCube (s : ℝ) : Set Point :=
  {x | ∀ k, x k ∈ Set.Icc 0 s}

/-- The unit cube is tiled by `n` strictly smaller cubes with disjoint interiors.
Exactly one unordered pair of pieces has equal side length. -/
def AdmitsDissection (n : ℕ) : Prop :=
  ∃ (side : Fin n → ℝ) (placement : Fin n → AffineIsometryEquiv ℝ Point Point),
    let piece := fun i => placement i '' axisAlignedCube (side i)
    (∀ i, 0 < side i ∧ side i < 1) ∧
      (⋃ i, piece i) = axisAlignedCube 1 ∧
      Pairwise (fun i j => Disjoint (interior (piece i)) (interior (piece j))) ∧
      ∃ i j : Fin n, i < j ∧
        ∀ a b : Fin n, a < b → (side a = side b ↔ a = i ∧ b = j)

/-- There is a least number of pieces for which such a dissection exists. -/
theorem main : ∃ n : ℕ, IsLeast {m | AdmitsDissection m} n := by
  sorry

end OMA.S_mo_469655
