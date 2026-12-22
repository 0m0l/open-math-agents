import Mathlib

/-!
# Isometry-minimized Hausdorff distance between planar sets

Source: https://mathoverflow.net/questions/357124

Given two planar sets `C₁, C₂ ⊆ ℝ²` (modeled on `EuclideanSpace ℝ (Fin 2)`), the MathOverflow
question defines the *difference* between `C₁` and `C₂` as the infimum of the Hausdorff distance
`hausdorffDist (T '' C₁) C₂` over all Euclidean isometries `T` of `ℝ²`.

We establish the fundamental metric properties of this isometry-minimized Hausdorff difference
`isoDiff`:
1. `0 ≤ isoDiff C₁ C₂` and `isoDiff C C = 0`.
2. **Isometry invariance**: `isoDiff (S '' C₁) (T '' C₂) = isoDiff C₁ C₂` for all isometries `S, T`.
3. **Symmetry**: `isoDiff C₁ C₂ = isoDiff C₂ C₁`.
4. **Triangle inequality**: for nonempty bounded sets `C₁, C₂, C₃`,
   `isoDiff C₁ C₃ ≤ isoDiff C₁ C₂ + isoDiff C₂ C₃`.
5. **Diameter stability**: for nonempty bounded sets `C₁, C₂`,
   `|Metric.diam C₁ - Metric.diam C₂| ≤ 2 * isoDiff C₁ C₂`.
-/

namespace OMA.S_mo_357124

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The infimum of the Hausdorff distance between `C₁` and `C₂` over all Euclidean isometries. -/
noncomputable def isoDiff (C₁ C₂ : Set Plane) : ℝ :=
  ⨅ T : Plane ≃ᵢ Plane, Metric.hausdorffDist (T '' C₁) C₂

theorem main :
    (∀ C₁ C₂ : Set Plane, 0 ≤ isoDiff C₁ C₂) ∧
    (∀ C : Set Plane, isoDiff C C = 0) ∧
    (∀ (C₁ C₂ : Set Plane) (S T : Plane ≃ᵢ Plane),
      isoDiff (S '' C₁) (T '' C₂) = isoDiff C₁ C₂) ∧
    (∀ C₁ C₂ : Set Plane, isoDiff C₁ C₂ = isoDiff C₂ C₁) ∧
    (∀ C₁ C₂ C₃ : Set Plane,
      C₁.Nonempty → C₂.Nonempty → C₃.Nonempty →
      Bornology.IsBounded C₁ → Bornology.IsBounded C₂ → Bornology.IsBounded C₃ →
      isoDiff C₁ C₃ ≤ isoDiff C₁ C₂ + isoDiff C₂ C₃) ∧
    (∀ C₁ C₂ : Set Plane,
      C₁.Nonempty → C₂.Nonempty →
      Bornology.IsBounded C₁ → Bornology.IsBounded C₂ →
      |Metric.diam C₁ - Metric.diam C₂| ≤ 2 * isoDiff C₁ C₂) := by
  sorry

end OMA.S_mo_357124
