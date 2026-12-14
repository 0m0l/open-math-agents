import Mathlib

/-!
# If all max area planar sections of a solid are centrally symmetric, will the solid as whole be centrally symmetric?

Source: https://mathoverflow.net/questions/472913
Credit: @TannerHurst

The post asks several questions. This file formalizes the second one, which is the title
question: if a convex solid has the property that all its maximal area planar sections
(sections of maximal area with normal in any specified direction) are centrally symmetric
planar figures, does it follow that the solid is centrally symmetric?

The statement below claims that the answer is yes.

Notes on the translation.

* A convex solid is a convex body `K` in `ℝ³ = EuclideanSpace ℝ (Fin 3)`: a compact convex set
  with nonempty interior.
* For a direction `u ≠ 0` and `t : ℝ`, the planar section of `K` with normal `u` at level `t` is
  `K ∩ {x | ⟪x, u⟫ = t}`.
* Area is measured by the 2-dimensional Hausdorff measure `μH[2]`. With Mathlib's normalization
  it is a fixed constant multiple of area on every plane, which does not change which sections
  have maximal area.
* A section is maximal when no parallel section has larger area. Every maximal section, for
  every direction, is required to be centrally symmetric.
* A set `S` is centrally symmetric when there is a center `c` with `2c - x ∈ S` for all `x ∈ S`
  (equivalently `S = 2c - S`).
-/

namespace OMA.S_mo_472913

open MeasureTheory

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The section of `K` by the plane `⟪x, u⟫ = t`. -/
def planeSection (K : Set E3) (u : E3) (t : ℝ) : Set E3 :=
  K ∩ {x | inner ℝ x u = t}

/-- `S` is centrally symmetric: it is invariant under the point reflection `x ↦ 2c - x` for some
center `c`. -/
def IsCentrallySymmetric (S : Set E3) : Prop :=
  ∃ c : E3, ∀ x ∈ S, (2 : ℝ) • c - x ∈ S

theorem main : ∀ K : Set E3, Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (∀ u : E3, u ≠ 0 → ∀ t : ℝ,
      (∀ s : ℝ, μH[2] (planeSection K u s) ≤ μH[2] (planeSection K u t)) →
      IsCentrallySymmetric (planeSection K u t)) →
    IsCentrallySymmetric K := by
  sorry

end OMA.S_mo_472913
