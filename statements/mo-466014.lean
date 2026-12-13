import Mathlib

/-!
# Milnor’s smoothed corners technique for a product of manifolds with boundary and boundary defining functions

Source: https://mathoverflow.net/questions/466014 (zarathustra, 27 February 2024)
Credit: @sobrien032

“My question is, how to make sense of smoothness of $\rho$ on the part of the boundary
$\{ \rho_1=0, \rho_2=0$ } of $\overline{N}$?”

“Is it possible to make that more clear?”

`main` states that the proposed inverse radius is smooth at every corner in the rounded structure.

Conventions:
* The inverse-square prescription on the interior gives the positive inverse radius
  `ρ₁ * ρ₂ / sqrt (ρ₁ ^ 2 + ρ₂ ^ 2)`. This fixes the repeated `ρ₁` in the displayed numerator.
  The boundary value is zero, as required of a boundary defining function and by continuity.
  In particular, the formula at the corner does not rely on division by zero.
* Smoothness at a point of a manifold with boundary is smooth extendibility to an open
  neighborhood in the ambient coordinates of a boundary chart. The question supplies collars
  with `ρ₁` and `ρ₂` as their respective first coordinates and rounds their product by
  `(ρ₁, ρ₂) ↦ (2 * ρ₁ * ρ₂, ρ₁ ^ 2 - ρ₂ ^ 2)`.
  The two collar widths are arbitrary and positive. The image of the product of these collars
  is a neighborhood of the origin relative to the closed half-plane in the rounded normal
  coordinates. Arbitrary `n`, open `V : Set (Fin n → ℝ)`, and `y ∈ V` describe the
  tangential chart and its base point. The radial compactification of the line contributes
  the second collar at either endpoint and has zero tangential dimensions there.
* The collars in the question identify a neighborhood of each actual corner with one of these
  chart domains. The predicate therefore expresses the local question for the full product
  in every dimension, independently of the global compactification. The asserted extension
  agrees with the inverse radius on the entire portion of the rounded chart in its domain,
  including the boundary. Smooth means `C∞`.
* The request for clarification is expressed by testing the smoothness of the specific
  proposed inverse radius. The discussion of the rounding construction and the broader
  motivation to find a boundary defining function explain that question. Pierre PC's comment
  addresses the motivation by giving the rounded normal coordinate itself.
-/

namespace OMA.S_mo_466014

open Set
open scoped ContDiff

/-- The normal part of the rounded chart in the product of the two collars. -/
def roundNormal (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * (p.1 * p.2), p.1 ^ 2 - p.2 ^ 2)

/-- The proposed inverse radius on the closed quadrant, with its boundary value. -/
noncomputable def inverseRadius (p : ℝ × ℝ) : ℝ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else p.1 * p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

/-- The proposed inverse radius extends smoothly across the corner in every rounded chart. -/
theorem main :
    ∀ (n : ℕ) (V : Set (Fin n → ℝ)) (y : Fin n → ℝ) (ε₁ ε₂ : ℝ),
      IsOpen V → y ∈ V → 0 < ε₁ → 0 < ε₂ →
      ∃ (U : Set ((Fin n → ℝ) × (ℝ × ℝ))) (g : (Fin n → ℝ) × (ℝ × ℝ) → ℝ),
        IsOpen U ∧ (y, (0, 0)) ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
          ∀ y' ∈ V, ∀ a ∈ Ico 0 ε₁, ∀ b ∈ Ico 0 ε₂,
            (y', roundNormal (a, b)) ∈ U →
              g (y', roundNormal (a, b)) = inverseRadius (a, b) := by
  sorry

end OMA.S_mo_466014
