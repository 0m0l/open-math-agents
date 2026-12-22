import Mathlib

/-!
# Pointwise hinge comparison vs local Alexandrov CBB

Source: https://mathoverflow.net/questions/511701
Credit: @kent234535

Let `X` be a locally compact length space. Pointwise hinge comparison at curvature bound `κ`
states that for every hinge `(γ₁, γ₂)` of geodesics at every point `p ∈ X`, the angle
`θ = ∡[p^{γ₁}_{γ₂}]` exists and satisfies `compAngle κ s t (dist (γ₁ s) (γ₂ t)) ≤ θ` for all
`s, t ∈ (0, ε₀(p, γ₁, γ₂))`. This statement disproves the claim that pointwise hinge comparison
implies uniform local hinge comparison on small neighborhoods (i.e. being locally `CBB(κ)`):
a tripod of three unit segments glued at their origin is a compact geodesic metric space that
satisfies pointwise hinge comparison for every `κ ∈ ℝ`, yet fails uniform local hinge comparison
near the branch point.
-/

namespace OMA.S_mo_511701

/-- Model comparison angle `compAngle κ a b c` in the space form of constant curvature `κ`
for side lengths `a, b, c`. -/
noncomputable def compAngle (κ a b c : ℝ) : ℝ :=
  if κ = 0 then
    Real.arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b))
  else if 0 < κ then
    Real.arccos
      ((Real.cos (Real.sqrt κ * c) - Real.cos (Real.sqrt κ * a) * Real.cos (Real.sqrt κ * b)) /
        (Real.sin (Real.sqrt κ * a) * Real.sin (Real.sqrt κ * b)))
  else
    Real.arccos
      ((Real.cosh (Real.sqrt (-κ) * a) * Real.cosh (Real.sqrt (-κ) * b) -
          Real.cosh (Real.sqrt (-κ) * c)) /
        (Real.sinh (Real.sqrt (-κ) * a) * Real.sinh (Real.sqrt (-κ) * b)))

/-- `γ : ℝ → X` is a unit-speed minimizing geodesic segment of length `L > 0` starting at `p`. -/
def IsGeodesicFrom {X : Type} [MetricSpace X] (p : X) (γ : ℝ → X) (L : ℝ) : Prop :=
  0 < L ∧ γ 0 = p ∧ ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L, dist (γ s) (γ t) = |s - t|

/-- A metric space `X` is a geodesic length space if every pair of points is joined by a
unit-speed minimizing geodesic (trivially parameterized when `x = y`). -/
def IsGeodesicSpace (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, x ≠ y →
    ∃ γ : ℝ → X, IsGeodesicFrom x γ (dist x y) ∧ γ (dist x y) = y

/-- The hinge `(γ₁, γ₂)` has angle `θ` if `compAngle κ s t (dist (γ₁ s) (γ₂ t)) → θ` as
`(s, t) → (0⁺, 0⁺)`. -/
def HasHingeAngle {X : Type} [MetricSpace X] (κ : ℝ) (γ₁ γ₂ : ℝ → X) (θ : ℝ) : Prop :=
  Filter.Tendsto
    (fun q : ℝ × ℝ => compAngle κ q.1 q.2 (dist (γ₁ q.1) (γ₂ q.2)))
    (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhdsWithin 0 (Set.Ioi 0))
    (nhds θ)

/-- Pointwise hinge comparison with curvature bound `κ`: every hinge `(γ₁, γ₂)` at `p ∈ X`
has an angle `θ` and satisfies `compAngle κ s t (dist (γ₁ s) (γ₂ t)) ≤ θ` for all
sufficiently small `s, t > 0`. -/
def PointwiseHingeComparison (κ : ℝ) (X : Type) [MetricSpace X] : Prop :=
  ∀ (p : X) (γ₁ γ₂ : ℝ → X) (L₁ L₂ : ℝ),
    IsGeodesicFrom p γ₁ L₁ → IsGeodesicFrom p γ₂ L₂ →
    ∃ θ : ℝ, HasHingeAngle κ γ₁ γ₂ θ ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ L₁ ∧ ε₀ ≤ L₂ ∧
        ∀ s ∈ Set.Ioo (0 : ℝ) ε₀, ∀ t ∈ Set.Ioo (0 : ℝ) ε₀,
          compAngle κ s t (dist (γ₁ s) (γ₂ t)) ≤ θ

/-- Uniform local hinge comparison near every point `p₀ ∈ X`. -/
def UniformLocalHingeComparison (κ : ℝ) (X : Type) [MetricSpace X] : Prop :=
  ∀ p₀ : X, ∃ U : Set X, IsOpen U ∧ p₀ ∈ U ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ p ∈ U, ∀ (γ₁ γ₂ : ℝ → X) (L₁ L₂ θ : ℝ),
        IsGeodesicFrom p γ₁ L₁ → IsGeodesicFrom p γ₂ L₂ →
        (∀ s ∈ Set.Icc (0 : ℝ) L₁, γ₁ s ∈ U) → (∀ t ∈ Set.Icc (0 : ℝ) L₂, γ₂ t ∈ U) →
        HasHingeAngle κ γ₁ γ₂ θ →
        ∀ s ∈ Set.Ioo (0 : ℝ) (min ε L₁), ∀ t ∈ Set.Ioo (0 : ℝ) (min ε L₂),
          compAngle κ s t (dist (γ₁ s) (γ₂ t)) ≤ θ

/-- Disproof of MathOverflow 511701: for every curvature bound `κ : ℝ`, there exists a compact
(hence locally compact) geodesic metric space satisfying pointwise hinge comparison at `κ`
that fails uniform local hinge comparison. -/
theorem main :
    ∀ κ : ℝ, ¬ (∀ (X : Type) [MetricSpace X] [LocallyCompactSpace X],
      IsGeodesicSpace X → PointwiseHingeComparison κ X → UniformLocalHingeComparison κ X) := by
  sorry

end OMA.S_mo_511701
