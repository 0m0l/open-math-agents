import Mathlib

/-!
# Cylindrical ball neighborhoods of isolated critical points

Source: https://arxiv.org/html/2208.09939v2#Thmtheorem1
Credit: @shingokmg

Conjecture 1 of Rustam Sadykov and Stanislav Trunov, with the definition
in Section 2. The statement is local on the interior of a smooth manifold.
In an interior manifold chart, a smooth Riemannian metric is given by
smooth positive definite symmetric matrices. The gradient is characterized
by pairing it against every tangent vector to recover the differential.
Smooth embedded corners and smooth boundary faces use ambient charts to
coordinate quadrants and to half-hyperplanes, respectively.
-/

namespace OMA.S_arxiv_2208_09939

open Set
open scoped BigOperators ContDiff

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A smooth ambient chart taking a neighborhood of `x` in `S` to the local model. -/
def HasLocalModel {n : ℕ} (S : Set (Coordinates n)) (x : Coordinates n)
    (model : Set (Coordinates n)) : Prop :=
  ∃ chart : OpenPartialHomeomorph (Coordinates n) (Coordinates n),
    x ∈ chart.source ∧ chart x = 0 ∧
    ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
    ∀ y ∈ chart.source, y ∈ S ↔ chart y ∈ model

def HasSmoothCorners {n : ℕ} (S : Set (Coordinates n)) : Prop :=
  ∀ x ∈ S, ∃ constrained : Finset (Fin n),
    HasLocalModel S x {u | ∀ i ∈ constrained, 0 ≤ u i}

/-- An embedded hypersurface with smooth boundary, allowing an empty face. -/
def IsSmoothFace {n : ℕ} (S : Set (Coordinates n)) : Prop :=
  ∀ x ∈ S, ∃ normal : Fin n, ∃ constrained : Finset (Fin n),
    normal ∉ constrained ∧ constrained.card ≤ 1 ∧
    HasLocalModel S x {u | u normal = 0 ∧ ∀ i ∈ constrained, 0 ≤ u i}

/-- The gradient of `f` for some smooth Riemannian metric on `U`. -/
def IsMetricGradient {n : ℕ} (U : Set (Coordinates n)) (f : Coordinates n → ℝ)
    (X : Coordinates n → Coordinates n) : Prop :=
  ∃ g : Coordinates n → Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U) ∧
    (∀ x ∈ U, (g x).PosDef) ∧
    ∀ x ∈ U, ∀ v : Coordinates n,
      fderiv ℝ f x v = ∑ i, ∑ j, X x i * g x i j * v j

/-- Membership is preserved along every gradient-flow segment that stays in the slab. -/
def IsFlowSaturated {n : ℕ} (slab H : Set (Coordinates n))
    (X : Coordinates n → Coordinates n) : Prop :=
  ∀ (γ : ℝ → Coordinates n) (s t : ℝ), s ≤ t →
    MapsTo γ (Icc s t) slab →
    (∀ r ∈ Icc s t, HasDerivWithinAt γ (X (γ r)) (Icc s t) r) →
    (∃ r ∈ Icc s t, γ r ∈ H) → MapsTo γ (Icc s t) H

def IsCylindricalBall {n : ℕ} (U : Set (Coordinates n)) (f : Coordinates n → ℝ)
    (x₀ : Coordinates n) (H : Set (Coordinates n)) : Prop :=
  IsCompact H ∧ x₀ ∈ interior H ∧ H ⊆ U ∧
    Nonempty (H ≃ₜ Metric.closedBall (0 : Coordinates n) 1) ∧
    HasSmoothCorners H ∧
    ∃ ε > (0 : ℝ), ∃ X : Coordinates n → Coordinates n,
      let low := f x₀ - ε
      let high := f x₀ + ε
      let slab := {x ∈ U | f x ∈ Icc low high}
      H ⊆ slab ∧
        IsSmoothFace (H ∩ f ⁻¹' {low}) ∧ IsSmoothFace (H ∩ f ⁻¹' {high}) ∧
        IsMetricGradient U f X ∧ IsFlowSaturated slab H X

theorem main :
    ∀ (n : ℕ) (U : Set (Coordinates n)) (f : Coordinates n → ℝ)
      (x₀ : Coordinates n),
      IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U → fderiv ℝ f x₀ = 0 →
      (∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) →
      ∃ H : Set (Coordinates n), IsCylindricalBall U f x₀ H := by
  sorry

end OMA.S_arxiv_2208_09939
