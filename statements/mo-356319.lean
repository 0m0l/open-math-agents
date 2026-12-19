import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certified linear envelopes for nonlinear network design

Source: https://mathoverflow.net/questions/356319

For a nonnegative quadratic head-loss coefficient, a midpoint tangent
and an endpoint chord give a two-line outer relaxation. Its exact
thickness controls equality residuals. A solver lower bound transfers
to the original problem, and a true feasible candidate gives a certified
gap. Replacing the equality by chord equality can destroy feasibility
even with arbitrarily small interpolation error. Compact limit points
of refining outer relaxations satisfy the exact equation.
-/

open Filter Set
open scoped Topology

namespace OMA.S_mo_356319

noncomputable def headLoss (κ x : ℝ) : ℝ := κ * x ^ 2

noncomputable def midTangent (κ l u x : ℝ) : ℝ :=
  κ * ((l + u) * x - ((l + u) / 2) ^ 2)

noncomputable def chord (κ l u x : ℝ) : ℝ :=
  κ * ((l + u) * x - l * u)

theorem main :
    (∀ κ l u x : ℝ, 0 ≤ κ → l ≤ x → x ≤ u →
      midTangent κ l u x ≤ headLoss κ x ∧
      headLoss κ x ≤ chord κ l u x ∧
      chord κ l u x - midTangent κ l u x = κ * (u - l) ^ 2 / 4) ∧
    (∀ κ l u x y : ℝ, 0 ≤ κ → l ≤ x → x ≤ u →
      midTangent κ l u x ≤ y → y ≤ chord κ l u x →
      |y - headLoss κ x| ≤ κ * (u - l) ^ 2 / 4) ∧
    (∀ (X : Type) (C R : Set X), C ⊆ R →
      ∀ f fR : X → ℝ, (∀ x ∈ C, fR x ≤ f x) →
      ∀ L : ℝ, (∀ x ∈ R, L ≤ fR x) → ∀ xh ∈ C,
        L ≤ f xh ∧ ∀ x ∈ C, L ≤ f x ∧ f xh - f x ≤ f xh - L) ∧
    (∀ (X : Type) (C : Set X) (f app : X → ℝ) (δ : ℝ),
      (∀ x ∈ C, |app x - f x| ≤ δ) → ∀ y ∈ C, (∀ x ∈ C, app y ≤ app x) →
      ∀ x ∈ C, f y - f x ≤ 2 * δ) ∧
    (∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ d ^ 2 < ε ∧
      (∃ x : ℝ, x = d ∧ headLoss 1 x = d ^ 2) ∧
      ¬ ∃ x : ℝ, x = d ∧ chord 1 0 (2 * d) x = d ^ 2) ∧
    (∀ (X : Type) [MetricSpace X] (D : Set X), IsCompact D →
      ∀ paths : ℕ → X, (∀ n, paths n ∈ D) →
      ∀ res f : X → ℝ, Continuous res → Continuous f →
      ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) →
      (∀ n, |res (paths n)| ≤ ε n) →
      ∀ v : ℝ, (∀ n, f (paths n) ≤ v) →
      ∃ z ∈ D, res z = 0 ∧ f z ≤ v) := by
  sorry


end OMA.S_mo_356319
