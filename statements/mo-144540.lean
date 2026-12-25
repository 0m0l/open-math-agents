import Mathlib

/-!
Source: https://mathoverflow.net/questions/144540
Credit: @Kay0k1

Explicit singleton basis for uniformly separated metric spaces. The entire basis is locally finite with the same witnessing radius, without selecting covers. Not a ZF independence result.
-/

namespace OMA.S_mo_144540

theorem main :
  ∀ (X : Type) [MetricSpace X] (r : ℝ), 0 < r → (∀ x y : X, x ≠ y → r ≤ dist x y) →
    (∀ x : X, Metric.ball x r = {x}) ∧
    (∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ y : X, x ∈ Metric.ball y r ∧ Metric.ball y r ⊆ U) ∧
    (∀ x : X, {y : X | (Metric.ball x r ∩ Metric.ball y r).Nonempty}.Finite) := by
  sorry

end OMA.S_mo_144540
