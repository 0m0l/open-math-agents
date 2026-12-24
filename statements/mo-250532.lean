import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.MetricSpace.Basic

/-!
# Orbit-space quotient by a discrete isometric action is locally isometric

Source: https://mathoverflow.net/questions/250532

We formalize the metric local-isometry principle from the discussion: given a
metric space `M` and a group `Γ` acting by isometries with locally separated
orbits (`∀ x, ∃ r > 0, ∀ g ≠ 1, r ≤ dist (g • x) x`), the quotient distance
`d([x], [y]) = ⨅ g : Γ, dist x (g • y)` defines a pseudometric on the orbit
space `M / Γ` such that the projection `M → M / Γ` is a local isometry (mapping
a small ball `B(x, ε)` isometrically onto the `ε`-ball around `[x]`).
-/

namespace OMA.S_mo_250532

theorem main :
    ∀ (M Γ : Type) [MetricSpace M] [Group Γ] [MulAction Γ M]
      (_ : ∀ (g : Γ) (x y : M), dist (g • x) (g • y) = dist x y)
      (_ : ∀ x : M, ∃ r > 0, ∀ g : Γ, g ≠ 1 → r ≤ dist (g • x) x),
      ∃ d : MulAction.orbitRel.Quotient Γ M → MulAction.orbitRel.Quotient Γ M → ℝ,
        (∀ u, d u u = 0) ∧
        (∀ u v, 0 ≤ d u v) ∧
        (∀ u v, d u v = d v u) ∧
        (∀ u v w, d u w ≤ d u v + d v w) ∧
        (∀ x y : M, d (Quotient.mk (MulAction.orbitRel Γ M) x)
            (Quotient.mk (MulAction.orbitRel Γ M) y) = ⨅ g : Γ, dist x (g • y)) ∧
        (∀ x : M, ∃ ε > 0,
          (∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε,
            d (Quotient.mk (MulAction.orbitRel Γ M) y)
              (Quotient.mk (MulAction.orbitRel Γ M) z) = dist y z) ∧
          (∀ w : MulAction.orbitRel.Quotient Γ M,
            d (Quotient.mk (MulAction.orbitRel Γ M) x) w < ε ↔
              ∃ y ∈ Metric.ball x ε, Quotient.mk (MulAction.orbitRel Γ M) y = w)) := by
  sorry

end OMA.S_mo_250532
