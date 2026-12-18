import Mathlib

/-!
# Does a constant-volume continuous deformation imply the existence of a volume-preserving
continuous deformation?

Source: https://mathoverflow.net/questions/412026 (Ernest Davis, CC BY-SA 4.0).
Credit: @jeremyfo

The source: for measurable `A ⊆ ℝⁿ` let `μ(A)` be the `n`-dimensional measure of `A`. Let
`B ⊆ ℝⁿ` be homeomorphic to the closed unit ball. Let `Γ : B × [0,1] → ℝⁿ` be a continuous
function such that `Γ(·,0)` is the identity, and for all `t ∈ [0,1]`, `Γ(·,t)` is a
homeomorphism and `μ(Γ(B,t)) = μ(B)`. Does there exist a continuous function
`Φ : B × [0,1] → ℝⁿ` such that `Φ(·,0)` is the identity, and for all `t ∈ [0,1]`, `Φ(·,t)` is
a homeomorphism, `Φ(B,t) = Γ(B,t)`, and for all measurable `A ⊆ B`, `μ(Φ(A,t)) = μ(A)`?

`main` states the positive answer, for every `n`. A counterexample is a proof of the negation
of `main`.

Reading choices, where the source leaves something implicit:
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` and `μ` is its Lebesgue measure (`volume`).
* `Γ(·,t)` and `Φ(·,t)` are maps from `B` to `ℝⁿ`. Such a map is a homeomorphism when it is a
  homeomorphism onto its image, that is a topological embedding.
* The source says it is chiefly interested in `n = 2` and `n = 3`, but asks the question for
  `ℝⁿ`. `main` quantifies over all `n`.

Status, from the comments under the source (not part of the statement): a commenter suggests
that the hypotheses are not enough for `n = 2`, using a closed curve of positive measure.
-/

namespace OMA.S_mo_412026

open MeasureTheory

theorem main :
    ∀ (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin n))),
      Nonempty (B ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) →
      ∀ Γ : B × unitInterval → EuclideanSpace ℝ (Fin n),
        Continuous Γ →
        (∀ x : B, Γ (x, 0) = x) →
        (∀ t : unitInterval, Topology.IsEmbedding fun x : B => Γ (x, t)) →
        (∀ t : unitInterval, volume (Set.range fun x : B => Γ (x, t)) = volume B) →
        ∃ Φ : B × unitInterval → EuclideanSpace ℝ (Fin n),
          Continuous Φ ∧
          (∀ x : B, Φ (x, 0) = x) ∧
          (∀ t : unitInterval, Topology.IsEmbedding fun x : B => Φ (x, t)) ∧
          (∀ t : unitInterval,
            (Set.range fun x : B => Φ (x, t)) = Set.range fun x : B => Γ (x, t)) ∧
          ∀ t : unitInterval, ∀ A : Set (EuclideanSpace ℝ (Fin n)), A ⊆ B → MeasurableSet A →
            volume ((fun x : B => Φ (x, t)) '' {x : B | (x : EuclideanSpace ℝ (Fin n)) ∈ A}) =
              volume A := by
  sorry

end OMA.S_mo_412026
