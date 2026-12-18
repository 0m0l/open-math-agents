import Mathlib

/-!
# Cardinality at maximal covering-number growth

The question asks whether the ultrametric argument extends to arbitrary compact
doubling metric spaces when growth is measured by open-ball covering numbers.
If every ball can be covered by `K` balls of half the radius and the global
covering number is bounded below by a positive constant times
`ε ^ (-log₂ K)` for all sufficiently small positive `ε`, then the space
has continuum cardinality for `K ≥ 2`. The dimension-zero case is a singleton.

The growth bound is imposed on every finite set of centers covering the space.
Compactness guarantees that there are finite covers at each positive radius,
so this is a bound on the least size of such a cover. The proof refines a finite
subcover of a hypothetical countable enumeration. The refined cover contradicts
the quantitative lower bound. The perfect set theorem supplies continuum
cardinality. The question page discusses logarithmic box-counting growth,
while the hypothesis here is the explicit uniform lower bound in the post.
-/

open Metric Set

namespace OMA.S_mo_271214

/-- Open balls of radius `r` centered in a finite set `T` cover `S`. -/
def Covers {X : Type*} [MetricSpace X] (r : ℝ) (S : Set X) (T : Finset X) : Prop :=
  ∀ x ∈ S, ∃ t ∈ T, x ∈ ball t r

theorem main : ∀ {X : Type*} [MetricSpace X] [CompactSpace X] (K : ℕ), 0 < K →
    (∀ (x : X) (r : ℝ), 0 < r →
      ∃ T : Finset X, T.card ≤ K ∧ Covers (r / 2) (ball x r) T) →
    (∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ T : Finset X, Covers ε univ T →
        c * ε ^ (-Real.logb 2 (K : ℝ)) ≤ (T.card : ℝ)) →
    Cardinal.mk X = if K = 1 then 1 else Cardinal.continuum := by
  sorry

end OMA.S_mo_271214
