import Mathlib

/-!
# Finite barycenters in possibly incomplete CAT(0) spaces

This is the finitely supported case of the metric-space formulation in
[MathOverflow 277510](https://mathoverflow.net/questions/277510).
Each pair is joined by a constant-speed geodesic on the unit interval.
The squared-distance midpoint inequality is the CAT(0) comparison criterion
for these geodesic spaces. The metric space is locally compact and may be
incomplete. A finite probability measure is represented by points with
nonnegative real weights summing to one. The barycenter minimizes their
weighted sum of squared distances over the whole space.
-/

namespace OMA.S_mo_277510

open scoped BigOperators

universe u

def HasCATZeroComparison (X : Type u) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X,
    γ 0 = x ∧ γ 1 = y ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist x y) ∧
    ∀ z : X, dist z (γ (1 / 2)) ^ 2 ≤
      (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

theorem main :
    ∀ (X : Type u) [MetricSpace X] [LocallyCompactSpace X],
      HasCATZeroComparison X →
        ∀ (n : ℕ) (p : Fin n → X) (w : Fin n → ℝ),
          (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
            ∃ x : X, IsMinOn (fun y : X => ∑ i, w i * dist y (p i) ^ 2) Set.univ x := by
  sorry

end OMA.S_mo_277510
