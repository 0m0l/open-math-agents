import Mathlib

/-!
# Boundedness of positive solutions of Delta u = (f + g) u on the plane
Source: https://mathoverflow.net/questions/132259
The asker recalls that for f >= 0, f not identically zero, every positive solution of
Delta u = f u on R^2 is unbounded, and asks whether the same holds for Delta u = (f + g) u
whenever Delta v = g v has some positive solution v. The answer is yes.
Claim: let f be nonnegative and nonzero somewhere, g arbitrary, v > 0 a C^2 solution of
Delta v = g v on the Euclidean plane. Then no C^2 solution u > 0 of Delta u = (f + g) u is bounded above.
-/

namespace OMA.S_mo_132259

open Laplacian

theorem main :
    ∀ (f g u v : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ x, 0 ≤ f x) → (∃ x, f x ≠ 0) →
      ContDiff ℝ 2 u → ContDiff ℝ 2 v → (∀ x, 0 < u x) → (∀ x, 0 < v x) →
      (∀ x, Δ v x = g x * v x) → (∀ x, Δ u x = (f x + g x) * u x) →
      ¬ BddAbove (Set.range u) := by
  sorry

end OMA.S_mo_132259
