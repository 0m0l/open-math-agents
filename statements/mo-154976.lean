import Mathlib

/-!
# Strictly convex renormings making power bounded operators into contractions

Source: https://mathoverflow.net/questions/154976
Credit: @marcusbuffett

A sufficient condition is that the starting norm be strictly convex and
that the operator norms of the powers be summable. The orbit sum defines an
equivalent strictly convex norm in which the operator is a contraction.
The construction uses no separability assumption.
-/

namespace OMA.S_mo_154976

theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [StrictConvexSpace ℝ X] (T : X →L[ℝ] X),
    Summable (fun k : ℕ ↦ ‖T ^ k‖) →
      ∃ (N : X → ℝ) (C : ℝ),
        (∀ x, ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) ∧
        (∀ (r : ℝ) x, N (r • x) = |r| * N x) ∧
        (∀ x y, N (x + y) ≤ N x + N y) ∧
        (∀ x y, N x = 1 → N y = 1 → x ≠ y → N ((1 / 2 : ℝ) • (x + y)) < 1) ∧
        (∀ x, N (T x) ≤ N x) := by
  sorry

end OMA.S_mo_154976
