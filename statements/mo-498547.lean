import Mathlib

/-!
# A sufficient approximation condition for ℓp coordinates

Source: https://mathoverflow.net/questions/498547

Choose an orthonormal basis adapted to the nested subspaces.
In the block added after the nth subspace, the squared coordinate
sum is bounded by the squared approximation error. The comparison
of the ℓp and ℓ2 norms in a block of dimension at most 2^(n+1)
gives the weighted summability condition. The approximation errors
converge to zero, so coordinates orthogonal to the closure of the
union of the subspaces vanish for every point of X.
-/

namespace OMA.S_mo_498547

open Set

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [TopologicalSpace.SeparableSpace H],
      ¬ Module.Finite ℝ H →
      ∀ (X : Set H) (p : ℝ), 0 < p → p < 2 →
        ∀ (V : ℕ → Submodule ℝ H) (δ : ℕ → ℝ),
          Monotone V → (∀ n, Module.Finite ℝ (V n)) →
          (∀ n, Module.finrank ℝ (V n) ≤ 2 ^ n) →
          (∀ n, 0 ≤ δ n) →
          (∀ n x, x ∈ X → Metric.infDist x (V n : Set H) ≤ δ n) →
          Summable (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) * (1 - p / 2)) * δ n ^ p) →
          ∃ b : HilbertBasis ℕ ℝ H, ∀ x ∈ X, Summable (fun i => ‖b.repr x i‖ ^ p) := by
  sorry

end OMA.S_mo_498547
