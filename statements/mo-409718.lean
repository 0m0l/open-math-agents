import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite-rank affine approximation inside a Wasserstein subset

Source: https://mathoverflow.net/questions/409718
Credit: @kent234535

We use the countable pointed star metric. Its points are a basepoint and
leaves indexed by natural numbers. The basepoint-to-leaf distance is one
and the distance between distinct leaves is two. A real Lipschitz function
vanishing at the basepoint has Lipschitz norm equal to the supremum norm of
its values on the leaves. Consequently the closed span of the leaf
evaluations in the Lipschitz dual is isometric to real ℓ¹, by the finite
sign tests and completion. In these coordinates a probability measure is
represented by its nonnegative leaf masses, with their sum at most one;
the remaining mass is at the basepoint. All probability measures have
finite first moment because the star metric is bounded.
-/

namespace OMA.S_mo_409718

open Filter
open scoped Topology

abbrev StarFree := lp (fun _ : ℕ => ℝ) 1

def starWasserstein : Set StarFree :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑' i, x i) ≤ 1}

theorem main :
    ∃ K : Set StarFree, K ⊆ starWasserstein ∧
      (∃ T : ℕ → StarFree →L[ℝ] StarFree,
        (∀ n, FiniteDimensional ℝ (LinearMap.range (T n).toLinearMap)) ∧
        (∀ n, ‖T n‖ ≤ 1) ∧
        (∀ x : StarFree, Tendsto (fun n => T n x) atTop (𝓝 x))) ∧
      ¬ ∃ A : ℕ → StarFree →ᵃ[ℝ] StarFree,
        (∀ n, FiniteDimensional ℝ (LinearMap.range (A n).linear)) ∧
        (∀ n, Set.MapsTo (A n) K K) ∧
        (∀ x ∈ K, Tendsto (fun n => A n x) atTop (𝓝 x)) := by
  sorry

end OMA.S_mo_409718
