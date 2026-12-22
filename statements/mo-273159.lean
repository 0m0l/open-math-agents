import Mathlib

/-!
# Gromov's index bound for the distance function on a holomorphic submanifold
Source: https://mathoverflow.net/questions/273159

Gromov's sketch of the Lefschetz hyperplane theorem for a Stein manifold `V` in `ℂⁿ` claims:
at a critical point `x` of the squared distance `d` to a point `p`, restricted to a complex
`m`-dimensional submanifold, the Morse index of `d` is at most `m`.  The asker doubts that a
maximum principle can give this (it should not distinguish minima from maxima).

We state the claim in a holomorphic local parametrization `g : U → ℂⁿ` of `V` (`U ⊆ ℂᵐ` open):
`f z = ‖g z - p‖²` is the squared distance to `p`.  Let `N` be a real subspace of `ℂᵐ` on which
the second derivative of `f` at `z₀` along lines is negative definite (`N` is contained in the
negative eigenspace of the Hessian, whose dimension is the index).  Then `dim_ℝ N ≤ m`.
The hypothesis that `z₀` is a critical point is part of Gromov's setting (it is not needed).
The reason is that the sum of the second derivatives in directions `v` and `i v` is
`4 ‖Dg v‖² ≥ 0`: the function is plurisubharmonic, so it has no local maximum on a complex
curve, but the argument is not symmetric between minima and maxima.
-/

namespace OMA.S_mo_273159

theorem main : ∀ (m n : ℕ) (U : Set (EuclideanSpace ℂ (Fin m))), IsOpen U →
    ∀ (g : EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin n)), DifferentiableOn ℂ g U →
    ∀ (p : EuclideanSpace ℂ (Fin n)) (z₀ : EuclideanSpace ℂ (Fin m)), z₀ ∈ U →
    fderiv ℝ (fun z => ‖g z - p‖ ^ 2) z₀ = 0 →
    ∀ (N : Submodule ℝ (EuclideanSpace ℂ (Fin m))),
      (∀ v ∈ N, v ≠ 0 →
        deriv (fun s : ℝ => deriv (fun t : ℝ => ‖g (z₀ + t • v) - p‖ ^ 2) s) 0 < 0) →
      Module.finrank ℝ N ≤ m := by
  sorry

end OMA.S_mo_273159
