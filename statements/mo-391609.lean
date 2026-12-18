import Mathlib

/-!
# Harmonic functions for the degenerate operator (1-|x|^2) Δ - c x·∇ near the boundary of the ball
Source: https://mathoverflow.net/questions/391609
The asker considers L f = (1-|x|^2) Δf - c (x, ∇f) on the closed unit ball of R^d, a boundary point z and
U = E ∩ B(z, r), and asks whether a (nontrivial) L-harmonic function h on U with Dirichlet condition
h = 0 on B(z,r) ∩ ∂E exists at all.
Claim formalized: for every dimension d ≥ 1, every 0 < c < 2, every boundary point z and every r in (0,1)
there is a function h, continuous on U, C^2 on the interior part of U, with L h = 0 there, h = 0 on the
boundary cap, and h not identically zero (indeed h > 0 inside).  The partial derivatives are
the honest elementary ones (directional derivatives along coordinate lines); the second derivative is the
coordinate Laplacian.  The function is explicit: h(x) = ∫_{|x|^2}^1 t^{-d/2} (1-t)^{-c/2} dt.
-/

namespace OMA.S_mo_391609

open Metric

/-- partial derivative of `h` in the coordinate direction `i`. -/
noncomputable def pd {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun u : ℝ => h (x + u • EuclideanSpace.single i (1 : ℝ))) 0

/-- the coordinate Laplacian, sum of second partial derivatives. -/
noncomputable def lap {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, deriv (fun t : ℝ => pd h i (x + t • EuclideanSpace.single i (1 : ℝ))) 0

theorem main : ∀ (d : ℕ) (c : ℝ), 0 < d → 0 < c → c < 2 →
    ∀ (z : EuclideanSpace ℝ (Fin d)), ‖z‖ = 1 → ∀ r : ℝ, 0 < r → r < 1 →
    ∃ h : EuclideanSpace ℝ (Fin d) → ℝ,
      ContinuousOn h (closedBall 0 1 ∩ ball z r) ∧
      (∀ x, ‖x‖ = 1 → x ∈ ball z r → h x = 0) ∧
      ContDiffOn ℝ 2 h (ball 0 1 ∩ ball z r) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ ball z r,
        (1 - ‖x‖ ^ 2) * lap h x - c * ∑ i, x i * pd h i x = 0) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ ball z r, 0 < h x) := by
  sorry

end OMA.S_mo_391609
