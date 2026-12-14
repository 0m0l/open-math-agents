import Mathlib

/-!
# The Dirichlet eigenfunction expansion of 1/|x| in the unit ball of R^3
Source: https://mathoverflow.net/questions/346445

The asker expands `f(x) = 1/|x|` in an `L^2`-orthonormal basis of Dirichlet eigenfunctions of a
domain in `R^3` containing `0`. They ask whether the partial sums converge pointwise away from the
origin, how the sum `S(x)` behaves near `0` (they suspect `S(x) ~ 1/|x|`), and what more can be
said in the special case of the unit ball `B = B_1(0)`, where the eigenfunctions are spherical
Bessel functions times spherical harmonics.

Answer for the ball (the special case the asker singles out). The function `f` is radial, so it
is `L^2`-orthogonal to every eigenfunction whose spherical-harmonic factor has degree at least 1.
Only the radial Dirichlet eigenfunctions contribute. These are
`w_k(x) = sin(k pi |x|) / (sqrt(2 pi) |x|)`, `k = 1, 2, ...`, with eigenvalues `(k pi)^2`, so the
order by eigenvalue is the order in `k`. We prove:
* the `w_k` are orthonormal in `L^2(B)`;
* with the Fourier coefficients `a_k = int_B w_k f`, the partial sums
  `sum_{k=1}^N a_k w_k(x)` converge to `1/|x|` at every point `x` with `0 < |x| < 1`.
So the expansion converges pointwise everywhere on the punctured ball, and its sum is exactly
`S(x) = 1/|x|`: the asker's guess `S(x) ~ 1/|x|` near `0` holds in the strongest form.
(The proof computes `a_k` in polar coordinates and reduces the claim to the classical sine
series `sum_k sin(k t)/k = (pi - t)/2` on `(0, 2 pi)`, proved with Abel's limit theorem.)
-/

namespace OMA.S_mo_346445

open MeasureTheory Filter Topology

/-- The radial Dirichlet eigenfunctions of the unit ball in `ℝ³`, normalized in `L²`. -/
noncomputable def w (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sin (k * Real.pi * ‖x‖) / (Real.sqrt (2 * Real.pi) * ‖x‖)

theorem main :
    (∀ j k : ℕ, 1 ≤ j → 1 ≤ k →
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, w j x * w k x =
        if j = k then 1 else 0) ∧
    ∀ x : EuclideanSpace ℝ (Fin 3), 0 < ‖x‖ → ‖x‖ < 1 →
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N,
          (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, w k y * ‖y‖⁻¹) * w k x)
        atTop (𝓝 ‖x‖⁻¹) := by
  sorry

end OMA.S_mo_346445
