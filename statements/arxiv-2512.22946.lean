import Mathlib

/-!
# The complex geometric optics solution is harmonic

Source: Yuhan Li, Hongyu Liu, Catharine W. K. Lo, Determining habitat anomalies in
cross-diffusion predator-prey chemotaxis models, Lemma lem:tp_wCGOlem and the first line
of its proof (Section on corner scattering),
https://arxiv.org/abs/2512.22946
Credit: @pankajarm

What is stated: for unit vectors xi and xi_perp in R^n with xi . xi_perp = 0, any real tau
and any point x_c, the complex geometric optics function
w(x) = exp(tau (xi + i xi_perp) . (x - x_c))
satisfies the Laplace equation Delta w = 0 on all of R^n (the paper: due to the
orthogonality of xi and xi_perp, the function w satisfies Delta w = 0 in R^n).
Reading choices: R^n is EuclideanSpace R (Fin n); the complex dot product
(xi + i xi_perp) . (x - x_c) is written as xi . (x - x_c) + i xi_perp . (x - x_c);
Delta is the Mathlib Laplacian of a complex valued function on R^n (trace of the
second derivative). The asymptotic integral estimates in the same lemma are not
part of this statement.
-/

namespace OMA.S_arxiv_2512_22946

theorem main : ∀ (n : ℕ) (τ : ℝ) (ξ ξperp xc : EuclideanSpace ℝ (Fin n)),
    ‖ξ‖ = 1 → ‖ξperp‖ = 1 → inner ℝ ξ ξperp = 0 →
    ∀ x : EuclideanSpace ℝ (Fin n),
      Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin n) =>
        Complex.exp ((τ : ℂ) * (((inner ℝ ξ (y - xc) : ℝ) : ℂ) +
          Complex.I * ((inner ℝ ξperp (y - xc) : ℝ) : ℂ)))) x = 0 := by
  sorry

end OMA.S_arxiv_2512_22946
