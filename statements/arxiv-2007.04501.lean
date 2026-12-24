import Mathlib

/-!
# Non-uniform dependence on initial data for the Camassa-Holm equation in the critical Besov space

Jinlu Li, Xing Wu, Yanghai Yu, Weipeng Zhu, *Non-uniform dependence on initial data for the
Camassa-Holm equation in the critical Besov space*, Lemma le4 (Section 2), the explicit
pointwise computation in its proof of estimate (y4).
https://arxiv.org/abs/2007.04501

Credit: @pankajarm

What is stated: with the high frequency function f_n = 2^(-3n/2) phi(x) sin(17/12 2^n x) and
the low frequency function h_n = 12/17 2^(-n/2) phi(x) of Lemma le4, the paper computes
2^(3n/2) h_n^2 d/dx f_n = 12/17 phi^3 cos(17/12 2^n x)
  + (12/17)^2 2^(-n) phi^2 phi' sin(17/12 2^n x),
the expression whose L^2 norm is then bounded below. We state this identity at every
point x where phi is differentiable, for every natural number n.
Reading choices: in the paper phi is a fixed real Schwartz function with compactly
supported Fourier transform; the identity only uses differentiability of phi at x, so phi is
an arbitrary real function differentiable at x. Powers 2^(r) with real exponent are
Real.rpow.
-/

namespace OMA.S_arxiv_2007_04501

/-- The high frequency function f_n of Lemma le4. -/
noncomputable def f (φ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(3 / 2 : ℝ) * n) * φ x * Real.sin (17 / 12 * 2 ^ n * x)

/-- The low frequency function h_n of Lemma le4. -/
noncomputable def h (φ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  12 / 17 * (2 : ℝ) ^ (-(n : ℝ) / 2) * φ x

theorem main : ∀ (φ : ℝ → ℝ) (n : ℕ) (x : ℝ), DifferentiableAt ℝ φ x →
    (2 : ℝ) ^ ((3 / 2 : ℝ) * n) * (h φ n x ^ 2 * deriv (f φ n) x) =
      12 / 17 * φ x ^ 3 * Real.cos (17 / 12 * 2 ^ n * x) +
        (12 / 17) ^ 2 * (2 : ℝ) ^ (-(n : ℝ)) * φ x ^ 2 * deriv φ x *
          Real.sin (17 / 12 * 2 ^ n * x) := by
  sorry

end OMA.S_arxiv_2007_04501
