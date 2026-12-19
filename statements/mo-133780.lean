import Mathlib

/-!
# Marginal of a diagonal Gaussian restricted to a half space
Source: https://mathoverflow.net/questions/133780
The asker integrates the n-variate centered Gaussian density with diagonal covariance
diag(v_1, ..., v_n) over all coordinates except the i-th, restricted to the half space alpha . x > 0
(Heaviside factor), and asks for an analytic expression (error functions?).
Here the density (2 pi)^(-n/2) |Sigma|^(-1/2) exp(-x^T Sigma^{-1} x / 2) is the product of the
one-dimensional pdfs `gaussianPDFReal 0 (v j)`, the integral is Lebesgue integration over the
other coordinates y = (x_j)_{j != i}, and x_i = t is fixed.
Claim: the value is  phi_i(t) * P(N(0, s^2) > -alpha_i t),  where s^2 = sum_{j != i} alpha_j^2 v_j,
i.e. the marginal density of x_i times a normal cumulative distribution (error-function) factor;
for s^2 > 0 this is phi_i(t) * Phi(alpha_i t / s).  (When all alpha_j, j != i, vanish, N(0,0)
is a point mass at 0 and the formula degenerates to the indicator, still correct.)
-/

namespace OMA.S_mo_133780

theorem main : ∀ (n : ℕ) (i : Fin n) (v : Fin n → NNReal), (∀ j, v j ≠ 0) →
    ∀ (α : Fin n → ℝ) (t : ℝ),
    ∫ y : {j : Fin n // j ≠ i} → ℝ,
      (∏ j : Fin n, ProbabilityTheory.gaussianPDFReal 0 (v j)
          (if h : j = i then t else y ⟨j, h⟩)) *
        (if 0 < ∑ j : Fin n, α j * (if h : j = i then t else y ⟨j, h⟩) then (1 : ℝ) else 0)
    = ProbabilityTheory.gaussianPDFReal 0 (v i) t *
      (ProbabilityTheory.gaussianReal 0
        (Real.toNNReal (∑ j ∈ Finset.univ.erase i, α j ^ 2 * (v j : ℝ)))).real
          (Set.Ioi (-(α i * t))) := by
  sorry

end OMA.S_mo_133780
