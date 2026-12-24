import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Sharp Sobolev growth of normalized Laplace eigenfunctions
Source: https://mathoverflow.net/questions/4266
Compare the bootstrap suggestion at https://mathoverflow.net/a/4304.

For the usual H^s norm, s≥0, on a smooth bounded domain, use the
Dirichlet or Neumann elliptic estimates. Put u(t)=log ‖f‖_(H^t),
R=log(1+λ)/2. We prove |u(s)-sR| bounded independently of λ, i.e.
two-sided comparability with (1+λ)^(s/2). At s=1 with the usual
energy norm the norm squared, not the norm, is 1+λ.

Here are the input inequalities in logarithmic form. Choose any
integer n>0 with s≤2n. For k<2n the two-derivative estimate
‖f‖_(2k+2) ≤ C(‖Δf‖_(2k)+‖f‖₀) and the boundedness of 1-Δ in
the reverse direction give the increment bound with a single A
(the maximum over finitely many orders). The last two hypotheses
are ordinary Sobolev interpolation at s between 0 and 2n, and at
2n between s and 4n, with log constant C, denominators cleared.
This second use of interpolation supplies the lower estimate.

The elliptic inputs matter: this is not a two-derivative regularity
assertion for arbitrary rough domains or the ∂-bar Neumann problem.
In the spectral scale of any nonnegative self-adjoint realization
the equality follows directly by applying the weight to the eigenvalue.
-/

open Real
namespace OMA.S_mo_4266

theorem main : ∀ (u : ℝ → ℝ) (s R A C : ℝ) (n : ℕ),
    0 < (n:ℝ) → 0 ≤ s → s ≤ 2*n → 0 ≤ A → 0 ≤ C → u 0 = 0 →
    (∀ k : ℕ, k < 2*n →
      |u (2*((k:ℝ)+1)) - u (2*k) - 2*R| ≤ A) →
    2*n * u s ≤ s * u (2*n) + 2*n*C →
    (4*n-s)*u (2*n) ≤ 2*n*u s + (2*n-s)*u (4*n) + (4*n-s)*C →
    |u s - s*R| ≤ 4*n*A + 2*C := by
  sorry

end OMA.S_mo_4266
