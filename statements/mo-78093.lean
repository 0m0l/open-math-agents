import Mathlib

/-!
# Regarding Discrete Eigenvalues

Source: https://mathoverflow.net/questions/78093
Asker: Vamsi
Credit: @evnsnclr

The question asks whether the weighted Laplace equation on the whole complex plane
has the same eigenvalues as the Laplacian on the round complex projective line.

The displayed equation fixes the metric normalization: in the finite chart the
metric is the Euclidean metric times the factor `(1 + |z|²)⁻²`. We use the sign
convention in which the Euclidean Laplacian is the sum of the two second partial
derivatives. We compare complex eigenvalues with complex-valued eigenfunctions,
using the question's unrestricted comparison of eigenvalues.

Vamsi clarifies in the comment on answer 78107 that planar eigenfunctions
are smooth solutions of the differential equation, with no square integrability
required. As usual an eigenfunction must be nonzero. The sphere in the question
is represented by the projective charts `[1:z]` and `[w:1]`. Their transition is
`w = z⁻¹` away from zero. The metric has the same coordinate formula in the
second chart, and a spherical eigenfunction satisfies the equation there
including at `w = 0`, the point at infinity in the first chart. Nonzeroness can
be tested in the first chart since it is dense and the function is continuous.

Not stated here: The final question about when one can forget infinity in
general leaves the class of operators and domains unspecified.

Numerical controls used centered second differences with step `10⁻³` at
`0`, `1`, and `1 + 2i`. The constant mode at `λ = 0` and the chart
representatives `±(1 - |z|²)/(1 + |z|²)` at `λ = -8` matched the displayed
right-hand side to absolute error at most `8.1 × 10⁻⁶`. The latter
representatives agreed under inversion at both nonzero sample points to
within `2 × 10⁻¹⁶`. For `λ = 1`, the planar radial series in
`s = |z|²/(1 + |z|²)` with coefficients `(binom(2n,n)/4ⁿ)²`, truncated after
degree 800, matched the right-hand side to within `4.4 × 10⁻⁷`.
Exact rational arithmetic also matched the radial equation coefficient
recurrence at degrees 0 through 800.
For `λ = i`, the radial series with `a₀ = 1` and
`aₙ₊₁ = (n(n + 1) + λ/4)aₙ/(n + 1)²`, truncated at degree 800, matched
the right-hand side at the same points to within `5.1 × 10⁻⁷`.
-/

namespace OMA.S_mo_78093

open InnerProductSpace Laplacian

/-- The local eigenvalue equation in either projective chart. -/
def SolvesChartEquation (eigenvalue : ℂ) (f : ℂ → ℂ) : Prop :=
  ContDiff ℝ ⊤ f ∧
    ∀ z : ℂ, (Δ f) z = ((1 / (1 + Complex.normSq z) ^ 2 : ℝ) : ℂ) * (eigenvalue * f z)

/-- Eigenvalues on the affine chart with unrestricted smooth eigenfunctions. -/
def planeEigenvalues : Set ℂ :=
  {eigenvalue | ∃ f : ℂ → ℂ, SolvesChartEquation eigenvalue f ∧ ∃ z : ℂ, f z ≠ 0}

/-- Eigenvalues of the normalized round metric, expressed in the two charts. -/
def sphereEigenvalues : Set ℂ :=
  {eigenvalue | ∃ f g : ℂ → ℂ,
    SolvesChartEquation eigenvalue f ∧ SolvesChartEquation eigenvalue g ∧
      (∀ z : ℂ, z ≠ 0 → f z = g z⁻¹) ∧ ∃ z : ℂ, f z ≠ 0}

theorem main : planeEigenvalues = sphereEigenvalues := by
  sorry

end OMA.S_mo_78093
