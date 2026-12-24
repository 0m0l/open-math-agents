import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
Source: https://mathoverflow.net/questions/302882
Credit: @Kay0k1

MathOverflow 302882 asks for two-sided Gaussian bounds for the Dirichlet heat
kernel of a regular domain, of the kind Davies proves in Euclidean space, in
the setting of domains with boundary inside a Riemannian manifold.

Conventions. The manifold is the real line with its flat metric and the
domain is the half-line of positive reals, the model case of a regular domain
with boundary: every smooth boundary point of a domain in a manifold looks
like it after flattening. The Laplacian is the second derivative, so the heat
equation is d/dt u = d^2/dx^2 u and the free heat kernel is
gauss t (x - y) = (4 pi t)^(-1/2) exp(-(x - y)^2 / (4 t)). The Dirichlet heat
kernel of the half-line is given by reflection in the boundary point,
dirichletKernel t x y = gauss t (x - y) - gauss t (x + y). The distance from
x to the boundary is x itself.

Content.
1. The kernel satisfies the Dirichlet condition: it vanishes when x = 0.
2. It is symmetric in x and y.
3. It solves the heat equation in (t, x) for every t > 0, with derivatives
   taken in the sense of Mathlib deriv (the proof establishes them through
   HasDerivAt, so no junk values are involved).
4. Exact two-sided Gaussian bound with boundary factor: for t, x, y > 0,
   dirichletKernel t x y = gauss t (x - y) * (1 - exp(-x y / t)), and
   (1 - exp(-1)) * min(1, x y / t) * gauss t (x - y)
     <= dirichletKernel t x y <= min(1, x y / t) * gauss t (x - y).
   So the Dirichlet kernel is comparable, with explicit absolute constants,
   to the free Gaussian times min(1, d(x) d(y) / t), where d is the distance
   to the boundary. This is the shape of the bounds known for regular
   (C^{1,1}) domains in Euclidean space and on manifolds, here with the same
   Gaussian exponent on both sides.

Scope. Only the flat one-dimensional half-space model is formalized; the
general statement for regular domains of complete Riemannian manifolds, which
is what the question asks a reference for, requires heat kernels on manifolds
and is not available in Mathlib. The initial condition (convergence to the
delta measure as t tends to 0) is not part of the statement.
-/

namespace OMA.S_mo_302882



/-- Free heat kernel of the Laplacian on the real line, as a function of the displacement. -/
noncomputable def gauss (t z : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(z ^ 2) / (4 * t))

/-- Dirichlet heat kernel of the half-line, by reflection in the boundary point. -/
noncomputable def dirichletKernel (t x y : ℝ) : ℝ :=
  gauss t (x - y) - gauss t (x + y)

theorem main :
    (∀ t y : ℝ, dirichletKernel t 0 y = 0) ∧
    (∀ t x y : ℝ, dirichletKernel t x y = dirichletKernel t y x) ∧
    (∀ t x y : ℝ, 0 < t →
      deriv (fun s => dirichletKernel s x y) t
        = deriv (deriv (fun v => dirichletKernel t v y)) x) ∧
    (∀ t x y : ℝ, 0 < t → 0 < x → 0 < y →
      dirichletKernel t x y = gauss t (x - y) * (1 - Real.exp (-(x * y) / t)) ∧
      (1 - Real.exp (-1)) * min 1 (x * y / t) * gauss t (x - y) ≤ dirichletKernel t x y ∧
      dirichletKernel t x y ≤ min 1 (x * y / t) * gauss t (x - y)) := by
  sorry

end OMA.S_mo_302882
