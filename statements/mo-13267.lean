import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Source: https://mathoverflow.net/questions/13267
Credit: @Kay0k1

For the additive real Lie group made discrete, compute first cohomology
with trivial action. We use the inhomogeneous bar description: cocycles
are additive maps and every coboundary is zero. Integral H1 (cohomological
degree one) vanishes by divisibility. Real H1 has cardinality two to the
continuum, by free choice of values on a rational basis. In particular
its size exceeds the continuum in every model, with no continuum
hypothesis required. These are uniform computations, not a claim of
independence of nonvanishing for other groups or higher degrees.
-/

namespace OMA.S_mo_13267


open Cardinal

theorem main :
    (∀ f : ℝ →+ ℤ, f = 0) ∧
    #(ℝ →+ ℝ) = 2 ^ 𝔠 ∧ 𝔠 < #(ℝ →+ ℝ) := by
  sorry

end OMA.S_mo_13267
