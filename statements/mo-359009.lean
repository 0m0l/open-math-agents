import Mathlib

/-!
# Euler class and the real homological class of the fiber in an orientable sphere bundle
Source: https://mathoverflow.net/questions/359009

Homological formulation of the given Gysin segment, with connected base
(`H⁰(B;ℝ) = ℝ`). Here `H` and `K` stand for the degree-k real homology of
E and B, `p` for pushforward, and `fiber` for the included oriented fiber
class. Via real universal coefficients, pullback is `p.dualMap` and fiber
integration is evaluation at `fiber`. `X` stands for degree-(k+1) cohomology
of B and `psi 1` is the Euler class.
-/

namespace OMA.S_mo_359009

theorem main : ∀ (H K X : Type*) [AddCommGroup H] [Module ℝ H]
    [AddCommGroup K] [Module ℝ K] [AddCommGroup X] [Module ℝ X]
    (p : H →ₗ[ℝ] K) (fiber : H) (psi : ℝ →ₗ[ℝ] X),
    Function.Exact p.dualMap ((Module.Dual.eval ℝ H) fiber) →
    Function.Exact ((Module.Dual.eval ℝ H) fiber) psi →
    (fiber = 0 ↔ Function.Surjective p.dualMap) ∧
    (Function.Surjective p.dualMap ↔ psi 1 ≠ 0) ∧
    (fiber = 0 ↔ Function.Injective p) := by
  sorry

end OMA.S_mo_359009
