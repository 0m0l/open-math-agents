import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Determinant

/-!
# The Jacobian 1-cocycle of diffeomorphisms on `ℝ^n`

Source: https://mathoverflow.net/questions/487281 (question body).
The question recalls that for a manifold `M` with volume form `ω`, the map sending a
diffeomorphism `α` to the Jacobian `J(α) = jac_ω(α⁻¹)` is a 1-cocycle for the action
`(α · f)(x) = f(α⁻¹ x)` of `Diff(M)` on `C^∞(M)^×`, by the chain rule, and asks about the
group cohomology `H^*(Diff(M), C^∞(M)^×)`.

Conventions: We state the 1-cocycle identity on `ℝ^n` (`Fin n → ℝ` with standard volume)
for bijections `α, β : Equiv.Perm (Fin n → ℝ)` whose inverses are differentiable
(`Differentiable ℝ`). The Jacobian at `x` is
`J α x = LinearMap.det (fderiv ℝ α.symm x).toLinearMap`.
The cocycle identity is `J (α * β) x = J α x * J β (α.symm x)` together with `J 1 x = 1`.

Credit: @yhay81

Not stated: compact oriented manifolds with general volume forms, non-vanishing of `J`, and
the question's open query computing `H^*(Diff(M), C^∞(M)^×)`.
-/

namespace OMA.S_mo_487281

theorem main :
    ∀ (n : ℕ) (α β : Equiv.Perm (Fin n → ℝ)),
      Differentiable ℝ α.symm → Differentiable ℝ β.symm →
      (∀ x : Fin n → ℝ,
        LinearMap.det (fderiv ℝ (α * β).symm x).toLinearMap =
          LinearMap.det (fderiv ℝ α.symm x).toLinearMap *
          LinearMap.det (fderiv ℝ β.symm (α.symm x)).toLinearMap) ∧
      (∀ x : Fin n → ℝ,
        LinearMap.det (fderiv ℝ (1 : Equiv.Perm (Fin n → ℝ)).symm x).toLinearMap = 1) := by
  sorry

end OMA.S_mo_487281
