import Mathlib

/-!
# Which matrix-valued functions are Hessians of C^2 functions
Source: https://mathoverflow.net/questions/371988
The asker wants a characterization of the maps `Φ : ℝⁿ → ℝ^{n×n}` that are the Hessian `∇² f` of a twice
continuously differentiable function `f`. A matrix `Φ x` is encoded as the bilinear form
`(u, v) ↦ uᵀ (Φ x) v`, i.e. as an element of `E →L[ℝ] E →L[ℝ] ℝ` with `E = ℝⁿ`, and the Hessian of `f` at
`x` is `fderiv ℝ (fderiv ℝ f) x`.

Claim (for `Φ` of class C¹): `Φ` is the Hessian of some C² function `f` if and only if `Φ x` is a
symmetric matrix for every `x` and the derivative tensor `(u, v, w) ↦ D Φ(x) u v w` is symmetric under
exchanging `u` and `v` (the integrability condition `∂ₖ Φᵢⱼ = ∂ᵢ Φₖⱼ`, which together with the symmetry of
`Φ` says that `DΦ` is totally symmetric).
-/

namespace OMA.S_mo_371988

theorem main : ∀ (n : ℕ) (Φ : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ),
    ContDiff ℝ 1 Φ →
    ((∃ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 2 f ∧ ∀ x, fderiv ℝ (fderiv ℝ f) x = Φ x) ↔
      ((∀ x u v, Φ x u v = Φ x v u) ∧
        ∀ x u v w, fderiv ℝ Φ x u v w = fderiv ℝ Φ x v u w)) := by
  sorry

end OMA.S_mo_371988
