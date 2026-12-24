import Mathlib

/-!
# Algebraic identities for the incompressible Lagrangian deformation

Fei Jiang, Song Jiang, and Youyi Zhao, *On Inhibition of Rayleigh–Taylor
Instability by Horizontal Magnetic Field in an Inviscid MHD Fluid with
Velocity Damping*, equations (2.8) and (2.15).
https://arxiv.org/abs/2105.06472

Let a, b, c, d be the entries of the displacement gradient, with rows
indexed by component and columns by differentiation direction. Under
the unit-Jacobian constraint (1.27), the inverse-transpose perturbation
is linear in the gradient, and the divergence equals its negative determinant.
-/

namespace OMA.S_arxiv_2105_06472

theorem main : ∀ a b c d : ℝ,
    let deformation : Matrix (Fin 2) (Fin 2) ℝ := !![1 + a, b; c, 1 + d]
    deformation.det = 1 →
    (deformation⁻¹).transpose - 1 = !![d, -c; -b, a] ∧ a + d = c * b - a * d := by
  sorry

end OMA.S_arxiv_2105_06472
