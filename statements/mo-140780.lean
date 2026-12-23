import Mathlib

/-!
# Thom-Boardman strata of the D4 (umbilic) catastrophe map
Source: https://mathoverflow.net/questions/140780

The germ f(x,y;a,b,c) = x^2 y + y^3 + a(x^2+y^2) + b x + c y has critical manifold
M = {f_x = 0, f_y = 0} in R^5, with f_x = 2xy + 2ax + b and f_y = x^2 + 3y^2 + 2ay + c.
M is the graph over (x,y,a), i.e. b = -2x(y+a), c = -(x^2+3y^2+2ay). The Thom-Boardman
strata of the question are those of the catastrophe map pi : M -> R^3, (x,y,a) -> (a,b,c).
We prove, for the derivative of pi at every point p of R^3, that the kernel has dimension at
most 2; the corank 2 locus (Sigma^2) is exactly the origin (so the origin has symbol
Sigma^{2,0}, not a longer symbol); and the critical locus (kernel of positive dimension, the
asker's Hessian determinant locus 12y^2 + 16ay + 4a^2 - 4x^2 = 0) is exactly the cone
(y+a)(3y+a) = x^2.
-/

namespace OMA.S_mo_140780

/-- The catastrophe map (x,y,a) -> (a,b,c) on the critical manifold of the D4 unfolding. -/
noncomputable def cat (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 2, -2 * v 0 * (v 1 + v 2), -(v 0 ^ 2 + 3 * v 1 ^ 2 + 2 * v 1 * v 2)]

/-- Dimension of the kernel of the derivative of `cat` at `p`. -/
noncomputable def kerDim (p : Fin 3 → ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (fderiv ℝ cat p : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)))

theorem main : ∀ p : Fin 3 → ℝ, kerDim p ≤ 2 ∧ (kerDim p = 2 ↔ p = 0) ∧
    (1 ≤ kerDim p ↔ (p 1 + p 2) * (3 * p 1 + p 2) = p 0 ^ 2) := by
  sorry

end OMA.S_mo_140780
