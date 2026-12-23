import Mathlib

/-!
# The tangent variety of the Gauss-image curve lies in the Plucker quadric
Source: https://mathoverflow.net/questions/444650
Let `C'` be a curve in `P^3` parametrized by a vector of polynomials `gamma = (g0,g1,g2,g3)`.
Its Gauss map sends `t` to the tangent line `gamma(t) ∧ gamma'(t)`, with Plucker coordinates
`p_ij = g_i g_j' - g_j g_i'`, a curve `C` in `P^5`.  The tangent line of `C` at `p(t)` is spanned by
`p(t)` and `p'(t)` (derivative taken coordinatewise).  The Plucker quadric `Q^4` is
`p01 p23 - p02 p13 + p03 p12 = 0`.  The claim answers the asker's request for a purely algebraic
proof: every point `x p(t) + y p'(t)` of every tangent line of `C` lies on `Q^4`.
-/

open Polynomial

namespace OMA.S_mo_444650

/-- Plucker coordinates of the tangent line `gamma ∧ gamma'`. -/
noncomputable def pl (g : Fin 4 → ℂ[X]) (i j : Fin 4) : ℂ[X] :=
  g i * derivative (g j) - g j * derivative (g i)

/-- The Plucker quadric. -/
def plq (v : Fin 4 → Fin 4 → ℂ) : ℂ :=
  v 0 1 * v 2 3 - v 0 2 * v 1 3 + v 0 3 * v 1 2

theorem main : ∀ (g : Fin 4 → ℂ[X]) (t x y : ℂ),
    plq (fun i j => x * (pl g i j).eval t + y * (derivative (pl g i j)).eval t) = 0 := by
  sorry

end OMA.S_mo_444650
