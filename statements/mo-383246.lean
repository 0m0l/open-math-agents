import Mathlib

/-!
# Renormalized area of the hemisphere minimal surface in hyperbolic 3-space (Ryu-Takayanagi, circle)
Source: https://mathoverflow.net/questions/383246
The asker works in the upper half-space model of H^3 (metric (dx^2+dy^2+dz^2)/z^2, boundary defining
function b = z) and asks how the finite term of the area expansion
  Area(Sigma cap {b > eps}) = Length(gamma)/eps + A(Sigma) + O(eps)
is defined. We compute it in the basic case: gamma the circle of Euclidean radius R in the boundary plane,
Sigma the totally geodesic hemisphere z = sqrt(R^2 - x^2 - y^2) over it (the area minimizing surface).
The hyperbolic area element of a graph z = h(x,y) is sqrt(1 + h_x^2 + h_y^2) / h^2 dx dy.
Claim: Area(Sigma cap {z > eps}) = 2 pi R / eps - 2 pi exactly for 0 < eps < R, so Length(gamma) = 2 pi R
and the renormalized area is A(Sigma) = -2 pi, independent of R, with no O(eps) remainder.
-/

namespace OMA.S_mo_383246

/-- The height function of the hemisphere of radius `R`. -/
noncomputable def hemi (R x y : ℝ) : ℝ := Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)

/-- Hyperbolic area density of the graph `z = hemi R x y` in the upper half-space model. -/
noncomputable def areaDensity (R x y : ℝ) : ℝ :=
  Real.sqrt (1 + (deriv (fun s => hemi R s y) x) ^ 2 + (deriv (fun s => hemi R x s) y) ^ 2)
    / (hemi R x y) ^ 2

theorem main : ∀ R ε : ℝ, 0 < R → 0 < ε → ε < R →
    ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 - ε ^ 2}, areaDensity R p.1 p.2
      = 2 * Real.pi * R / ε + (-(2 * Real.pi)) := by
  sorry

end OMA.S_mo_383246
