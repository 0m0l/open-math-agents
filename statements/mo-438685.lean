import Mathlib.Data.Real.Basic

/-!
# Free edges and multiplier elimination for the pillow system
Source: https://mathoverflow.net/questions/438685

Answer the questions on natural boundary data and eliminating the
multipliers for smooth extremals. This is a necessary test, not an
existence claim. Write e=r_x, f=r_y, n=e×f, c=e·f, d=1-c²=|n|²,
a=n·e_x, b=n·f_y. The system in the question is
n+(l e)_x+(m f)_y=0. Since e,f are unit and e_y=f_x, the mixed
derivative is perpendicular to both. Dotting the system with e,f,n
thus gives the three scalar equations used below.

On a free edge, w=0 removes the volume boundary term. Arbitrary
horizontal variations give the two zero-traction conditions below,
with (p,q) the outward conormal. At an oblique regular edge these
force vertical tangency of the surface, even without a sign condition
on the multipliers.

For the interior, solve the two tangent equations simultaneously.
Eliminate m by the normal equation and differentiate that equation
in y (dy,ay,byy denote derivatives of d,a,b). Where d,a,b are
nonzero this leaves l_x=P l+Q, l_y=R l+S with explicit coefficients
depending only on surface jets. Differentiate and equate mixed
partials. If P_y-R_x is nonzero this reconstructs l from the surface
alone, so substitute it and m=(-d-a l)/b back into the system.
In the flat-connection case one gets a separate compatibility test.
All calculations are pointwise on the indicated jets. No division
by a or b is needed in the boundary test.
-/

namespace OMA.S_mo_438685

noncomputable def P (a b c d cx cy : ℝ) := (b*c*cx + a*cy)/(d*b)
noncomputable def Q (b cy : ℝ) := cy/b
noncomputable def R (a b c d cx cy ay byy : ℝ) :=
  (b*(b*cx - d*ay) + a*(d*byy + b*c*cy))/(d*a*b)
noncomputable def S (a b c d dy cy byy : ℝ) := (d*byy + b*c*cy - b*dy)/(a*b)

theorem main :
    (∀ p q ux vx uy vy l m a b d : ℝ, p ≠ 0 → q ≠ 0 → 0 < d →
      p*l*ux + q*m*uy = 0 → p*l*vx + q*m*vy = 0 →
      d + a*l + b*m = 0 → ux*vy-uy*vx = 0) ∧
    (∀ l m lx ly my a b c d cx cy dy ay byy : ℝ, a ≠ 0 → b ≠ 0 → 0 < d →
      lx + c*my + cy*m = 0 → my + c*lx + cx*l = 0 →
      d + a*l + b*m = 0 → d = 1-c^2 →
      dy + ay*l + a*ly + byy*m + b*my = 0 →
      m = (-d-a*l)/b ∧ lx = P a b c d cx cy * l + Q b cy ∧
      ly = R a b c d cx cy ay byy * l + S a b c d dy cy byy) ∧
    (∀ l lx ly p q r s py qy rx sx : ℝ,
      lx = p*l+q → ly = r*l+s → py*l+p*ly+qy = rx*l+r*lx+sx →
      (py = rx → r*q+sx = p*s+qy) ∧
      (py ≠ rx → l = (r*q+sx-p*s-qy)/(py-rx))) := by
  sorry

end OMA.S_mo_438685
