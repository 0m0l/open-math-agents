import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Source: https://mathoverflow.net/questions/286194
Credit: @Kay0k1

Rank-one model of reduction: the unit moment level in C² for the
scalar circle action maps onto the unit sphere (the SU(2) coadjoint orbit)
by the Hopf quadratic map. Fibers are exactly circle orbits, and its
Jacobian multiplies horizontal squared lengths by four. This identifies
the quotient and metric scale in coordinates, not a construction on T*G
or a proof of integrability for general compact groups.
-/

namespace OMA.S_mo_286194

def Hopf (a b c d : ℝ) : ℝ × ℝ × ℝ :=
  (2*(a*c+b*d), 2*(b*c-a*d), a^2+b^2-c^2-d^2)

theorem main :
    (∀ x y z : ℝ, x^2+y^2+z^2 = 1 ↔
      ∃ a b c d : ℝ, a^2+b^2+c^2+d^2 = 1 ∧ Hopf a b c d = (x,y,z)) ∧
    (∀ a b c d e f g h : ℝ, a^2+b^2+c^2+d^2 = 1 →
      e^2+f^2+g^2+h^2 = 1 →
      (Hopf a b c d = Hopf e f g h ↔
        ∃ u v : ℝ, u^2+v^2 = 1 ∧ e = u*a-v*b ∧ f = u*b+v*a ∧
          g = u*c-v*d ∧ h = u*d+v*c)) ∧
    (∀ a b c d e f g h : ℝ, a^2+b^2+c^2+d^2 = 1 →
      a*e+b*f+c*g+d*h = 0 → a*f-b*e+c*h-d*g = 0 →
      (2*(e*c+a*g+f*d+b*h))^2 + (2*(f*c+b*g-e*d-a*h))^2 +
      (2*(a*e+b*f-c*g-d*h))^2 = 4*(e^2+f^2+g^2+h^2)) := by
  sorry

end OMA.S_mo_286194
