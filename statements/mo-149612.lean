import Mathlib

/-!
# Eisenstein's Hessian map on binary cubic forms is not injective on classes (Delta > 0)
Source: https://mathoverflow.net/questions/149612
The asker checks that the cubic forms C3 = (1,3,-33,-113) and C4 = (2,18,36,-15) have the
same Hessian covariant (b^2-3ac, bc-9ad, c^2-3bd) and the same positive discriminant 22356, yet
should not lie in the same GL_2(Z) class, contradicting injectivity of the class map
C -> Hessian(C). Claim proved: both discriminants are positive, the Hessians coincide, and no
integer substitution of determinant +1 or -1 (even allowing a global sign) carries C3 to C4.
So the Hessian map from classes of cubic forms with Delta > 0 is not injective (neither on
SL_2(Z) nor on GL_2(Z) classes).
-/

namespace OMA.S_mo_149612

/-- The binary cubic form a x^3 + b x^2 y + c x y^2 + d y^3. -/
def cubic (a b c d x y : ℤ) : ℤ := a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3

/-- The Hessian covariant (b^2 - 3ac, bc - 9ad, c^2 - 3bd) of the cubic form (a,b,c,d). -/
def hessian (a b c d : ℤ) : ℤ × ℤ × ℤ := (b ^ 2 - 3 * a * c, b * c - 9 * a * d, c ^ 2 - 3 * b * d)

/-- The discriminant of the cubic form (a,b,c,d). -/
def disc (a b c d : ℤ) : ℤ :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

theorem main :
    0 < disc 1 3 (-33) (-113) ∧ 0 < disc 2 18 36 (-15) ∧
    hessian 1 3 (-33) (-113) = hessian 2 18 36 (-15) ∧
    ∀ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) →
      ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
        ¬ ∀ x y : ℤ, cubic 1 3 (-33) (-113) (p * x + q * y) (r * x + s * y)
            = ε * cubic 2 18 36 (-15) x y := by
  sorry

end OMA.S_mo_149612
