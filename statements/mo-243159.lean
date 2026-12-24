import Mathlib

/-!
Source: https://mathoverflow.net/questions/243159
Credit: @Kay0k1

Type C1 fundamental matrix: the q-alternating tensor is fixed precisely by the two row relations and two mixed determinant equations. Coefficients are expanded in an arbitrary noncommutative ring with central invertible parameter. No classification in higher rank.
-/

namespace OMA.S_mo_243159

theorem main :
  ∀ (R : Type) [Ring R] (q : Rˣ) (a b c d : R),
    (∀ x : R, (q : R)*x = x*q) →
    (a*b - (q : R)*(b*a) = 0 ∧ a*d - (q : R)*(b*c) = 1 ∧
     c*b - (q : R)*(d*a) = -(q : R) ∧ c*d - (q : R)*(d*c) = 0 ↔
     a*b = (q : R)*(b*a) ∧ c*d = (q : R)*(d*c) ∧
     a*d = 1 + (q : R)*(b*c) ∧ d*a = 1 + (↑(q⁻¹) : R)*(c*b)) := by
  sorry

end OMA.S_mo_243159
