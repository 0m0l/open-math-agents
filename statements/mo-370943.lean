import Mathlib

/-!
Source: https://mathoverflow.net/questions/370943
Credit: @Kay0k1

Local radial complex Monge-Ampere model for a Kummer resolution, not a compact K3 metric. For radial derivative u with u squared equal to 1+c/r squared and differentiated relation for v, prove determinant one and positivity of the Hermitian Hessian in real radial coordinates.
-/

namespace OMA.S_mo_370943

theorem main :
  ∀ x y u v c : ℝ, let r := x^2 + y^2
    0 < r → 0 < u → u^2 * r^2 = r^2 + c → u*v*r^3 = -c →
    (u + v*x^2)*(u + v*y^2) - (v*x*y)^2 = 1 ∧
    ∀ a b : ℝ, 0 < a^2 + b^2 → 0 < u*(a^2+b^2) + v*(x*a+y*b)^2 := by
  sorry

end OMA.S_mo_370943
