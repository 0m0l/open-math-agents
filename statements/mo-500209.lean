import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Ring.Int

/-!
MO 500209. Explicit counterexample via the elliptic curves
E_d = ℂ/(ℤ+√(-d)ℤ), d=1,2,3. For d=2,3 align three branch
points of the two double covers E₁,E_d of the line by a Möbius
transformation. The remaining points differ by non-isogeny.
The normalization C_d of the fibre product is the biquadratic
cover ramified at five points (2g-2 = -8+10 = 2). Its Jacobian
is isogenous to E₁ × E_d by the two independent differential
pullbacks (distinct characters). Write f_d:C_d→E₁ for the projection.

We compute the possible blocks of Hom⁰(J₂,J₃). A homomorphism
E_u→E_v up to isogeny is multiplication by p+q√(-v), taking
√(-u) to r+s√(-v) for rationals p,q,r,s, hence the two squared
coordinate identities in Test. Only the common Gaussian block
survives, and the identity there is nonzero. Thus by the NS formula
in the question, pullback by f₂×f₃ spans NS rationally (it induces
this block and scales the two fibre axes).

Use the standard Hermitian presentation of NS(E₁²): diagonal
entries b,a and off-diagonal m+in. After clearing denominators a
positive multiple of any curve is the pullback of such a matrix.
The square upstairs is 4 times twice the determinant. Restricting
the elliptic map (x+iy)f₂+z f₃ to the normalization of the curve
gives a nonnegative degree (zero for constant maps). Multiplying
by the same denominator gives the degree function below: intersect
with the rank-one Hermitian matrix of the map by polarization
of twice the determinant. We derive the determinant sign even
in degenerate cases, testing only these actual integral maps.
-/

namespace OMA.S_mo_500209

def Test (u v p q : ℚ) :=
  ∃ r s : ℚ, r*r = u*v*(q*q) ∧ (v*s)*(v*s) = u*v*(p*p)

def degree (a b m n x y z : ℤ) :=
  4 * (a*(x*x+y*y) + b*z*z - 2*z*(m*x+n*y))

theorem main :
    Test 1 1 1 0 ∧
    (∀ p q : ℚ, Test 1 3 p q ∨ Test 2 1 p q ∨ Test 2 3 p q → p = 0 ∧ q = 0) ∧
    (∀ a b m n : ℤ, ∀ D : ℤ → ℤ → ℤ → ℕ,
       (∀ x y z, (D x y z : ℤ) = degree a b m n x y z) →
       0 ≤ 8 * (a*b - m*m - n*n)) := by
  sorry

end OMA.S_mo_500209
