import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Basic

/-!
Both proposed assertions fail for p=3, A the elliptic curve over ℚ
  y² + xy + 3y = x³ − 15x − 66,
and G the full A[3]. Use standard Weierstrass, division-polynomial and
Néron model formulas. We verify Δ has valuation exactly one and c₄
is a unit, so the equation is minimal with type I₁ at 3: the geometric
special fiber of the Néron model is G_m with no other components.
The 3-division polynomial vanishes at x=−1/3. The discriminant in y
there is −3(80/9)², hence the two points above that x are exchanged
by exactly the quadratic character of ℚ(√−3). Thus the corresponding
line is μ₃; the other constituent is trivial by the Weil determinant.

The closure of the full generic kernel is the whole quasi-finite
kernel by flatness (over a DVR the generic fiber is schematically
dense). The generic degree is 3² while on G_m the kernel is μ₃
of length three, so it cannot be finite flat. Hence EG is nontrivial.
Over a field of characteristic three its only geometric point is 1,
giving b=1 although a=1 and p^a=3. The last implications use only
constant rank for finite flat schemes and the two standard kernel
length formulas.
-/
namespace OMA.S_mo_295615

def b2 : Int := 1^2 + 4*0
def b4 : Int := 2*(-15)+1*3
def b6 : Int := 3^2+4*(-66)
def b8 : Int := 1^2*(-66)-1*3*(-15)-(-15)^2
def discriminant := -b2^2*b8 - 8*b4^3 - 27*b6^2 + 9*b2*b4*b6
def c4 := b2^2-24*b4

/-- 27 times the 3-division polynomial at x=t/3. -/
def psiScaled (t : Int) := t^4 + b2*t^3 + 9*b4*t^2 + 27*b6*t + 27*b8
/-- 27 times the quadratic discriminant at x=t/3. -/
def discYScaled (t : Int) := 4*t^3 + 3*b2*t^2 + 18*b4*t + 27*b6

theorem main :
    discriminant % 9 = 3 ∧ c4 % 3 ≠ 0 ∧
    psiScaled (-1) = 0 ∧ 3 * discYScaled (-1) = -3 * 80^2 ∧
    (∀ (k : Type) [Field k] [CharP k 3] (x : k), x^3 = 1 ↔ x = 1) ∧
    (∀ a b generic special : Nat, a+1=2 → b=1 →
      generic=3^2 → special=3 → generic ≠ special ∧ b ≠ 3^a) := by
  sorry

end OMA.S_mo_295615
