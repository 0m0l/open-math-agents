import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# What can the Sasaki sectional curvature of a vector-field graph detect?

Source: Ali Taghavi, https://mathoverflow.net/questions/309087 (CC BY-SA).
Credit: @NotAnonymous33

Use the metric in the linked question, the Sasaki metric. Here is the
local convention for evaluating it on an arbitrary surface. In geodesic
Fermi coordinates g = dx² + F² dy² about a geodesic x=0, one has
F(0,y)=1, F_x(0,y)=0 and F_xx = -KF. Express the fiber u in the
orthonormal frame ∂x, F⁻¹∂y. With J the positive quarter turn, the
Sasaki metric is dx² + F²dy² + |du + F_x Ju dy|². At the evaluation
point x=0 write A,B for the columns of the covariant derivative.
The graph plane is spanned by P=(1,0,A), Q=(0,1,B).

We use the coordinate formula for R(P,Q,Q,P) on these constant
extensions. It is ∂PQ g(P,Q) - (∂PP g(Q,Q) + ∂QQ g(P,P))/2
+ |Γ(P,Q)|² - Γ(P,P)·Γ(Q,Q). The two second derivatives used
below come from g(P,Q)=A·(B+F_x Ju) and g(Q,Q)=F²+|B+F_x Ju|².
g(P,P) is constant. The symbols at x=0 are (0,-K det(u,A),0),
(K det(u,B),0,0) on the diagonal, and K/2 times
(det(u,A),-det(u,B),-Ju) off the diagonal. Divide by the Gram determinant.
This expresses the quantity using just the surface and field jets.

At a zero, opposite signs of K and q force negative determinant,
hence a hyperbolic saddle. But on an oriented surface any constant
fiber rotation is parallel, rotating u,A,B together. Thus both q and
its integral are unchanged. On the round unit sphere take X = grad z
for the height z. In an adapted frame u=(r,0), r²=1-z², and ∇X=-z I.
JX generates rotations about the polar axis, including a periodic
equator. Arbitrarily small rotations to aX+bJX, a>0, a²+b²=1, have
height derivative a(1-z²), so an equatorial starting point never
returns. In contrast even arbitrarily small changes from zero to tX
change the integral. The sphere area element is d(longitude) dz, so
we omit the common factor 2π in the last assertion.
-/

namespace OMA.S_mo_309087

open MeasureTheory
noncomputable section
abbrev V := ℝ × ℝ
def len (u : V) := u.1^2 + u.2^2
def det (u v : V) := u.1*v.2 - u.2*v.1
def rot (a b : ℝ) (v : V) : V := (a*v.1-b*v.2, b*v.1+a*v.2)

def q (K Kx Ky : ℝ) (u A B : V) : ℝ :=
  let pq := -Ky * det u A + K * det A B
  let pp := -2*K + 2*K^2*len u - 2*Kx*det u B - 4*K*det A B
  let symbols := K^2/4 * ((det u A)^2 + (det u B)^2 + len u)
  (pq - pp/2 + symbols) / (1 + len A + len B + (det A B)^2)

def latitude (s z : ℝ) : ℝ :=
  1 + ((7*z^2 - 3)*s + (z^2 - 5*z^4)*s^2) / (4 * (1 + s*z^2)^2)

theorem main :
    (∀ K Kx Ky : ℝ, ∀ A B : V, K * q K Kx Ky 0 A B < 0 → det A B < -(1/3:ℝ)) ∧
    (∀ a b : ℝ, a^2+b^2 = 1 → ∀ K Kx Ky : ℝ, ∀ u A B : V,
      q K Kx Ky (rot a b u) (rot a b A) (rot a b B) = q K Kx Ky u A B) ∧
    (∀ a : ℝ, 0 < a → ∀ z : ℝ → ℝ, z 0 = 0 → (∀ t, |z t| ≤ 1) →
      (∀ t, HasDerivAt z (a*(1-(z t)^2)) t) → ∀ T : ℝ, 0 < T → 0 < z T) ∧
    (∀ t z r : ℝ, r^2 = 1-z^2 →
      q 1 0 0 (t*r,0) (-t*z,0) (0,-t*z) = latitude (t^2) z) ∧
    (∀ t : ℝ, 0 < t^2 → t^2 < 1/12 →
      (∫ z in (-1:ℝ)..1, latitude (t^2) z) < ∫ z in (-1:ℝ)..1, latitude 0 z) := by
  sorry

end
end OMA.S_mo_309087
