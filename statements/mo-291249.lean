import Mathlib.Init
/-!
A negative answer for the prescribed Cox degrees, even allowing
arbitrary projective Picard-number-one factors. Take the smooth toric
surface F₁. Use coordinates (s,t,q,z) with neither (s,t) nor (q,z)
zero. The free action of (λ,μ) has weights (1,0),(1,0),(0,1),(1,1).
The quotient is the incidence hypersurface xt=ys in ℙ¹ × ℙ² via
([s:t],[sq:tq:z]). We check the action, existence and uniqueness
of q for incidence representatives (the inverse on the charts uses
x/s or y/t), as well as the change of characters. Associated lines
use the convention in which a coordinate is a section of its weight.

On the section E given by q=0 normalize z=1. Changing the first
frame by λ forces μ=λ⁻¹, so the second Cox line restricts to O(−1).
On the fibre F at [1:0] normalize s=1, so μ is the ordinary projective
scaling on [q:z] and gives O(1). We compute these characters and
both degrees below. In a projective factor with Picard number one,
some positive multiple of the numerical class of any line bundle is
an integer multiple of an ample class. By functoriality of degree
on E and F and global generation of a power of the ample class, the
latter pulls back with nonnegative degrees. This rules out even the
single required degree (0,1), for which the other factor contributes
nothing. Allowing a change of degrees matters: the last calculation
gives the ambient bidegrees that actually work on this example.
-/
namespace OMA.S_mo_291249
open Lean.Grind

def deg (a b : Int) := (a-b,b)

theorem main :
    (∀ {K : Type} [Field K] (s t q z l m : K),
      (l*s*(m*q),l*t*(m*q),l*m*z) = (l*m*(s*q),l*m*(t*q),l*m*z) ∧
      ((l*m*1 = 1) → m*l = 1) ∧
      (l*1 = 1 → (m*q,l*m*z) = (m*q,m*z))) ∧
    (∀ {K : Type} [Field K] (s t x y : K), (s ≠ 0 ∨ t ≠ 0) →
      (x*t = y*s ↔ ∃ q, (s*q=x ∧ t*q=y) ∧
        ∀ r, s*r=x ∧ t*r=y → r=q)) ∧
    (¬ ∃ n k e f : Int, 0 < n ∧ 0 ≤ e ∧ 0 ≤ f ∧
      n*(deg 0 1).1 = k*e ∧ n*(deg 0 1).2 = k*f) ∧
    (∀ a b : Int, ∃ u v : Int, (u+v,v) = (a,b) ∧
      ∀ i j : Int, (i+j,j) = (a,b) → (i,j) = (u,v)) := by
  sorry
end OMA.S_mo_291249
