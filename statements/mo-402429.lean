import Mathlib

/-!
Source: https://mathoverflow.net/questions/402429
Credit: @Kay0k1

Split symmetric two-valued homogeneous quadratics in three dimensions. For the pair plus/minus Q, classify harmonicity by the exact centered coordinate second differences (equal to second partials at unit step for quadratics). No branched classification.
-/

namespace OMA.S_mo_402429

theorem main :
  ∀ a b c d e f : ℝ,
    let Q := fun x y z : ℝ => a*x^2+b*y^2+c*z^2+d*x*y+e*y*z+f*z*x
    (∀ t x y z : ℝ, Q (t*x) (t*y) (t*z) = t^2*Q x y z) ∧
    ((∀ s x y z : ℝ, (s=1 ∨ s= -1) →
      s*Q (x+1) y z+s*Q (x-1) y z+s*Q x (y+1) z+s*Q x (y-1) z+
      s*Q x y (z+1)+s*Q x y (z-1)-6*s*Q x y z=0) ↔ a+b+c=0) := by
  sorry

end OMA.S_mo_402429
