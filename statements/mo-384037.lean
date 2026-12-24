import Mathlib

/-!
Source: https://mathoverflow.net/questions/384037
Credit: @Kay0k1

Small quantum cohomology of the projective line in coordinates 1,H with H squared equal to q. Strict commutative associative unital multiplication for every parameter, including specialization. Algebraic model only, not geometric chain operations.
-/

namespace OMA.S_mo_384037

theorem main :
  ∀ (R : Type) [CommRing R] (q : R),
    let m := fun x y : R × R => (x.1*y.1 + q*x.2*y.2, x.1*y.2+x.2*y.1)
    m (0,1) (0,1) = (q,0) ∧ (∀ x, m (1,0) x = x) ∧
    (∀ x y, m x y = m y x) ∧ (∀ x y z, m (m x y) z = m x (m y z)) ∧
    ∀ x y z, m x (y+z) = m x y + m x z := by
  sorry

end OMA.S_mo_384037
