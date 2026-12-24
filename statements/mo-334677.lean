import Mathlib

/-!
Source: https://mathoverflow.net/questions/334677
Credit: @Kay0k1

Projective rank-one 2 by 2 quadric: multiplication and perfect top-degree intersection pairing in the Segre presentation Z[h,k]/(h^2,k^2), using coefficient coordinates. No proof identifying Chow groups with the presentation.
-/

namespace OMA.S_mo_334677

theorem main :
  let mul := fun x y : ℤ × ℤ × ℤ × ℤ =>
    (x.1*y.1, x.1*y.2.1+x.2.1*y.1, x.1*y.2.2.1+x.2.2.1*y.1,
     x.1*y.2.2.2+x.2.1*y.2.2.1+x.2.2.1*y.2.1+x.2.2.2*y.1)
  ∀ x y z, mul (mul x y) z = mul x (mul y z) ∧
    ((∀ w, (mul x w).2.2.2 = (mul y w).2.2.2) ↔ x = y) := by
  sorry

end OMA.S_mo_334677
