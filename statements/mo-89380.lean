import Mathlib

/-!
Source: https://mathoverflow.net/questions/89380
Credit: @Kay0k1

Degree two disconnected simple Hurwitz sector: the transposition squared is the identity. Verify associativity, invariant nonzero scaled trace pairing and nondegeneracy of the resulting constant Frobenius algebra of S2. No all-degree generating series.
-/

namespace OMA.S_mo_89380

theorem main :
  ∀ (w : ℚ), w ≠ 0 → let mul := fun x y : ℚ × ℚ => (x.1*y.1+x.2*y.2, x.1*y.2+x.2*y.1)
    let B := fun x y : ℚ × ℚ => (mul x y).1 * w
    (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
    (∀ x y z, B (mul x y) z = B x (mul y z)) ∧
    (∀ x, (∀ y, B x y = 0) → x = (0,0)) := by
  sorry

end OMA.S_mo_89380
