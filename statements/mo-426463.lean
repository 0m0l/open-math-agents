import Mathlib

/-!
# Factorization in Anticommutative Rings

Source: https://mathoverflow.net/questions/426463
Credit: @marcusbuffett
-/

namespace OMA.S_mo_426463

/-- In an associative anticommutative ring, every product of three factors is killed by two. In the absence of additive two-torsion, a nonzero element can therefore have no factorization of length three or more. A unital anticommutative ring is commutative and has two equal to zero. -/
theorem main : (∀ (R : Type) [NonUnitalRing R], (∀ x y : R, x * y = -(y * x)) →
    (∀ x y z : R, (x * y * z) + (x * y * z) = 0) ∧
    ((∀ x : R, x + x = 0 → x = 0) →
      ∀ (x y z : R) (l : List R), l.foldl (· * ·) (x * y * z) = 0)) ∧
  (∀ (R : Type) [Ring R], (∀ x y : R, x * y = -(y * x)) →
    (2 : R) = 0 ∧ ∀ x y : R, x * y = y * x) := by sorry

end OMA.S_mo_426463
