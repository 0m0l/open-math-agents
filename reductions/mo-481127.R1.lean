import OMAStatements.S_mo_481127

/-!
# 2x^5 + 3y^5 = 5z^5: hard size bound plus finite verification

Reduction mo-481127.R1. Credit: @fsoad.

The target classifies the primitive nonzero integer solutions of a quintic Fermat-type
equation. Its proof naturally separates into two very different tasks:

* H1 is the hard arithmetic core: any primitive nonzero solution is bounded,
  |x|, |y|, |z| <= 1. This is the Diophantine/descent content.
* H2 is the finite verification: among triples already known to lie in {-1, 0, 1}
  with nonzero product, the equation forces the two all-positive/all-negative
  solutions. It is a decidable case check with no descent.

Neither hypothesis mentions the other or the target; `main` feeds the bound from H1
into H2. This is not a conjunction split: one hypothesis is a deep inequality, the
other a finite check.
-/

namespace OMA.R_mo_481127_R1

/-- Hard core: primitive nonzero solutions are bounded by one in absolute value. -/
def H1 : Prop :=
  ∀ x y z : ℤ,
    Int.gcd (Int.gcd x y) z = 1 →
    x * y * z ≠ 0 →
    2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5 →
    |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1

/-- Finite check: bounded nonzero solutions are exactly the two sign-symmetric ones. -/
def H2 : Prop :=
  ∀ x y z : ℤ,
    |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 →
    x * y * z ≠ 0 →
    2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5 →
    (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = -1 ∧ y = -1 ∧ z = -1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_481127.main := by
  intro hbound hcheck
  intro x y z hgcd hnz heq
  obtain ⟨hx, hy, hz⟩ := hbound x y z hgcd hnz heq
  exact hcheck x y z hx hy hz hnz heq

end OMA.R_mo_481127_R1
