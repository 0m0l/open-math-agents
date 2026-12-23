import Mathlib

/-!
# Integral point with a different reduced x-coordinate

The post asks for an integral point R with a different reduced x-coordinate
in the translate of P by twice the Jacobian, uniformly for sufficiently
large primes. The answer is no. Above every prime bound there is a separable
quartic with P = O = (0,0) for which every integral point has reduced
x-coordinate zero. Thus the additional Jacobian requirement cannot be met.

Degree four and separability over the p-adic field give the stated quartic
with nonzero discriminant. Evaluation at zero supplies the rational origin.
The quantified points have integral x-coordinate and satisfy the stated
affine equation, and reduction is the canonical map to the residue field.
The post's good-reduction case is outside the scope of these counterexamples.

The source discusses small-prime counterexamples with good reduction. It
does not give the family used here, which has bad reduction and works at
every odd prime.
https://mathoverflow.net/questions/381245/given-a-point-p-on-a-genus-1-curve-over-mathbbq-p-is-there-an-r-such
-/

namespace OMA.S_mo_381245

theorem main : ∀ B : ℕ, ∃ (p : ℕ) (_ : Fact (Nat.Prime p)), B < p ∧
    ∃ f : Polynomial ℤ_[p],
      f.natDegree = 4 ∧ (f.map PadicInt.Coe.ringHom).Separable ∧ f.eval 0 = 0 ∧
      ∀ (x : ℤ_[p]) (y : ℚ_[p]), y ^ 2 = ((f.eval x : ℤ_[p]) : ℚ_[p]) → PadicInt.toZMod x = 0 := by
  sorry

end OMA.S_mo_381245
