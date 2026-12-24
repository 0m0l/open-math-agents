import Mathlib

/-!
# Where can the integer LLL polynomial factorization procedure be used?

Source: https://mathoverflow.net/questions/219113
MathOverflow user76479, CC BY-SA 3.0.

The question asks for other coefficient rings where one can use the LLL
procedure for primitive integer polynomials, and a class where one cannot.
We give families on both sides. Factorization means a unit times a finite
product of irreducibles in the given polynomial ring.

For every subring of the rationals, use reduced fractions for the dense
coefficient list. Multiply by the product D of their denominators and
remove integer content. This specifies the one primitive integer input
to the procedure in the question. We require that every irreducible
factor stays irreducible and that the product recovers the original up
to a unit. The degree and coefficient bounds control the input size.
In binary, the bit length of D is at most the sum of the denominator
bit lengths. The conversion uses products, exact divisions and gcd.
We formalize the reduction and size bounds, taking the integer
factorization procedure as given in the question.

For the negative direction we allow commutative rings with zero
divisors, as no domain restriction was imposed. For every infinite
product of copies of a field even the monic polynomial X has no such
factorization. This obstruction is independent of running time.
-/

namespace OMA.S_mo_219113
open Polynomial

noncomputable def denom (R : Subring ℚ) (p : Polynomial R) : ℕ :=
  ∏ i ∈ Finset.range (p.natDegree + 1), (R.subtype (p.coeff i)).den

noncomputable def integral (R : Subring ℚ) (p : Polynomial R) : ℤ[X] :=
  Polynomial.ofFn (p.natDegree+1) fun i =>
    let r := R.subtype (p.coeff i.val)
    r.num * ((denom R p / r.den : ℕ) : ℤ)

/-- The input for integer factorization, after clearing denominators and content. -/
noncomputable def argument (R : Subring ℚ) (p : Polynomial R) : ℤ[X] :=
  (integral R p).primPart

/-- One integer factorization suffices for the first family.
For the second, there is no finite irreducible factorization to return. -/
theorem main :
    (∀ (R : Subring ℚ) (p : Polynomial R), p.IsPrimitive →
      (argument R p).IsPrimitive ∧ (argument R p).natDegree ≤ p.natDegree ∧
      (∀ i : ℕ, ((argument R p).coeff i).natAbs ≤
        (R.subtype (p.coeff i)).num.natAbs * denom R p) ∧
      (∃ u : R, IsUnit u ∧ p = C u * (argument R p).map (Int.castRingHom R)) ∧
      ∀ g : ℤ[X], g ∣ argument R p → Irreducible g →
        Irreducible (g.map (Int.castRingHom R))) ∧
    (∀ (ι K : Type) [Infinite ι] [Field K], (X : Polynomial (ι → K)).IsPrimitive ∧
      ¬ ∃ (u : Polynomial (ι → K)) (L : List (Polynomial (ι → K))),
          IsUnit u ∧ (∀ g ∈ L, Irreducible g) ∧ X = u * L.prod) := by
  sorry

end OMA.S_mo_219113
