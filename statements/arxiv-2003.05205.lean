import Mathlib

/-!
# Minimal-height totally T-adic functions

Xander Faber and Clayton Petsche, *Totally T-adic functions of small height*,
Question 1.1 and the heuristic prediction that follows it (arXiv:2003.05205).
The question asks about each fixed finite field. The authors suggest opposite
answers for the field of two elements and for larger fields.

Section 2.1 computes height as the T-degree divided by the x-degree of
the primitive polynomial obtained by clearing denominators in the monic
minimal polynomial. Its leading x-coefficient is normalized to be monic
in T. Its T-degree is the maximum degree of its coefficients.

Source: https://arxiv.org/pdf/2003.05205#page=3
-/

namespace OMA.S_arxiv_2003_05205

open scoped RatFunc

/-- The heuristic prediction following Question 1.1 is that infinitely many
distinct functions achieve the minimum positive height exactly when q > 2. -/
theorem main :
    ∀ (k : Type*) [Field k] [Finite k],
      {a : AlgebraicClosure (RatFunc k) |
        ((minpoly (RatFunc k) a).map
          (algebraMap (RatFunc k) (LaurentSeries k))).Splits ∧
        ∃ f : Polynomial (Polynomial k),
          f.IsPrimitive ∧ f.leadingCoeff.Monic ∧
          f.map (algebraMap (Polynomial k) (RatFunc k)) =
            Polynomial.C (algebraMap (Polynomial k) (RatFunc k) f.leadingCoeff) *
              minpoly (RatFunc k) a ∧
          0 < f.natDegree ∧
          (Nat.card k + 1) * (f.support.sup fun i => (f.coeff i).natDegree) = f.natDegree
      }.Infinite ↔ 2 < Nat.card k := by
  sorry

end OMA.S_arxiv_2003_05205
