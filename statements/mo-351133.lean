import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.Ring.GeomSum

/-!
# Getzler's stable graphs for modular operads

Source: https://mathoverflow.net/questions/351133
Getzler: https://arxiv.org/abs/alg-geom/9612005, Theorem 1.4 and the table on page 2.
Credit: @kent234535

The question asks for a method extending the partition polynomials outside the
logarithmic parentheses in the genus-one table. In Getzler's formula this is
the summand a₁(T), where T is the inverse of X − a₀'. The series A represents
a₀'/X². We compute the coefficient of a₁(T) at order n by substituting a finite
iterate in place of T. The statement uses arbitrary rational vertex weights,
so it gives a coefficient rule for the polynomials themselves. It concerns
the nonlogarithmic summand identified in the question.
-/

namespace OMA.S_mo_351133

abbrev Series := PowerSeries ℚ

open PowerSeries

noncomputable def advance (A u : Series) : Series :=
  X + u ^ 2 * A.subst u

noncomputable def approximate (A : Series) : ℕ → Series
  | 0 => 0
  | n + 1 => advance A (approximate A n)

theorem main :
    ∀ (A a₁ T : Series), constantCoeff T = 0 → advance A T = T →
      ∀ n : ℕ, coeff n (a₁.subst T) = coeff n (a₁.subst (approximate A (n + 1))) := by
  sorry

end OMA.S_mo_351133
