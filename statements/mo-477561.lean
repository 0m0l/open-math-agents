import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Field.Basic

/-!
Source: https://mathoverflow.net/questions/477561
Credit: @Kay0k1

Rank two criterion over the bounded coefficient field. K is a field with
valuation ring O, expressed by divisibility of any two scalars in one
direction. Frobenius S preserves O. In an etale basis its semilinear action
is A times coordinatewise S, where A has integral entries and unit determinant.

There is an integral change of basis with integral inverse making Frobenius
upper triangular and invertible over O iff there is a Frobenius eigenline
over K itself. The new basis and triangular matrix are encoded by columns;
a unit determinant is expressed by an integral reciprocal. Thus in rank two
the issue is descent of some stable line to the bounded field, not denominators
in an existing bounded-field flag. We do not assume that a Robba-ring
triangulation descends or decide whether every split trianguline representation
has such a line. No simultaneous triangularity for Gamma is required.
-/

namespace OMA.S_mo_477561

variable {K : Type} [Field K]

def IntegralGL (O : Subring K) (a b c d : K) : Prop :=
  a ∈ O ∧ b ∈ O ∧ c ∈ O ∧ d ∈ O ∧ ∃ u ∈ O, (a*d - b*c)*u = 1

theorem main :
    ∀ (K : Type) [Field K] (O : Subring K)
      (_ : ∀ x y : K, (∃ t ∈ O, y = x*t) ∨ (∃ t ∈ O, x = y*t))
      (S : K →+* K) (_ : ∀ t ∈ O, S t ∈ O)
      (a b c d : K), IntegralGL O a b c d →
      ((∃ x y l : K, (x ≠ 0 ∨ y ≠ 0) ∧
        a*S x + b*S y = l*x ∧ c*S x + d*S y = l*y) ↔
       ∃ x y z w l m n : K, IntegralGL O x z y w ∧ IntegralGL O l m 0 n ∧
        a*S x + b*S y = l*x ∧ c*S x + d*S y = l*y ∧
        a*S z + b*S w = m*x + n*z ∧ c*S z + d*S w = m*y + n*w) := by
  sorry

end OMA.S_mo_477561
