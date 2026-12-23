import Mathlib

/-!
# G-Invariant Differential Operators
Source: https://mathoverflow.net/questions/301594

A counterexample to the proposed converse, already on the homogeneous space
G/K = A¹_C for G = G_a and K = {0}. Its coordinate algebra is C[X], and
translation by h pulls a polynomial p back to p(X+h).

We exhibit a C-linear operator D of order zero (multiplication by a polynomial).
For such an operator its restriction to the local germ p/q at a is
(Dp)(a)/q(a), where q(a) ≠ 0. These fractions represent all elements of
O_{A¹,a}. The second condition says this restriction annihilates the maximal
ideal, so it is a distribution with n=1. The third says it is invariant under
every element of the stabilizer of a, on all local germs. The last condition
says D does not commute with translations, hence is not G-invariant.
Thus this also answers negatively the question for arbitrary G-varieties.
-/

namespace OMA.S_mo_301594

abbrev CoordinateRing := Polynomial ℂ
abbrev Operator := CoordinateRing →ₗ[ℂ] CoordinateRing

noncomputable def translate (h : ℂ) (p : CoordinateRing) : CoordinateRing :=
  p.comp (Polynomial.X + Polynomial.C h)

/-- The restriction on a fraction p/q, for an order-zero operator D.
Only denominators nonzero at a are used in the statement. -/
noncomputable def restriction (D : Operator) (a : ℂ)
    (p q : CoordinateRing) : ℂ := (D p).eval a / q.eval a

theorem main : ∃ (c : CoordinateRing) (D : Operator),
    (∀ p, D p = c * p) ∧
    (∀ (a : ℂ) (p q : CoordinateRing), q.eval a ≠ 0 → p.eval a = 0 →
      restriction D a p q = 0) ∧
    (∀ (a h : ℂ), a + h = a → ∀ (p q : CoordinateRing), q.eval a ≠ 0 →
      restriction D a (translate h p) (translate h q) = restriction D a p q) ∧
    ¬ (∀ (h : ℂ) (p : CoordinateRing), D (translate h p) = translate h (D p)) := by
  sorry

end OMA.S_mo_301594
