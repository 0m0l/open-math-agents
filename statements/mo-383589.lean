import Mathlib

/-!
# When is a pair of space curves that intersect (plenty) a complete intersection?

Source: https://mathoverflow.net/questions/383589
Asked by H A Helfgott.
Credit: @evnsnclr

The edited question asks whether there are fixed positive constants c and C
such that, for arbitrarily large positive integers m, two curves of degree
d = 2m² meet in at least cd² distinct points and their degree-2d union is
the common zero set of two surfaces of degrees at most Cm.

The affine space is over the complex numbers, as in the second answer.
The two curves are taken to be distinct, reduced and irreducible, following
the first answer's hypotheses and the second answer's comment that the
original setup has two components. The sentence giving the union degree
as 2d also distinguishes the two curves. The degree of an affine curve is
the degree of its projective closure, expressed as the slope of its
eventual Hilbert function using polynomials of bounded total degree.

The question counts points of intersection, so a finite set of that many
common points witnesses the lower bound. The question asks whether the union
can be the intersection of two surfaces. This is set equality, as allowed
by the second answer's treatment of a possibly nonreduced intersection.
A surface is given by a nonconstant equation, with degree bounded via its
total degree. A reduced surface admits a squarefree equation of its degree,
and dropping repeated factors only decreases the total degree of an equation.
The edited question uses surfaces without qualification, so these equations
may be reducible. The parameter m ranges over positive integers in the
family d = 2m². The parenthetical question fixes c and C across all choices
of m, so both constants precede the quantifier over lower bounds for m.

Not stated here: The superseded c = 1 question, the comment asking about
containment in a surface of bounded degree, and the follow-up on the number
of components of a general complete intersection. The edited question about
the union being cut out by two surfaces is the central claim.

Controls: For m = 1 and 2, used xy = 0 and x^d + y^d + z^d = 1.
Counted normal-form monomials of degree at most n and compared their counts
with the Hilbert functions for a degree-d plane curve and a (2,d) complete
intersection. At n = d these gave (5, 8) and (44, 80) for a single component
and the union, respectively. The two curves meet at x = y = 0 in d distinct roots
of z^d = 1, namely 2 and 8 points. Both cases meet the bounds c = 1/8 and
C = 4. These checks concern individual values of m.
-/

namespace OMA.S_mo_383589

abbrev AffinePoint := Fin 3 → ℂ

abbrev SpacePolynomial := MvPolynomial (Fin 3) ℂ

/-- Dimension of the degree-at-most-n part of the affine coordinate ring. -/
noncomputable def hilbertFunction (V : Set AffinePoint) (n : ℕ) : ℕ :=
  Module.finrank ℂ
    ((MvPolynomial.restrictTotalDegree (Fin 3) ℂ n).map
      (Ideal.Quotient.mkₐ ℂ (MvPolynomial.vanishingIdeal ℂ V)).toLinearMap)

def HasCurveDegree (V : Set AffinePoint) (d : ℕ) : Prop :=
  0 < d ∧ ∃ b : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (hilbertFunction V n : ℤ) = (d : ℤ) * (n : ℤ) + b

def IsAffineCurve (V : Set AffinePoint) (d : ℕ) : Prop :=
  MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ V) = V ∧
    (MvPolynomial.vanishingIdeal ℂ V).IsPrime ∧ HasCurveDegree V d

def IsSurfaceIntersection (V : Set AffinePoint) (bound : ℝ) : Prop :=
  ∃ F G : SpacePolynomial,
    0 < F.totalDegree ∧ 0 < G.totalDegree ∧
    (F.totalDegree : ℝ) ≤ bound ∧ (G.totalDegree : ℝ) ≤ bound ∧
    V = {x | MvPolynomial.eval x F = 0 ∧ MvPolynomial.eval x G = 0}

theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ 0 < m ∧
        let d := 2 * m ^ 2
        ∃ X Y : Set AffinePoint,
          X ≠ Y ∧ IsAffineCurve X d ∧ IsAffineCurve Y d ∧
          HasCurveDegree (X ∪ Y) (2 * d) ∧
          (∃ points : Finset AffinePoint,
            (↑points : Set AffinePoint) ⊆ X ∩ Y ∧
            c * (d : ℝ) ^ 2 ≤ (points.card : ℝ)) ∧
          IsSurfaceIntersection (X ∪ Y) (C * (m : ℝ)) := by
  sorry

end OMA.S_mo_383589
