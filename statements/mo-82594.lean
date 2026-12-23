import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Which virtual Poincaré polynomials occur on projective varieties?

Source: https://mathoverflow.net/questions/82594 (Kyungyong Lee)
Credit: @Cameron-Lyons (Codex)

Both questions. For the range we use the usual convention for additive
invariants, allowing complex projective varieties to be reduced unions,
including components of different dimensions. The zero polynomial
corresponds to the empty variety. For the second question our examples
are even irreducible projective curves.

Use the question's signs, i.e. E(-X,-X) for the compact-support
Hodge–Deligne polynomial E. The answer in dimension n is exactly shape n.
The degree is 2n with positive leading coefficient, all odd coefficients
are even and the one just below the leading term is nonnegative when n>0.
For every j≥0 an integral rational curve with j+3 nodes has all odd
coefficients zero and evaluation at one equal to -(j+1).

Here is the translation into two polynomial presentations. The geometric
dictionary is given here in prose. The proof verifies the universal
restriction on resolution data and proves that the finite construction
recipes give exactly the indicated range. Thus one need not assume that
arbitrary numerical smooth Hodge tables come from varieties.

Necessity. By resolution and inclusion-exclusion a nonempty variety has
a presentation as below. Resolve each top-dimensional irreducible
component and compare on dense opens disjoint from each other and from
the lower-dimensional components. The remaining differences have smaller
dimension, so iterate by induction on their dimensions. For each smooth
connected projective term the signs cancel by purity. The entry h i j
records the Hodge number for i ≤ j, except that the top (d,d) equals one
and is written separately. Conjugation supplies the second copy for i<j.

Sufficiency. Empty varieties, points and disjoint unions are projective.
A projective cone consists of a vertex and a line bundle over its base,
giving the operation 1+X^2 P. A smooth projective curve of genus g has
polynomial 1+2gX+X^2. Identifying r disjoint pairs of points makes the
nodal term. These identifications are projective, for instance use a line
bundle of sufficiently large degree with values at the two members of
each pair required to agree in fixed trivializations. Surjectivity on
jets at these points and any two more points follows by Serre duality.
This separates everything else and gives two independent branch tangents.

The key surface operation starts from C_g × P¹. For m ≥ 2g+1 take a
general divisor of bidegree (m,2), using a degree-m line bundle on C_g.
The system is very ample, so the divisor is smooth and irreducible by
Bertini. Adjunction gives genus 2g+m-1. Add m distinct general fibers of
the first projection, each meeting it in two points. Call the union Z.
Replace Z by one projective line as follows.

For a high power L of a very ample line bundle on the surface, sections
restrict surjectively to Z, the twisted ideal of Z is generated and the
sections vanishing on Z give an embedding away from Z (take products
of generators from one lower twist with all hyperplane coordinates).
Choose two sections on Z with no common zero, possible since Z is a
curve. They map every component finitely onto P¹ since L is ample.
Lift them and use these two lifts together with all sections vanishing
on Z. The projective image contains one coordinate line in place of Z,
and off it is isomorphic to the original complement by the product
coordinates. This proves the pinched formula by additivity.

The m fibers and the genus growing with m make the next two lower
coefficients simultaneously arbitrarily negative without changing
the leading pair. Iterating the cone moves this pair to any desired
dimension. Subtract such a block from a target, after removing copies
of ordinary projective space to make the target monic. The remainder
satisfies the conditions in one lower dimension and is realized by
induction. The subtraction is only an algorithm for choosing components.
Every final geometric operation is an actual projective construction.
-/

namespace OMA.S_mo_82594
noncomputable section
open Polynomial Finset
open scoped Classical

/-- A smooth projective term in a resolution presentation. The top
class occurs once. Off-diagonal Hodge types are paired by conjugation. -/
def pureTerm (d : ℕ) (h : ℕ → ℕ → ℕ) : ℤ[X] :=
  X^(2*d) + (∑ i ∈ range d, monomial (2*i) (h i i : ℤ)) +
    ∑ j ∈ range (d+1), ∑ i ∈ range j, monomial (i+j) (2*(h i j : ℤ))

/-- Resolution of components and inclusion-exclusion. One top-dimensional
component is distinguished. Signed corrections in smaller dimension are
unrestricted. This also accepts more numerical tables than geometric ones. -/
def presented (P : ℤ[X]) : Prop :=
  P = 0 ∨ ∃ (n m : ℕ) (h : ℕ → ℕ → ℕ) (d : Fin m → ℕ)
    (z : Fin m → ℤ) (f : Fin m → ℕ → ℕ → ℕ),
    (∀ i, d i ≤ n ∧ (d i = n → 0 ≤ z i)) ∧
    P = pureTerm n h + ∑ i, C (z i) * pureTerm (d i) (f i)

/-- Coefficient conditions in dimension n, including n=0. -/
def shape (n : ℕ) (P : ℤ[X]) : Prop :=
  0 < P.coeff (2*n) ∧ (∀ i, 2*n < i → P.coeff i = 0) ∧
    (∀ k, Even (P.coeff (2*k+1))) ∧ (∀ k, k+1 = n → 0 ≤ P.coeff (2*k+1))

def admissible (P : ℤ[X]) : Prop := P = 0 ∨ ∃ n, shape n P

def curve (g : ℕ) : ℤ[X] := 1 + C (2*(g : ℤ))*X + X^2

/-- A smooth genus-g curve with r pairs of points identified. -/
def nodal (g r : ℕ) : ℤ[X] := curve g - C (r : ℤ)

/-- Replace the union of a smooth bisection and m general fibers
of C_g × P¹ by one projective line through a finite linear projection.
The bisection has genus 2g+m-1 and meets each fiber in two points. -/
def pinched (g m : ℕ) : ℤ[X] :=
  curve g * curve 0 - (curve (2*g+m-1) +
    C (m : ℤ) * (curve 0 - C 2)) + curve 0

def cone (P : ℤ[X]) : ℤ[X] := 1 + X^2 * P

/-- Finite geometric recipes, with addition only for disjoint union.
Every generator is projective. A cone is the projective cone. -/
inductive Recipe : ℤ[X] → Prop
  | empty : Recipe 0
  | point : Recipe 1
  | nodes (g r : ℕ) : Recipe (nodal g r)
  | surface (g m : ℕ) (h : 2*g+1 ≤ m) : Recipe (pinched g m)
  | join {P Q : ℤ[X]} : Recipe P → Recipe Q → Recipe (P+Q)
  | vertex {P : ℤ[X]} : Recipe P → Recipe (cone P)

theorem main :
    (∀ P : ℤ[X], presented P → admissible P) ∧
    (∀ P : ℤ[X], Recipe P ↔ admissible P) ∧
    (∀ P : ℤ[X], presented P → Recipe P) ∧
    (∀ j : ℕ, Recipe (nodal 0 (j+3)) ∧
      (∀ k, (nodal 0 (j+3)).coeff (2*k+1) = 0) ∧
      (nodal 0 (j+3)).eval 1 = -((j : ℤ)+1)) := by
  sorry

end
end OMA.S_mo_82594
