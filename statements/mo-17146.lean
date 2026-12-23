import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# Outer signs, failure of shifted positivity and sharp surface bounds

Source: https://mathoverflow.net/questions/17146 (Allen Knutson)
Credit: @Cameron-Lyons (Codex)

Use signed compact-support virtual Hodge numbers e(p,q). The polynomial
P records the diagonal e(i,i) as coefficients of X^i, with X = uv.
This gives (X-1)^n for the torus, matching the author's clarification.
Take varieties irreducible and anticanonical divisors effective, possibly
empty. We prove universal outer signs, arbitrarily negative shifted
coefficients in every degree below the top simultaneously, and two-sided
unboundedness of every linear functional seeing even one interior
diagonal coefficient. On surfaces we determine all universal lower bounds,
separately for nonempty boundary and for arbitrary boundary.

Here is the geometric dictionary for the presentation used below. These
geometric identifications are supplied in prose. Lean treats the signed
presentations, local coordinate changes, polynomial families, unboundedness,
and the numerical resolution argument and endpoint criterion.

Resolve a projective compactification to a smooth projective Y, and take
a common dense open with the input. By additivity the remainder is an
integer combination of smaller smooth projectives, by induction on
dimension. The term for Y is the signed ordinary Hodge number by purity.
Thus every input has a presentation as in the first clause, with top
coefficient one. No smoothness of the open is required.

Use H = O(1) on the bundle of lines of a split rank n bundle of total
degree b over the projective line, and F a fiber. The relative Euler
sequence gives -K = nH+(b+2)F. In rank n ≥ 3 take degrees na,a,0,...,0.
The divisor y^n = x z^(n-1) in the first three coordinates has class
nH+naF and is reduced by primitivity and linearity in x. Add a+2
distinct fibers, including infinity. Over the remaining base the bundle
trivializes. At z=1 the complement is a unit times affine (n-2)-space
by the displayed chart with r=n-3. At z=0 set y=1 to obtain affine
(n-2)-space. This is the formula for fiber, hence cusp. In rank two
use degrees a,0, twice the section y=0 and a+2 fibers. Its open fiber
is the affine line. Only this two-dimensional case uses a nonreduced
divisor. An alternative in dimension two with reduced Weil divisor,
for a ≥ 1, is the weighted plane of weights 1,1,a with a+2 distinct
lines in the first two coordinates. For lines in rank three use degrees
a,0,0 and yz(y-z)=0 plus a+2 fibers. The fiber complement projects by
[y:z] as an affine line bundle over a three-punctured projective line.

For pointsBlown start in projective m-space. For m=2 remove a cuspidal
cubic, whose normalization is bijective and an isomorphism off the cusp.
For m ≥ 3 remove y^(m-1) z^2 = x^m w, reduced of degree m+1. When
x=1 subtract the graph from w. When x=0 set y=1 and require z nonzero.
This gives the two summands with factor X-1. Blow up a distinct smooth
boundary points for m=2, or a distinct points on x=y=0, z=1 for m ≥ 3.
The displayed dilation identity with index m-2 gives multiplicity m-1
and leading form y^(m-1). The strict transform is anticanonical by the
blowup formula. Each exceptional complement is affine (m-1)-space.
Products with projective lines with two marked points give the torus
factors. These polynomials come from strata of Tate type, so the products
compute exactly the diagonals as well as the full E-polynomials.

For the surface assertion resolve X minimally by Y and write
K_Y+B = pullback(K_X+D), using compatible canonical divisors. The
divisor B is integral. Adjunction and minimality give K_Y.E ≥ 0 on
exceptional curves. Thus B.E ≤ 0 there. The exceptional matrix is
negative definite with nonnegative off-diagonal entries, so B is
effective (intersect with its negative part). A zero-coefficient
exceptional curve meets no positive one, hence over each singularity
either all coefficients are positive or all are zero. In the latter
case adjunction gives a tree of rational (-2)-curves by negative
definiteness, with constant coefficient one. A fiber meeting the
strict boundary has positive coefficients throughout.

Let c count connected components of the reduced support, v the number
of irreducible components and g the sum of normalization genera. Let r
sum branches minus one at singular points of the support. Restoring e
interior singularities with positive exceptional fibers gives constant
1-v+r+e by additivity. Each such fiber is a whole component, so e ≤ c,
strictly if D is nonempty. Gluing gives v ≤ r+c. Normalization and
delta ≥ branches minus one give g+r+c-v ≤ h^1(O_Bred) ≤ h^1(O_B).
The divisor sequence with O(-B)=K_Y and duality bound the latter by
q(Y)+1. If B is empty the constant is one directly.

Otherwise Y has Kodaira dimension minus infinity, hence is rational
or ruled. In the rational case the same sequence gives h^0(O_B)=1.
In the irrational ruled case push B to a minimal ruled model. Fiber
degree two gives a horizontal component of genus at least q(Y), and
at most two horizontal components. Every vertical fiber meets one.
Blowing back up preserves connected-component count since the new
boundary is the total transform minus the exceptional curve. At a
point of multiplicity one the support is smooth, and at higher
multiplicity the exceptional curve joins the strict transforms.
This proves c ≤ 2 and g ≥ q(Y), giving all inputs of graphBound.

The lower endpoint is the product of an elliptic curve with the
punctured affine line. The upper endpoint for nonempty D is the torus.
For unrestricted D use the quartic surface WXYZ = X^4+Y^4+Z^4 with
D empty. The gradient vanishes only at the vertex so the surface is
normal and adjunction gives trivial canonical class. Projection from
the vertex gives the graph over the two-torus and twelve affine lines
over the three coordinate lines, four on each. Restore the vertex.
These examples explain all tests, including the two distinct maxima.
-/

namespace OMA.S_mo_17146
noncomputable section
open Polynomial Finset
open scoped Classical

/-- Compact-support virtual Hodge numbers in a resolution presentation.
A piece is smooth projective. h stores ordinary Hodge numbers. -/
structure Piece where
  dim : ℕ
  h : ℕ → ℕ → ℕ

def term (Z : Piece) (p q : ℕ) : ℤ :=
  if p ≤ Z.dim ∧ q ≤ Z.dim then (-1 : ℤ)^(p+q) * Z.h p q else 0

def virtualH {ι : Type} [Fintype ι] (Y : Piece) (Z : ι → Piece)
    (s : ι → ℤ) (p q : ℕ) : ℤ :=
  term Y p q + ∑ i, s i * term (Z i) p q

/-- Pairs of degrees in a projective bundle of lines over the projective line.
Coordinates on summands of degree b have divisor class (1,b). -/
def anti (n b : ℕ) : ℕ × ℕ := (n,b+2)

def fiber (n : ℕ) : ℝ[X] :=
  if n = 2 then X else X^(n-2)*(X-1) + X^(n-2)

/-- Remove a relative cusp and a+2 fibers, using a double section in rank two. -/
def cusp (n a : ℕ) : ℝ[X] :=
  ((1+X) - C ((a : ℝ)+2)) * fiber n

/-- Three concurrent relative lines in rank three. -/
def lines (a : ℕ) : ℝ[X] :=
  ((1+X) - C ((a : ℝ)+2)) * X * ((1+X)-3)

/-- Blow up a points of multiplicity m-1, with a single supporting tangent
hyperplane. The exceptional open is affine space of dimension m-1. -/
def pointsBlown (m a : ℕ) : ℝ[X] :=
  (if m = 2 then X^2 else (X-1)*(X^(m-1) + X^(m-2))) +
    C (a : ℝ) * X^(m-1)

/-- Explicit anticanonical complements of total dimension n.
The last factors are algebraic tori. -/
def examples (n : ℕ) (P : ℝ[X]) : Prop :=
  (∃ m a : ℕ, 2 ≤ m ∧ m ≤ n ∧ P = pointsBlown m a * (X-1)^(n-m)) ∨
  (∃ m a : ℕ, 2 ≤ m ∧ m ≤ n ∧ (m = 2 → n = 2) ∧ P = cusp m a * (X-1)^(n-m)) ∨
  (∃ a : ℕ, 3 ≤ n ∧ P = lines a * (X-1)^(n-3))

abbrev Weight := ℝ[X] →ₗ[ℝ] ℝ

/-- On the minimal resolution, v normalized components of the full
anticanonical divisor are glued with a total loss of r points.
Restore e interior noncanonical singularities. -/
def constantTerm (v r e : ℕ) : ℝ := 1 - (v : ℝ) + r + e

def surface (b t : ℝ) : ℝ[X] := X^2 + C b * X + C t

/-- The extremizers have constant term -1, 1 and 2 respectively.
Take the product of an elliptic curve with the punctured line, the
two-dimensional torus, and the quartic WXYZ = X⁴+Y⁴+Z⁴. -/
def surfaceTests (properOpen : Bool) (P : ℝ[X]) : Prop :=
  examples 2 P ∨ P = (X+1)*(X-1) ∨ P = (X-1)^2 ∨
  (properOpen = false ∧ P = (X-1)^2 + C 12 * X + 1)

def upper (properOpen : Bool) : ℝ := if properOpen then 1 else 2

/-- The affine chart z=1 of the complement of y^n=x z^(n-1).
The trailing r coordinates are free. -/
abbrev Chart (n r : ℕ) :=
  {p : ℂ × ℂ × (Fin r → ℂ) // p.2.1 ^ n ≠ p.1}

theorem main :
    (∀ (ι : Type) [Fintype ι] (Y : Piece) (Z : ι → Piece) (s : ι → ℤ),
      Y.h Y.dim Y.dim = 1 → (∀ i, (Z i).dim < Y.dim) →
      virtualH Y Z s Y.dim Y.dim = 1 ∧
        ∀ q ≤ Y.dim, 0 ≤ (-1 : ℤ)^(Y.dim+q) * virtualH Y Z s Y.dim q ∧
          0 ≤ (-1 : ℤ)^(q+Y.dim) * virtualH Y Z s q Y.dim) ∧
    (∀ n a : ℕ, (n,n*a) + (0,a+2) = anti n (n*a+a)) ∧
    (∀ n r, ∃ e : Chart n r ≃ ℂˣ × ℂ × (Fin r → ℂ),
      (∀ p, ((e p).1 : ℂ) = p.val.1 - p.val.2.1 ^ n ∧ (e p).2 = p.val.2) ∧
      ∀ q, (e.symm q).val = ((q.1 : ℂ) + q.2.1 ^ n, q.2)) ∧
    (∀ (m : ℕ) (x y z w u t : ℂ),
      (t*y)^(m+1) * (1+t*z)^2 - (t*x)^(m+2)*(w+t*u) =
        t^(m+1)*(y^(m+1)*(1+t*z)^2 - t*x^(m+2)*(w+t*u))) ∧
    (∀ n ≥ 2, ∀ B : ℝ, ∃ a : ℕ, examples n (cusp n a) ∧
      (cusp n a).coeff n = 1 ∧
      ∀ i < n, ((cusp n a).comp (X+1)).coeff i < B) ∧
    (∀ n ≥ 2, ∀ L : Weight, (∃ k : ℕ, 0 < k ∧ k < n ∧ L (X^k) ≠ 0) →
       ∀ B : ℝ, (∃ P, examples n P ∧ L P < B) ∧ (∃ P, examples n P ∧ B < L P)) ∧
    (∀ (v r e c q g : ℕ), c ≤ 2 → v ≤ r+c → e ≤ c → q ≤ g →
      g+r+c ≤ q+1+v →
      -1 ≤ constantTerm v r e ∧ constantTerm v r e ≤ 2 ∧
        (e < c → constantTerm v r e ≤ 1)) ∧
    (∀ (o : Bool) (L : Weight) (B : ℝ),
      ((∀ P, surfaceTests o P → B ≤ L P) ↔
        (L X = 0 ∧ B ≤ L (surface 0 (-1)) ∧ B ≤ L (surface 0 (upper o)))) ∧
      ((∀ P, surfaceTests o P → B ≤ L P) →
        ∀ b t, -1 ≤ t → t ≤ upper o → B ≤ L (surface b t))) := by
  sorry

end
end OMA.S_mo_17146
