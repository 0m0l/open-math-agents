import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# A cuspidal double cover that loses the diminished base locus

Source: https://mathoverflow.net/questions/282201 (Joaquín Moraga)
Credit: @Cameron-Lyons (Codex)

The answer to the equality question is no, even for an integral
projective Gorenstein surface over the complex numbers. The normalization
is smooth and the curve in question is both the conductor support and
the support of relative Kähler differentials. We use the coordinate
form of an explicit counterexample. Below are the construction and the
identifications with the geometric objects.

## The four charts

Use the Hirzebruch surface F₄ with negative section S and ruling fiber F.
In the usual two gradings x,y have degree F, u has degree S and v has
degree S+4F. Delete x=y=0 and u=v=0. Equivalently, over the x-chart the
ordinary base parameter is t=y/x and the fiber coordinate on u ≠ 0 is
V=v/(u x⁴). Use 1/V on the other fiber chart. On changing base chart
the parameters are 1/t and V/t⁴. This describes a projective line
bundle with S given by u=0, S²=-4.

Put G = v³ + (x¹²+y¹²)u³. For e=0,1 use the monic double cover

    w² = u^(2e+1) G                 deg w = (2+e) S + 6 F.

These are finite flat, hence projective, surfaces. Call the first Y
and the second X. They are hypersurfaces locally and thus Gorenstein.
The morphism Y → X is z = u w, where z denotes the odd variable on X.
Normalize x or y, and u or v, to 1. In either base chart the two
radicands for Y are V³+t¹²+1 on u=1 and U(1+(t¹²+1)U³) on v=1,
where U denotes the local representation of u. These give awayS and
nearS. For X they are multiplied by 1 and U², respectively. The
affine rings embed into a common quadratic function field on each
chart, and agree on the dense open u ≠ 0. In particular the surfaces
are integral.

The Jacobian test on u=1 and at U=0 shows Y is smooth. The map is
finite, since both algebras are finite over the base, and birational,
so it is the normalization. NormalizationChart also computes this
directly in every chart. For a squarefree radicand a, trace and norm
show that an integral generic element r+s√a has r and a s² in the base
UFD. A reduced denominator of s would have its square dividing a,
so s belongs to the base too. The singular model includes exactly
the elements whose odd coefficient is divisible by u. Testing products
against 1 and w computes the conductor u O_Y.

The map is an isomorphism where u is invertible. The quotient by the
smaller algebra is the base modulo u as a module. Over each point
of S there is just one point in each cover. This proves that the
nonnormal locus is the reduced curve D over S in X. Its reduced inverse
image C is nonempty. At every point of C, the differential dw relative
to X is subject to 2w dw = u dw = 0, so its fiber is one-dimensional.
Equivalently one can vary w in dual numbers keeping the entire image
fixed, precisely the test ramified. Thus the ramification support is C.
Also the pullback of S on Y is 2C, by the equation with G a unit there.

## Canonical sheaves and sections

The canonical sheaf of the base has weight -2S-6F (also immediate
from the two coordinate changes). For a double cover with odd variable
of weight L the canonical sheaf is the pullback of K_base + L. Indeed
in the total space of L the canonical bundle has weight K_base - L
and the equation has weight 2L, so hypersurface adjunction gives this
formula even on X. In coordinates the functional taking the odd
coefficient gives a free generator of the relative dual, by PerfectDual.
Multiplying by the Jacobian of the two base coordinates gives the
canonical transition factors. On u=1 the base change contributes
(-t⁻⁶)t⁶ = -1. On inverting V the factor is (-V⁻²)V^(2+e) = -V^e.
These changes generate the chart transitions on the dense overlap,
and the identities of rational frames suffice. Hence both calculations
give e S pulled back to the cover. In particular K_Y is trivial and
K_X has the nonzero section u. The latter is effective, so pseudoeffective.

Every section of the pullback of aS+bF is uniquely a sum of an even
and an odd part since the cover algebra is O ⊕ O(-L). In homogeneous
coordinates use x^i y^j u^r v^s w^t, t = 0 or 1. On the overlap the
four exponents i,j,r,s may be integers. Homogeneity fixes the two
displayed weights in allowedOn. On each chart the exponents of the two
coordinates not inverted must be nonnegative. There is no cancellation
because functions on that chart have unique expansions in the two free
generators over a polynomial ring. Intersecting the four spaces gives
exactly all nonnegative exponents, with the same weights. The theorem
computes the evaluation image gluedValues of this intersection.

For a,b nonnegative a point with u ≠ 0 always has a nonvanishing
section, by using u^a and a base coordinate to the b-th power. At
u=0, w=0 too. Only terms with s=a, t=r=0 could survive. One survives
exactly when b ≥ 4a. This calculates the base locus in every such
degree on both covers.

## Arbitrarily small positive twists

For h>0 and k>4h the pullback H of hS+kF is ample. On F₄ this follows
for instance from S+4F generated by v and u times the binary quartics,
and F generated by x,y. The resulting product map has finite fibers
since the second system sees the base and the first embeds each fiber.
Pull back the ample bundle of bidegree (h,k-4h) and use finiteness.

Use the union of the stable base loci of K+(l/m)H over positive
rational l/m to compute the diminished base locus. This agrees with
using arbitrary ample perturbations, since one can subtract a small
positive rational multiple of H from any ample class, leaving an ample
class, and adding an ample divisor can only shrink stable base loci.
For rational divisors it suffices to intersect over all positive
multiples clearing a chosen denominator, by powering sections.

On X the curve D is precisely the stable base locus when
l k < 4(m + l h), and otherwise the stable base locus is empty.
The strict inequality holds for all sufficiently small positive l/m.
On Y it never holds with m replaced by zero. Thus the diminished
loci are D on X and empty on Y, while C is nonempty. In particular
for h=1,k=5 the threshold is exactly 4, with empty locus at equality.
-/

namespace OMA.S_mo_282201
noncomputable section
open scoped Classical
open Polynomial
variable {R K : Type} [CommRing R] [Field K]

/-- A double cover of an affine chart. The last coordinate squares to a. -/
abbrev Cover (a : R) := QuadraticAlgebra R a 0

/-- Pullback from the singular chart, z ↦ u w. -/
def pull (a u : R) (b : Cover (u^2 * a)) : Cover a := ⟨b.re, u * b.im⟩

/-- Restriction of a cover to the generic point of the base. -/
def generic [IsDomain R] (a : R) (b : Cover a) :
    Cover (algebraMap R (FractionRing R) a) :=
  ⟨algebraMap R _ b.re, algebraMap R _ b.im⟩

/-- No pointwise tests here. We compute the integral closure in the common
function field and the full conductor ideal. Integrality may be tested
over the base since the lower cover is finite over it. -/
def NormalizationChart [IsDomain R] (a u : R) : Prop :=
  IsDomain (Cover a) ∧ IsDomain (Cover (u^2 * a)) ∧
  Function.Injective (pull a u) ∧
  (∀ r s, pull a u (r + s) = pull a u r + pull a u s) ∧
  (∀ r s, pull a u (r * s) = pull a u r * pull a u s) ∧
  pull a u 1 = 1 ∧
  Function.Injective (generic a) ∧
  (∀ q : Cover (algebraMap R (FractionRing R) a), q ≠ 0 → IsUnit q) ∧
  (∀ q, ∃ r s, s ≠ 0 ∧ q * generic a (pull a u s) = generic a (pull a u r)) ∧
  (∀ q, IsIntegral R q ↔ ∃ b, generic a b = q) ∧
  ∀ b : Cover a, (∀ c, b * c ∈ Set.range (pull a u)) ↔
    algebraMap R (Cover a) u ∣ b

/-- For the relative dualizing module, the functional extracting the
odd coordinate freely generates the full dual under multiplication. -/
def PerfectDual (a : R) : Prop :=
  ∀ L : Cover a →ₗ[R] R, ∃! b : Cover a, ∀ c, L c = (b * c).im

/-- Fiber coordinates over (x:y). The weights of u and v are (1,0)
and (1,4). The last coordinate has weight (2+e,6), with e=0 on the
normalization and e=1 on the singular surface. -/
structure Coord (K : Type) where
  x : K
  y : K
  u : K
  v : K
  w : K

def branch (p : Coord K) : K :=
  p.u * (p.v^3 + (p.x^12 + p.y^12)*p.u^3)

def valid (e : ℕ) (p : Coord K) : Prop :=
  (p.x ≠ 0 ∨ p.y ≠ 0) ∧ (p.u ≠ 0 ∨ p.v ≠ 0) ∧
  p.w^2 = p.u^(2*e) * branch p

def nu (p : Coord K) : Coord K := {p with w := p.u * p.w}

/-- Existence of a nonconstant lift over a fixed image into dual numbers.
The base is fixed since the map is over the ruled surface. -/
def ramified (p : Coord K) : Prop :=
  ∃ d : K, d ≠ 0 ∧
    (⟨p.w,d⟩ : Cover (0:K))^2 = ⟨branch p,0⟩ ∧
    (⟨p.u,0⟩ : Cover (0:K)) * ⟨p.w,d⟩ = ⟨(nu p).w,0⟩

/-- All monomials in degree (a,b) in the standard free basis 1,w. -/
def monomials (e a b : ℕ) (K : Type) [Field K] : Set (Coord K → K) :=
  {f | ∃ i j r s t : ℕ, t ≤ 1 ∧ r + s + (2+e)*t = a ∧
    i + j + 4*s + 6*t = b ∧
    f = fun p => p.x^i * p.y^j * p.u^r * p.v^s * p.w^t}

def fixed (e a b : ℕ) (p : Coord K) : Prop :=
  ∀ f ∈ Submodule.span K (monomials e a b K), f p = 0

/-- Test K + (l/m) H on all multiples clearing the denominator.
H is the pullback of h S + k F, h > 0 and k > 4h.
The canonical weight is (2+e,6) - (2,6). -/
def stable (e h k m l : ℕ) (p : Coord K) : Prop :=
  ∀ n : ℕ, 0 < n → fixed e (n * (m * e + l * h)) (n * (l * k)) p

def diminished (e h k : ℕ) (p : Coord K) : Prop :=
  ∃ m l : ℕ, 0 < m ∧ 0 < l ∧ stable e h k m l p

def polynomial12 (K : Type) [Field K] : K[X] := X^12 + 1

/-- The two fiber charts, identical over either standard base chart. -/
def nearS (K : Type) [Field K] : Polynomial (K[X]) :=
  X * (1 + C (polynomial12 K) * X^3)

def awayS (K : Type) [Field K] : Polynomial (K[X]) :=
  X^3 + C (polynomial12 K)

/-- On u = 1 the normal model is w² = v³ + t¹² + 1. On v = 1 and
u = 0 the u-derivative of u + (t¹² + 1)u⁴ is 1. -/
def jacobianTest (K : Type) [Field K] : Prop :=
  (∀ v w t : K, w^2 = v^3 + (t^12 + 1) →
    2*w ≠ 0 ∨ 3*v^2 ≠ 0 ∨ 12*t^11 ≠ 0) ∧
  ∀ u t : K, u = 0 → 1 + 4*(t^12+1)*u^3 ≠ 0

/-- On the overlap invert x,y,u,v. The odd coordinate is never inverted.
Exponent vectors are ordered x,y,u,v,w. -/
abbrev Expo := ℤ × ℤ × ℤ × ℤ × ℕ

def allowedOn (e a b : ℕ) (flipBase flipFiber : Bool) : Set Expo :=
  {d | d.2.2.2.2 ≤ 1 ∧
    d.2.2.1 + d.2.2.2.1 + (↑((2+e)*d.2.2.2.2) : ℤ) = (a:ℤ) ∧
    d.1 + d.2.1 + 4*d.2.2.2.1 + 6*(d.2.2.2.2:ℤ) = (b:ℤ) ∧
    0 ≤ (if flipBase then d.1 else d.2.1) ∧
    0 ≤ (if flipFiber then d.2.2.1 else d.2.2.2.1)}

/-- Evaluation on the common regular part, where all exponents are
nonnegative. The linear map is applied only after intersecting. -/
def evaluateTerm (d : Expo) (p : Coord K) : K :=
  p.x^d.1.toNat * p.y^d.2.1.toNat * p.u^d.2.2.1.toNat *
    p.v^d.2.2.2.1.toNat * p.w^d.2.2.2.2

def gluedValues (e a b : ℕ) (K : Type) [Field K] : Submodule K (Coord K → K) :=
  Submodule.map (Finsupp.linearCombination K evaluateTerm)
    (⨅ i : Bool, ⨅ j : Bool, Finsupp.supported K K (allowedOn e a b i j))

/-- Inverting a coordinate with its first-order perturbation. -/
def invertJet (d : Cover (0:K)) : Cover (0:K) :=
  ⟨d.re⁻¹, -d.im / d.re^2⟩

def transition (base : Bool) (t v : Cover (0:K)) :
    Cover (0:K) × Cover (0:K) :=
  if base then (invertJet t, v * (invertJet t)^4) else (t, invertJet v)

/-- Jacobian determinant computed on the two coordinate tangent vectors. -/
def jac (base : Bool) (t v : K) : K :=
  let a := transition base ⟨t,1⟩ ⟨v,0⟩
  let b := transition base ⟨t,0⟩ ⟨v,1⟩
  a.1.im * b.2.im - b.1.im * a.2.im

/-- Multiply the base Jacobian by the transition of the odd coefficient
functional on the double cover. The sign is absorbed by choice of frame. -/
def canonicalTransitions (K : Type) [Field K] : Prop :=
  (∀ d : Cover (0:K), d.re ≠ 0 → d * invertJet d = 1) ∧
  (∀ t v : K, t ≠ 0 → jac true t v * t^6 = -1) ∧
  ∀ (e : ℕ) (t v : K), v ≠ 0 → jac false t v * v^(2+e) = -(v^e)

theorem main :
    ∀ (K : Type) [Field K] [CharZero K],
    jacobianTest K ∧ canonicalTransitions K ∧
    (∀ e a b, gluedValues e a b K = Submodule.span K (monomials e a b K)) ∧
    NormalizationChart (nearS K) X ∧ NormalizationChart (awayS K) 1 ∧
    (∀ a : Polynomial (K[X]), PerfectDual a) ∧
    (∀ q : Coord K, valid 1 q → ∃! p : Coord K, valid 0 p ∧ nu p = q) ∧
    (∃ p : Coord K, valid 0 p ∧ ramified p) ∧
    (∃ q : Coord K, valid 1 q ∧ ¬ fixed 1 1 0 q) ∧
    ∀ p : Coord K, valid 0 p →
      valid 1 (nu p) ∧ (ramified p ↔ p.u = 0) ∧
      (∀ a b : ℕ,
        (fixed 1 a b (nu p) ↔ p.u = 0 ∧ b < 4*a) ∧
        (fixed 0 a b p ↔ p.u = 0 ∧ b < 4*a)) ∧
      ∀ h k : ℕ, 0 < h → 4*h < k →
        (∀ m l : ℕ, 0 < m → 0 < l →
          (stable 1 h k m l (nu p) ↔ p.u = 0 ∧ l*k < 4*(m+l*h)) ∧
          ¬ stable 0 h k m l p) ∧
        (diminished 1 h k (nu p) ↔ p.u = 0) ∧
        ¬ diminished 0 h k p := by
  sorry

end
end OMA.S_mo_282201
