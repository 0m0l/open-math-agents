import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Algebra.Rat

/-!
# Nodes cut out on a very general surface by a smooth surface of smaller degree

Source: https://mathoverflow.net/questions/327539 (user130022 and clarification).
Credit: @Cameron-Lyons (Codex)

Over ℂ the number of nodes is at most choose(m+3,3) − 1, where
m = d' is the degree of the second surface. This is strictly
below the arithmetic genus throughout the requested range. In
fact, all the distinct singular points impose independent conditions
on forms of degree m. Even the assumptions of irreducibility and
ordinary nodes can be dropped for this count of distinct points.

## Translation

A multiset of r indices parametrizes a monomial in N variables
of degree r, with multiplicities. Thus Forms is the full coefficient
space, and value evaluates a form on a homogeneous representative.
The differential is the usual first variation via dual numbers.

VeryGeneral gives an explicit exceptional set. On a fixed projective
coefficient chart, normalize its distinguished coefficient to one.
The remaining entries avoid every nonzero rational polynomial.
These excluded loci, after homogenization, and the complement of
the chart are countably many proper closed sets. Allowing any
such chart suffices. The condition is invariant under changing
the equation by a nonzero factor and is independent of g.

Smooth is the homogeneous Jacobian criterion. Irred uses the
hypersurface test for irreducibility of the underlying projective
zero set. In a decomposition into two proper closed subsets, choose
for each one a homogeneous equation vanishing there but not on the
whole intersection. Conversely a product as in Irred gives such a
cover if neither factor vanishes on the entire intersection.

Since g is smooth, dg is nonzero at each common projective point.
Thus singularity of the complete intersection is exactly df = a dg
for some a. This tests rank on the affine cone, equivalently in a
projective chart since both differentials kill the radial direction.
The set locus counts those projective points once each.

For the clarification about nodality take the chart with coordinate i
held at its nonzero value. The tangent plane of g there has dimension
two. The linear part of f − a g at x is zero. On the smooth surface
g = 0 its quadratic term is the restriction of the ambient quadratic
term to that plane, since higher terms in a parametrization have
no linear term of f − a g to act on. An ordinary node means exactly
that this binary quadratic has nonzero discriminant. This is tested
on two tangent vectors u and v, automatically independent if the
discriminant is nonzero. Under Nodal the set locus is the node set.

## Proof

Choose finitely many distinct contacts with representatives x_j
and write df = a_j dg there. Normalize f as above. For any
degree-d form p, take a rational derivation D of ℂ which sends
the coefficient vector of f to p − p_t f, with t the normalized
index. Such D exists by extending the independent entries to a
transcendence basis, prescribing partials there and extending across
the separable algebraic extension. Apply D to both equations at
each x_j, allowing g and the x_j to vary as well. The two chain
rules cancel the moving-point terms and give

    p(x_j) = a_j (Dg)(x_j),

where Dg differentiates coefficients only. Thus the evaluation rank
in degree d cannot exceed that in degree m.

Rescale the points into one affine chart L = 1. Ranks are unchanged.
Multiplication by L nests the evaluation spaces, so those in degrees
m and m+1 agree. The degree-m space contains 1 and is stable under
multiplication by each coordinate. Products of affine linear functions
separating one point from each of the others give the indicator
functions. Hence the evaluation map is onto. Its kernel contains g,
a nonzero form, so every such finite set has fewer elements than the
number of monomials. This also proves finiteness of the full locus.

For d ≥ 5 and 3 ≤ m < d, use (m+2)(m+3) ≤ 3m(m+1),
m+1 ≤ d and m+1 ≤ d+m−4 to compare with 1+dm(d+m−4)/2.

For perspective, Xi Chen, Some remarks on the Severi varieties of
surfaces in P³, Theorem 1.1 (https://doi.org/10.1155/S0161171201020178),
gives existence of regular components in the range m < d. The
universal upper bound here uses smoothness of the cutting surface at
the nodes. For singular cutters see the cone in Chiantini–Ciliberto,
On the Severi varieties of surfaces in P³, Example 1.1
(https://arxiv.org/abs/math/9802009). At singular points of the
cutter on smooth X the relation df = a dg is impossible.
-/

namespace OMA.S_mo_327539
noncomputable section
open scoped Classical
open Module



/-- One coefficient for each monomial of homogeneous degree r. -/
abbrev Forms (N r : ℕ) := Sym (Fin N) r → ℂ

def mon {R : Type} [CommSemiring R] {N r : ℕ} (t : Sym (Fin N) r) (x : Fin N → R) : R :=
  ((t : Multiset (Fin N)).map x).prod

def value {N r : ℕ} (f : Forms N r) (x : Fin N → ℂ) : ℂ :=
  ∑ t, f t * mon t x

def epsPair (a b : ℂ) : DualNumber ℂ := (a,b)

/-- The coefficient of ε in f(x+εz), with ε²=0. -/
def differential {N r : ℕ} (f : Forms N r) (x z : Fin N → ℂ) : ℂ :=
  ∑ t, f t * (mon (R := DualNumber ℂ) t (fun i => epsPair (x i) (z i))).snd

def Contact {N d m : ℕ} (f : Forms N d) (g : Forms N m) (x : Fin N → ℂ) : Prop :=
  value f x = 0 ∧ value g x = 0 ∧
    ∃ a : ℂ, ∀ z, differential f x z = a * differential g x z

/-- Dependence in the direction df = a dg includes every singular point
    of the complete intersection where g defines a smooth hypersurface. -/
def locus {N d m : ℕ} (f : Forms N d) (g : Forms N m) :
    Set (Projectivization ℂ (Fin N → ℂ)) :=
  {p | ∃ (x : Fin N → ℂ) (hx : x ≠ 0), Projectivization.mk ℂ x hx = p ∧ Contact f g x}

def evaluate {N : ℕ} {J : Type} (x : J → Fin N → ℂ) (r : ℕ) :
    Forms N r →ₗ[ℂ] (J → ℂ) where
  toFun f j := value f (x j)
  map_add' f g := by ext; simp [value,add_mul,Finset.sum_add_distrib]
  map_smul' a f := by ext; simp [value,mul_assoc,Finset.mul_sum]

/-- A very general representative in a projective coefficient chart.
    Only the ratios other than the normalized entry are independent. -/
def Generic {N r : ℕ} (f : Forms N r) : Prop :=
  ∃ t, f t = 1 ∧ AlgebraicIndependent ℚ (fun u : {u // u ≠ t} => f u.val)

/-- Rescaling an equation does not affect genericity of its projective class. -/
def VeryGeneral {N r : ℕ} (f : Forms N r) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ Generic (c • f)

def Smooth {N r : ℕ} (f : Forms N r) : Prop :=
  f ≠ 0 ∧ ∀ x, x ≠ 0 → value f x = 0 → ∃ z, differential f x z ≠ 0

def OnBoth {d m : ℕ} (f : Forms 4 d) (g : Forms 4 m) (x : Fin 4 → ℂ) : Prop :=
  x ≠ 0 ∧ value f x = 0 ∧ value g x = 0

/-- The nonempty intersection lies in a union of two hypersurfaces
    only if it lies entirely in one of them. -/
def Irred {d m : ℕ} (f : Forms 4 d) (g : Forms 4 m) : Prop :=
  (∃ x, OnBoth f g x) ∧ ∀ (r s : ℕ) (p : Forms 4 r) (q : Forms 4 s),
    (∀ x, OnBoth f g x → value p x * value q x = 0) →
    (∀ x, OnBoth f g x → value p x = 0) ∨ (∀ x, OnBoth f g x → value q x = 0)

/-- Coefficient of T² in the line restriction. -/
def second {r : ℕ} (f : Forms 4 r) (x z : Fin 4 → ℂ) : ℂ :=
  ∑ t, f t * (mon (R := Polynomial ℂ) t
    (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (z i))).coeff 2

/-- On a transverse affine slice, the quadratic term of F - aG
    on the tangent plane of G has nonzero binary discriminant. -/
def Ordinary {d m : ℕ} (f : Forms 4 d) (g : Forms 4 m) (x : Fin 4 → ℂ) : Prop :=
  ∃ (i : Fin 4) (a : ℂ) (u v : Fin 4 → ℂ), x i ≠ 0 ∧ u i = 0 ∧ v i = 0 ∧
    (∀ z, differential f x z = a * differential g x z) ∧
    differential g x u = 0 ∧ differential g x v = 0 ∧
    let Q := fun z => second f x z - a * second g x z
    (Q (u + v) - Q u - Q v)^2 ≠ 4 * Q u * Q v

def Nodal {d m : ℕ} (f : Forms 4 d) (g : Forms 4 m) : Prop :=
  ∀ x, x ≠ 0 → Contact f g x → Ordinary f g x

theorem main :
    ∀ (d m : ℕ), 5 ≤ d → 3 ≤ m → m < d →
    ∀ (f : Forms 4 d) (g : Forms 4 m), VeryGeneral f → Smooth f → Smooth g →
    Irred f g → Nodal f g →
    (locus f g).Finite ∧ (locus f g).ncard ≤ (m+3).choose 3 - 1 ∧
    (m+3).choose 3 - 1 < 1 + d*m*(d+m-4)/2 := by
  sorry

end
end OMA.S_mo_327539
