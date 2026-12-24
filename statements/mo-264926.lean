import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Free
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Flat.Stability
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimeField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hilbert scheme components and the constants of the base field

Source: https://mathoverflow.net/questions/264926 (DCT)
Credit: @Cameron-Lyons (Codex)

Answer for existence in projective space, allowing the ambient
dimension and Hilbert polynomial to vary. Such a component exists
if and only if K contains no algebraically closed subfield. In fact
every r ≥ 7 works in the affirmative case. Examples include the real
numbers, the rationals and every finite field.

We give the explicit open-chart formulation below. In the positive
direction take the components containing the embeddings of a marked
blowup of P³. OrbitCharts gives their open coordinate rings, including
the Gauss chart for the complete embeddings and all principal charts
needed for projections. ChartSplits checks irreducibility, failure after
scalar extension, and the implication for an entire ambient irreducible
component. For the negative direction AllRemain applies to every
affine chart defined over the algebraically closed subfield, with
arbitrary subsequent extensions. The proof of the geometric chart
description follows. The formal calculations use the equations for the
marked configuration over test rings, the numerical marking argument
and the spectra and minimal primes of the charts. The blowup,
deformation and Hilbert functor identifications are made here.

## Field criterion

An algebraically closed subfield contains an algebraic closure of the
prime field. Otherwise choose a missing element a in the algebraic
closure of the prime field inside an algebraic closure of K. Its
minimal polynomial over the prime field is separable. Clear denominators
in characteristic zero or lift coefficients in positive characteristic
to obtain an integer polynomial p with a as a simple root. Put L=K(a).
The extension is finite separable and nontrivial.

## A configuration over L

Use a finite set S of constants containing 0,1,a and all intermediate
values in a computation of p(a). Constants use sums of 1 and -1,
and the latter is fixed by its sum with 1. Repeated values are one
label. In the plane of fourth coordinate zero put the points
  P(x,y)=[x:y:1:0], D(m)=[1:m:0:0], N=[0:1:0:0]   (x,y,m in S).
Add W=[0:0:0:1] and J=[1:1:1:1]. Take the infinity line, all verticals
and horizontals through the grid, the line WJ and all joins required
by Marked. A slope incidence means P(u,v) is on the join of P(x,y)
to D(m) if y+(u-x)m=v. Use each line only once. Mark every pairwise
intersection of distinct lines as a point if not already marked.
There are finitely many and they are L-rational.

The coordinate vertices and J are a projective frame. They can be
normalized uniquely even over the dual numbers by inverting a basis
matrix and rescaling its columns by unit coordinates. After this
normalization the equations Marked hold in local affine charts.
In particular the grid stays in the original plane. The point
P(1,1) is fixed by the line WJ. Directions and the two sets of
coordinates are the same function f on S, as seen from the origin,
P(1,m) and the diagonal. Slope one gives addition, slope y from
the origin gives multiplication by y. Hence p(f(a))=0 and all other
values are polynomials in f(a). A square-zero change of a vanishes
by the nonzero derivative, also in positive characteristic. Thus
the configuration is infinitesimally rigid up to projectivity.
The extra intersection points have no freedom since their lines are
fixed and distinct. FrameTest says that a projectivity respecting
labels is the identity in these coordinates, so it cannot change a.

## Passing from the configuration to a smooth threefold

Blow up all marked points in P³ and then all strict transforms of the
lines. The latter are disjoint since all intersections have been
blown up and intersecting lines have distinct tangent directions.
Call the resulting smooth projective threefold B. Here are details
of the deformation calculation, so no universality statement about
components is needed. Related blowup methods occur in Vakil,
https://arxiv.org/abs/math/0411469 and Achinger and Zdanowicz,
https://arxiv.org/abs/1606.04027 .

For a blowup b along a smooth center Z of codimension at least two,
b_*O=O and the higher direct images of O vanish. These formulas are
local in smooth coordinates, where the normal model is the total
space of O(-1) over projective space and uses only nonnegative twists.
The differential injects T of the blowup into b^*T with cokernel on
the exceptional divisor the quotient of the pulled back normal bundle
by O(-1), directly in the affine blowup charts. Pushing down gives
the sheaf of vector fields preserving the ideal of Z with no higher
direct images, since O(-1) is acyclic on the fibers and T → N_Z is
surjective as sheaves. This applies also to disjoint centers.

Consequently H¹ of the tangent sheaf upstairs is exactly the space
of first-order deformations of the smooth pair downstairs. Indeed
smooth pairs are locally trivial to first order in adapted coordinates,
the changes of gluing are the indicated ideal-preserving derivations,
and blowing up the local products gives the displayed identification.

Apply this first to the line blowups. The underlying deformation of
the point blowup comes from moving the points, by the same calculation
and H¹(T of P³)=0. Each deformed strict line maps isomorphically onto
a deformed line downstairs. On its special fiber the pullback of
O(1) has degree one, two sections and vanishing H¹. Two lifted
coordinate sections forming a basis give the isomorphism to P¹
over the dual numbers, and the other coordinates are their linear
combinations. At each original incidence the intersection with the
point exceptional divisor is transverse, so it lifts to a section.
Thus the moving line contains the moving point. Conversely the lift
of this line to the point blowup is unique, since the pulled back
point ideal cuts a Cartier divisor. Rigidity of Marked therefore gives
H¹(T_B)=0. Vector fields descend and fix the marked configuration,
so H⁰(T_B)=0 by the frame. Also H¹(O_B)=0 by the blowup formula.

## A polarization which remembers every label

Write H for the hyperplane pullback, E_i for the point exceptionals
and F_j for the line exceptionals. Index both lists from one, and set
  D₀ = d₀ H - ∑ u i E_i - ∑ j F_j
where the coefficients are u times i and respectively j. Take u
sufficiently large, then d₀ sufficiently large. The divisor is ample.
Indeed the negative weighted exceptionals are relatively ample for
each individual blowup of disjoint centers. Apply relative ampleness
for the composite, then twist by a high hyperplane multiple. Now put
D = D₀ + d H for sufficiently large positive d.

The degree D²E_i equals u²i² minus the sum of j² over lines through
the point. The surface is a plane blown up in the indicated directions.
The degree D²F_j equals 2dj plus a term independent of d, by restriction
to the ruled surface, whose ruling fibers have D-degree j. By
MarkingDegrees the point degrees are distinct between 0 and d, and
the line degrees are distinct between d and d². All other prime
divisors G have D²G ≥ d² by H²G ≥ 1 and nefness of H and D₀. One
may let the initial d₀ depend on u, as allowed by the quantifiers.

Embedding by a high common power scales all degrees equally. Thus a
polarized isomorphism between conjugates preserves every label. The
Picard group is free on H and the exceptional classes by the blowup
formula, so H is preserved too. The complete system of H recovers
the map to P³. By FrameTest a polarized isomorphism forces the
images of a to be identical. With identical labels it is the identity
on the dense complement and hence everywhere.

## Actual Hilbert charts

Take a sufficiently high very ample power M with H¹(M)=0 and put
b=h⁰(M)-1 ≥ 7. For the complete embeddings the projective frames
form PGL_(b+1) over L. Its Gauss cell consists of two unipotent
triangular factors and a diagonal factor modulo scalar. Its
coordinate ring is Frames. More generally for fixed r ≥ 7 take
the open set U of (r+1)-tuples of sections giving a closed embedding,
up to simultaneous scalar. This is a nonempty open in projective
space of dimension (r+1)(b+1)-1. Over an algebraic closure the
closure of the secant lines has dimension at most seven and contains
the tangent lines by smoothness. A general projection to P^r avoids
it when r<b. For r≥b one can use a linear inclusion. Geometric
nonemptiness suffices. A nonempty principal affine chart of U over L
has the coordinate ring in EmbeddingCharts.

Regard U as a K-scheme. Its universal embedding gives a morphism to
the Hilbert scheme of P^r over K, in the piece with polynomial χ(M^t).
This morphism is an open immersion. To check it extend the base to
an algebraic closure. We get disjoint copies indexed by the embeddings
of L. The degree and frame arguments above give injectivity on
geometric points. For each such embedding, the Hilbert tangent space
is H⁰ of the normal bundle. The normal sequence and H⁰(T_B)=H¹(T_B)=0
identify it with H⁰ of restricted projective tangent space. The Euler
sequence and H¹(O_B)=0 identify this in turn with the space of tuples
of sections modulo the span of the original tuple. These maps are
exactly the differential of our family. It is an isomorphism.
The source is smooth and the map is quasi-finite, so the target
local dimension at each image of a closed point is at least the
source dimension. Equality with the tangent dimension proves
smoothness there. The map is therefore étale and universally
injective, hence an open immersion. The same applies to the open
subset of complete frames for r=b. Open immersions descend by
faithfully flat base change.

These charts are irreducible over K but become reducible over its
algebraic closure since L splits. The open subset lies in a component,
whose inverse image cannot be irreducible since it has this reducible
nonempty open. Conversely, if k ⊆ K is algebraically closed, the
Hilbert scheme for each polynomial is obtained by base change from k.
On every affine chart of finite type over k, AllRemain proves that
each minimal prime after base change defines a geometrically integral
component. These local conclusions glue, since nonempty overlaps on
an irreducible component remain nonempty after field extension.
See also https://stacks.math.columbia.edu/tag/0364 .
-/

namespace OMA.S_mo_264926
noncomputable section
open scoped Classical
open Polynomial
open scoped TensorProduct

/-- Collinearity of two affine points and the point at infinity [1:m:0]. -/
def incident {R : Type} [CommRing R] (x y u v m : R) : Prop :=
  x * (0 * v - m * 1) - y * (0 * u - 1 * 1) + (u * m - v * 1) = 0

/-- A labelled grid in the normalized projective plane. Vertical and
horizontal lines give (f x,g y). Slopes are the directions [1:d j:0].
Only incidences that already hold in the original grid are imposed. -/
def Grid {E : Type} [Field E] (S : Finset E) {R : Type} [CommRing R]
    (f g d : E → R) : Prop :=
  f 0 = 0 ∧ f 1 = 1 ∧ g 0 = 0 ∧ g 1 = 1 ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, ∀ m ∈ S,
    incident x y u v m → incident (f x) (g y) (f u) (g v) (d m)

/-- The marked root determines all coordinates, including over test rings.
The last clause rules out even infinitesimal motion of the root. -/
def RigidGrid {E : Type} [Field E] (a : E) (p : ℤ[X]) (S : Finset E) : Prop :=
  0 ∈ S ∧ 1 ∈ S ∧ a ∈ S ∧ Grid S id id id ∧
  (∀ y ∈ S, ∃ q : ℤ[X], aeval a q = y ∧
    ∀ (R : Type) [CommRing R] (f g d : E → R), Grid S f g d →
      f y = aeval (f a) q ∧ g y = f y ∧ d y = f y) ∧
  (∀ (R : Type) [CommRing R] (f g d : E → R), Grid S f g d → aeval (f a) p = 0) ∧
  (∀ (R : Type) [CommRing R] (i : E →+* R) (f g d : E → R), Grid S f g d →
    (f a - i a)^2 = 0 → ∀ x ∈ S, f x = i x ∧ g x = i x ∧ d x = i x)

/-- The component question for the topological map induced by passage
to an algebraic closure. Giving components their reduced structures
does not affect this test. -/
def SplitsSomewhere {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (π : Y → X) : Prop :=
  ∃ C ∈ irreducibleComponents X, ¬ IsIrreducible (π ⁻¹' C)

/-- The conclusion for a chart and for any ambient spaces with this
chart and its scalar extension as matching open subsets. -/
def ChartSplits (K Ω A : Type) [Field K] [Field Ω] [Algebra K Ω]
    [CommRing A] [Algebra K A] : Prop :=
  IrreducibleSpace (PrimeSpectrum A) ∧
  ¬ IrreducibleSpace (PrimeSpectrum (Ω ⊗[K] A)) ∧
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (π : Y → X) (u : PrimeSpectrum A → X) (v : PrimeSpectrum (Ω ⊗[K] A) → Y),
    Topology.IsOpenEmbedding u → Topology.IsOpenEmbedding v →
    π ⁻¹' Set.range u = Set.range v → SplitsSomewhere π

/-- Gauss coordinates on the big cell of PGL_(r+1) over L. Use r(r+1)
strict-triangular coordinates and r invertible diagonal coordinates.
The first diagonal entry is normalized to one. -/
abbrev Vars (r : ℕ) := (Fin r × Fin (r+1)) ⊕ Fin r

def pivot (L : Type) [Field L] (r : ℕ) : MvPolynomial (Vars r) L :=
  ∏ i : Fin r, MvPolynomial.X (Sum.inr i)

abbrev Frames (L : Type) [Field L] (r : ℕ) := Localization.Away (pivot L r)

/-- Every minimal prime on any affine chart from an algebraically
closed subfield still defines a domain after any further field extension. -/
def AllRemain (k K : Type) [Field k] [Field K] [Algebra k K] : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (A : Type) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (P : Ideal (K ⊗[k] A)), P ∈ minimalPrimes (K ⊗[k] A) →
      IsDomain (Ω ⊗[K] ((K ⊗[k] A) ⧸ P))

/-- The obstruction to the construction is a copy of an algebraically
closed field in K. This is equivalent to K containing an algebraic
closure of its prime field. -/
def ClosedConstants (K : Type) [Field K] : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k), Nonempty (k →+* K)

/-- A simple root of an integer polynomial which is missing in K. -/
def Missing (K : Type) [Field K] : Prop :=
  ∃ (a : AlgebraicClosure K) (p : ℤ[X]), a ∉ Set.range (algebraMap K (AlgebraicClosure K)) ∧
    aeval a p = 0 ∧ aeval a (derivative p) ≠ 0

abbrev V (R : Type) := R × R × R × R

def point {R : Type} [CommRing R] (x y : R) : V R := (x,y,1,0)
def direction {R : Type} [CommRing R] (m : R) : V R := (1,m,0,0)
def north (R : Type) [CommRing R] : V R := (0,1,0,0)
def outside (R : Type) [CommRing R] : V R := (0,0,0,1)
def fifth (R : Type) [CommRing R] : V R := (1,1,1,1)

def onJoin {R : Type} [CommRing R] (u v w : V R) : Prop :=
  ∃ a b : R, w = a • u + b • v

/-- The affine charts in projective 3-space at the prescribed marked
points, normalized by the four coordinate vertices and the fifth point.
The grid has not been assumed to stay in its original plane. -/
def Marked {E : Type} [Field E] (S : Finset E) {R : Type} [CommRing R]
    (P : E → E → V R) (D : E → V R) : Prop :=
  P 0 0 = point 0 0 ∧ D 0 = direction 0 ∧
  onJoin (outside R) (fifth R) (P 1 1) ∧
  (∀ m ∈ S, (D m).1 = 1 ∧ onJoin (direction 0) (north R) (D m)) ∧
  (∀ x ∈ S, ∀ y ∈ S, (P x y).2.2.1 = 1 ∧
    onJoin (P x 0) (north R) (P x y) ∧ onJoin (P 0 y) (direction 0) (P x y)) ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, ∀ m ∈ S,
    incident x y u v m → onJoin (P x y) (D m) (P u v)

/-- The marked configuration is rigid over all square-zero thickenings. -/
def MarkedRigid {E : Type} [Field E] (S : Finset E) (a : E) : Prop :=
  Marked S point direction ∧
  ∀ (R : Type) [CommRing R] (i : E →+* R) (P : E → E → V R) (D : E → V R),
    Marked S P D → ((P a 0).1 - i a)^2 = 0 →
    (∀ x ∈ S, ∀ y ∈ S, P x y = point (i x) (i y)) ∧
    (∀ m ∈ S, D m = direction (i m))

/-- A linear representative of a projectivity fixing the marked
projective frame. -/
def FixesFrame {R : Type} [CommRing R] (T : V R →ₗ[R] V R) : Prop :=
  (∃ u : R, T (direction 0) = u • direction 0) ∧
  (∃ u : R, T (north R) = u • north R) ∧
  (∃ u : R, T (point 0 0) = u • point 0 0) ∧
  (∃ u : R, T (outside R) = u • outside R) ∧
  ∃ u : R, T (fifth R) = u • fifth R

def FrameTest : Prop :=
  (∀ (R : Type) [CommRing R] (T : V R →ₗ[R] V R), FixesFrame T →
    ∃ u : R, ∀ v : V R, T v = u • v) ∧
  ∀ (F : Type) [Field F] (T : V F →ₗ[F] V F), Function.Injective T → FixesFrame T →
    ∀ a b c : F, T (point a 0) = c • point b 0 → a = b

open Filter

/-- Intersection with the square of the polarization on the strict
exceptional surface of a point. The constant term is the negative
sum of squared line weights at the point. -/
def pointDeg {n : ℕ} (u : ℤ) (c : Fin n → ℤ) (i : Fin n) :=
  u^2 * (i.val+1 : ℤ)^2 + c i

/-- Intersection with the square of the polarization on the exceptional
surface over a line. The constant depends on the point weights. -/
def lineDeg {m : ℕ} (d : ℤ) (b : Fin m → ℤ) (j : Fin m) :=
  2*d*(j.val+1 : ℤ) + b j

/-- All exceptional divisors have distinct degrees below d². This
holds with both required twists arbitrarily positive. -/
def MarkingDegrees : Prop :=
  ∀ (n m : ℕ) (c : Fin n → ℤ) (b : ℤ → Fin m → ℤ),
  ∀ᶠ u : ℤ in atTop, ∀ᶠ d : ℤ in atTop,
    0 < u ∧ 0 < d ∧ StrictMono (pointDeg u c) ∧ StrictMono (lineDeg d (b u)) ∧
    (∀ i, 0 < pointDeg u c i ∧ pointDeg u c i < d) ∧
    (∀ j, d < lineDeg d (b u) j ∧ lineDeg d (b u) j < d^2)

/-- On the usual affine charts of the space of r+1 sections up to
simultaneous scalar, b is the dimension of the complete system. The
closed-embedding locus is open. We use arbitrary nonempty principal
opens in that locus. -/
abbrev EmbeddingVars (r b : ℕ) := Fin ((r+1)*(b+1)-1)

def EmbeddingCharts (K L Ω : Type) [Field K] [Field L] [Algebra K L]
    [Field Ω] [Algebra K Ω] : Prop :=
  ∀ (r b : ℕ), 7 ≤ r → 7 ≤ b →
    ∀ f : MvPolynomial (EmbeddingVars r b) L, f ≠ 0 →
      ChartSplits K Ω (Localization.Away f)

/-- Geometric chart data for the construction over K, with a marked
root generating the field of definition of the geometric component. -/
def OrbitCharts (K L Ω : Type) [Field K] [Field L] [Algebra K L]
    [Field Ω] [Algebra K Ω] (a : L) (p : ℤ[X]) : Prop :=
  a ∉ Set.range (algebraMap K L) ∧ IsIntegral K a ∧ aeval a p = 0 ∧
  aeval a (derivative p) ≠ 0 ∧
  (∃ S : Finset L, RigidGrid a p S ∧ MarkedRigid S a) ∧
  (∀ b : ℕ, ChartSplits K Ω (Frames L b)) ∧ EmbeddingCharts K L Ω

def Constructed (K : Type) [Field K] : Prop :=
  ∃ (a : AlgebraicClosure K) (p : ℤ[X]),
    let L := IntermediateField.adjoin K ({a} : Set (AlgebraicClosure K))
    Module.Finite K L ∧ OrbitCharts K L (AlgebraicClosure K)
      (IntermediateField.AdjoinSimple.gen K a) p

theorem main :
    FrameTest ∧ MarkingDegrees ∧
    (∀ (K : Type) [Field K], Constructed K ↔ ¬ ClosedConstants K) ∧
    (∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], AllRemain k K) ∧
    (∀ (K : Type) [Field K] [Finite K], Constructed K) ∧
    OrbitCharts ℝ ℂ ℂ Complex.I (X^2+1) := by
  sorry

end
end OMA.S_mo_264926
