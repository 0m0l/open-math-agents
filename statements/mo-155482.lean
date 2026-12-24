import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# The two resolutions along a curve of ordinary double points

Source: https://mathoverflow.net/questions/155482 (IMeasy)
Credit: @Cameron-Lyons (Codex)

Yes. Use the convention confirmed by the questioner in the comments,
namely ordinary double points transversally to the smooth curve C.
Thus the quadratic equation on each normal space cuts out a smooth
quadric surface. As in the question the blowup along C is a resolution.
Write b : Z → X for it and s : Y → X for any projective small resolution.
There is a unique X-morphism Z → Y. No regularity, reducedness or
flatness of the scheme-theoretic inverse image of C on Y is assumed.

We use a completed local formulation of factorization. The Lean theorem
identifies the completed hypersurface, treats arbitrary full systems
of projective coordinates on small modifications, proves reflexivity,
finds two covering charts and constructs the factorization by inclusions
of coordinate rings over the base, also on overlaps. Here are the
geometric reduction, details of the proof and passage back to X.

## Local form

Work at a geometric closed point of C over an algebraically closed
field K. Take four parameters normal to C and a parameter t along C in
the smooth ambient fivefold. The equation is in the square of the ideal
of C since the hypersurface is singular along it. Its quadratic part is
equivalent to xw-yz. This holds also in characteristic two. A degenerate
polar form in four variables there would have radical of dimension at
least two and hence an isotropic vector in the radical, contradicting
smoothness of the projective quadric. Over an algebraically closed field
one then splits off hyperbolic planes.

To remove the higher terms, the four derivatives of xw-yz span all
four normal variables. At degree d ≥ 3 write the error as a sum of
these derivatives times forms of degree d-1 in the ideal of C, since
every error monomial has at least two normal factors. Correct the four
parameters by the negatives of these forms. This preserves C and
raises the order of the error. Passing to the limit gives

  R = K[[x,y,z,w,t]]/(xw-yz),          I_C = (x,y,z,w).

All constructions here take place after flat base change to Spec R.
Blowing up commutes with it, see https://stacks.math.columbia.edu/tag/0805 .
Regularity of the resolution persists since the local ring of the
variety is excellent and its completion map is regular. Codimensions
of inverse images cannot decrease under flat base change by going
down. In particular the source is still integral, since the common
integral open has complement of codimension at least two and the
source is regular. See https://stacks.math.columbia.edu/tag/07QS .

## Why smallModel treats an arbitrary projective small resolution

Take a relatively very ample bundle on the base-changed Y. The module
of all its global sections is finite by properness, torsion-free of
rank one by restriction to the generic point. Trivialize there and
clear a common denominator to get a nonzero ideal I of R. Using all
sections still gives a closed immersion, since the system contains
the original very ample coordinates. In particular the standard open
of any nonzero a in I is affine with coordinate ring R[I/a] inside
the function field. Indeed on that affine open the coordinate ratios
generate and restriction to the generic point is injective. The same
ratio description for blowups is recalled in
https://stacks.math.columbia.edu/tag/01OF .

The following explain every condition of smallModel.

* A rational section z with z/a regular on each of these charts belongs
  to I because these expressions glue to a global section. This is
  fullSystem.
* Off C the morphism is an isomorphism, so I is locally principal there.
  At a given prime choose a generating section w and clear the common
  denominator b, outside the prime, of the ratios of a finite set of
  generators to w. The linear form y ↦ b y/w gives trivialOffCurve.
* The chart rings are normal Noetherian domains. All their primes of
  height at most one lie off the preimage of C by smallness.

Thus the Lean formulation allows any such resolution. In particular
it does not prescribe a ruling, a prime blowup ideal, or any particular
presentation of Y. Conversely these chart inclusions are exactly
regular extensions of the generic identification on the indicated
affine opens. We use a larger field for the ratios by embedding the
power series ring upstairs in its fraction field.

## Proof in the completed ring

Map x,y,z,w to ac,ad,bc,bd in S = K[[a,b,c,d,t]] and fix t.
Give a,b weight 1, c,d weight -1 and t weight zero. Let S_j denote
the series of weight j. The map identifies R with S_0. Indeed reducing
monomials by xw = yz gives a unique representative without a factor
xw for each balanced exponent vector. For a fixed degree the reduction
is finite, and the difference from the representative is a multiple
of the determinant. This works coefficientwise for series. The proof
also establishes unique factorization in S over any infinite field by
a linear change of direction and Weierstrass preparation.

The ideal I is reflexive. For a functional F on its dual set z = F(ι),
where ι is the inclusion in R. On the chart of a, at a prime of height
at most one, choose b,w,f as in trivialOffCurve. Applying F to bι = wf
gives b z = w F(f), so z/a is regular there since w/a lies in the chart
and b is a unit locally. A Noetherian normal domain is the intersection
of its height-one localizations, see https://stacks.math.columbia.edu/tag/031T .
Thus fullSystem gives z in I. For every nonzero v in I and every
linear form h one has v h = h(v) ι, so v F(h) = h(v) z = v h(z).
This proves reflexivity, including the claimed representative.

Let g be the greatest common divisor in S of generators of I and take
0 ≠ f in I. Then I = gS ∩ R. Indeed for x in this intersection, if
b in R satisfies bI ⊆ fR, then f divides bg in S by the gcd property.
Hence f divides bx in S and therefore in R by weight zero. These are
all tests for the double dual, since a linear form on I is multiplication
by its value at f divided by f.

Write f = gu. Every weight component u_j of u is divisible by u. In fact
f divides uy in S for each y in I. Project to weight j to obtain
f dividing u_j y, hence f divides u_j g. Choose a component containing
a lowest total degree monomial of u. It is associate to u by additivity
of order. We can consequently take g homogeneous of weight -r, and

  I = g S_r.

Suppose r = n ≥ 0. Then S_n is generated over R by the degree n
monomials in a,b, by grouping monomials of series. The two sections
g a^n and g b^n give a cover. Indeed every monomial of weight 2n
has at least n copies of a or at least n copies of b, so

  I² = (g a^n, g b^n) I.

The two sections cannot vanish together in projective coordinates.
For n positive their chart rings are R[b/a] and R[a/b], as is seen
by dividing the other monomials by the chosen one. For negative r
use c,d instead. Weight zero gives the identity modification, which
is excluded for a resolution since R is singular.

The four charts of the blowup of C adjoin both ratios, one from
each pair with independent choices of denominator. For instance
the ac chart is R[b/a,d/c]. Thus each of these four rings contains
the appropriate target chart ring. The resulting maps agree on the
overlaps as inclusions in the same field. Explicitly the intersection
chart is obtained by inverting the ratio of the other coordinate to
the first, equivalently by adjoining both chart rings. This proves
factorization and describes the local map as forgetting one ruling.

## Globalization

Let G be the closure in Z ×_X Y of the graph on X minus C. Its map
to Z is proper birational. Formation of the graph closure commutes
with flat base change, by flatness applied to the kernel defining
schematic closure (or to saturation on affine charts). After each
of the above completions it is the graph of the constructed morphism,
by separatedness and density. Consequently every closed fiber over Z
is a point. There are no positive dimensional fibers by properness
and upper semicontinuity. Hence G → Z is finite and is an isomorphism
since Z is normal. See https://stacks.math.columbia.edu/tag/02LS and
https://stacks.math.columbia.edu/tag/0AB1 .

Projection to Y now gives the required map. It is unique by density
and separatedness. In particular a choice of ruling does not have to
be supplied globally in advance. The given small resolution determines
compatible choices. The same graph argument descends the conclusion
if one extended the ground field to check it geometrically.
-/

namespace OMA.S_mo_155482
noncomputable section
open scoped Classical
open MvPowerSeries
variable {σ K : Type} [Field K]



/-- Upstairs coordinates in order a,b,c,d,t. The four functions
ac,ad,bc,bd are the entries of the matrix of rank at most one.
The coordinate t runs along the curve. -/
abbrev Series (K : Type) := MvPowerSeries (Fin 5) K

def weight (m : Fin 5 →₀ ℕ) : ℤ :=
  (m 0 : ℤ) + m 1 - m 2 - m 3

def ofWeight (r : ℤ) (f : Series K) : Prop :=
  ∀ d, coeff d f ≠ 0 → weight d = r

/-- The completed transverse double point. Its monomials have the
same combined degree in a,b as in c,d. -/
def node (K : Type) [Field K] : Subring (Series K) where
  carrier := {f | ofWeight 0 f}
  zero_mem' := by intro d h; simp at h
  one_mem' := by
    intro d h
    by_cases h' : d = 0
    · simp [weight,h']
    · simp [coeff_one,h'] at h
  add_mem' := by
    intro x y hx hy d h
    by_cases h' : coeff d x = 0
    · exact hy d (by simpa only [map_add,h',zero_add] using h)
    · exact hx d h'
  neg_mem' := by
    intro x hx d h
    exact hx d (by simpa using h)
  mul_mem' := by
    intro x y hx hy d h
    rw [coeff_mul] at h
    obtain ⟨a,ha,ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h₁ : weight a.1 = 0 := hx _ (left_ne_zero_of_mul ha')
    have h₂ : weight a.2 = 0 := hy _ (right_ne_zero_of_mul ha')
    rw [← Finset.mem_antidiagonal.mp ha]
    simp only [weight,Finsupp.add_apply,Nat.cast_add] at *
    omega

/-- The two pairs of coordinates of weight +1 and -1. -/
def index (s i : Bool) : Fin 5 :=
  if s then (if i then 1 else 0) else (if i then 3 else 2)

def sign (s : Bool) : ℤ := if s then 1 else -1

def axis (K : Type) [Field K] (s i : Bool) : Series K := X (index s i)

def entry (K : Type) [Field K] (i j : Bool) : Series K :=
  axis K true i * axis K false j

/-- Subrings in a common field. Adjunction of fractions in D with
denominator y describes the standard affine chart of the blowup. -/
def patch {L : Type} [Field L] (e : Series K →+* L) (D : Set (Series K)) (y : Series K) :
    Subring L := Subring.closure (e '' (node K : Set (Series K)) ∪
      (fun z => e z / e y) '' D)

def bigPatch {L : Type} [Field L] (e : Series K →+* L) (i j : Bool) : Subring L :=
  patch e (Set.range fun p : Bool × Bool => entry K p.1 p.2) (entry K i j)

def smallPatch {L : Type} [Field L] (e : Series K →+* L) (I : Ideal (node K)) (x : node K) :
    Subring L := patch e ((node K).subtype '' (I : Set (node K))) x

/-- One ruling. The displayed fractions belong to the fraction
field of the node since another variable of opposite weight cancels. -/
def ruling {L : Type} [Field L] (e : Series K →+* L) (s i : Bool) : Subring L :=
  patch e (Set.range (axis K s)) (axis K s i)

/-- The principal overlap inside a chart, obtained by inverting y/x. -/
def overlap {L : Type} [Field L] (e : Series K →+* L)
    (D : Set (Series K)) (x y : Series K) : Subring L :=
  patch e D x ⊔ Subring.closure {e x / e y}

/-- x w - y z in coordinates x,y,z,w,t. -/
def determinant (K : Type) [Field K] : Series K := X 0 * X 3 - X 1 * X 2

def entries (K : Type) [Field K] : Fin 5 → Series K :=
  ![entry K false false, entry K false true, entry K true false, entry K true true, X 4]

def parametrize (K : Type) [Field K] : Series K →+* Series K :=
  (substAlgHom (R := K) (a := entries K) (by
    refine ⟨fun i => ?_,fun _ => Set.toFinite _⟩
    fin_cases i <;> simp [entries,entry,axis])).toRingHom

/-- Ring map of a projective chart to the affine base, in the
contravariant direction. -/
def baseMap {L : Type} [Field L] (e : Series K →+* L) (I : Ideal (node K)) (a : node K) :
    node K →+* smallPatch e I a :=
  (e.comp (node K).subtype).codRestrict (smallPatch e I a) fun x =>
    Subring.subset_closure (Or.inl ⟨x.val,x.property,rfl⟩)

/-- The complement of the curve x=y=z=w=0. -/
def offCurve (P : Ideal (node K)) : Prop :=
  ∃ (i j : Bool) (z : node K), (z : Series K) = entry K i j ∧ z ∉ P

/-- The very ample coordinates are the full relative linear system,
viewed as an ideal after clearing a common denominator. -/
def fullSystem {L : Type} [Field L] (e : Series K →+* L) (I : Ideal (node K)) : Prop :=
  ∀ z : node K, (∀ a ∈ I, a ≠ 0 → e (z : Series K) / e (a : Series K) ∈ smallPatch e I a) → z ∈ I

/-- Local principality off the curve. At each such prime one section w
generates after inverting b. The linear form f gives the coefficients
with their common denominator b cleared. -/
def trivialOffCurve (I : Ideal (node K)) : Prop :=
  ∀ P : Ideal (node K), P.IsPrime → offCurve P →
    ∃ (b : node K) (w : I) (f : Module.Dual (node K) I), b ∉ P ∧
      ∀ y : I, b * (y : node K) = (w : node K) * f y

/-- A normal projective modification, isomorphic off the curve, with
no prime divisor above it. Work in the full relative linear system.
Normality suffices for the source. -/
def smallModel {L : Type} [Field L] (e : Series K →+* L) (I : Ideal (node K)) : Prop :=
  I ≠ ⊥ ∧ fullSystem e I ∧ trivialOffCurve I ∧
  ∀ a ∈ I, a ≠ 0 →
    IsNoetherianRing (smallPatch e I a) ∧ IsIntegrallyClosed (smallPatch e I a) ∧
    ∀ Q : Ideal (smallPatch e I a), Q.IsPrime → Q.height ≤ 1 →
      offCurve (Q.comap (baseMap e I a))

/-- A map of the blowup atlases over the node. An inclusion of
subrings of the common field is a morphism in the other direction
of their affine spectra. The inclusions on overlaps agree on every
element and the maps are the identity on the base ring. -/
def factors {L : Type} [Field L] (e : Series K →+* L) (I : Ideal (node K))
    (j : Bool → Bool → node K) : Prop :=
  (∀ a b, j a b ∈ I ∧ j a b ≠ 0 ∧ smallPatch e I (j a b) ≤ bigPatch e a b) ∧
  ∀ a b c d,
    overlap e ((node K).subtype '' (I : Set (node K))) (j a b) (j c d) ≤
      overlap e (Set.range fun p : Bool × Bool => entry K p.1 p.2)
        (entry K a b) (entry K c d)

/-- Two standard opens cover the target. The last equality implies
every product of degree-one coordinates is in the degree-two part
of the homogeneous ideal generated by the chosen two. -/
def covers (I : Ideal (node K)) (x : Bool → node K) : Prop :=
  (∀ i, x i ∈ I ∧ x i ≠ 0) ∧
  ∀ y ∈ I, ∀ z ∈ I, ∃ u ∈ I, ∃ v ∈ I, y*z = x false * u + x true * v

theorem main :
    ∀ (K : Type) [Field K] [Infinite K],
      (∃ E : (Series K ⧸ Ideal.span {determinant K}) ≃+* node K,
        ∀ i, (E (Ideal.Quotient.mk _ (X i)) : Series K) = entries K i) ∧
      (∀ (L : Type) [Field L] (e : Series K →+* L), Function.Injective e →
        ∀ I : Ideal (node K), smallModel e I →
          Module.IsReflexive (node K) I ∧
          ∃ (s : Bool) (x : Bool → node K),
            covers I x ∧
            factors e I (fun a b => x (if s then a else b)) ∧
            (I.IsPrincipal ∨ ∀ i, smallPatch e I (x i) = ruling e s i)) := by
  sorry

end
end OMA.S_mo_155482
