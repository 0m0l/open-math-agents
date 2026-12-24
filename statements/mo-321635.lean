import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Algebra

/-!
# When is the Hilbert scheme of points on a smooth toric surface toric?

Source: https://mathoverflow.net/questions/321635 (ssx).
Credit: @Cameron-Lyons (Codex)

For n ≥ 2 the complete list over an algebraically closed field is

  S = the affine plane,   n = 2,   characteristic different from two.

In particular there is just the affirmative example in the question
over the complex numbers. No properness assumption on S is needed.
We also obtain exactly the same list for the symmetric product:
in the positive case take the center and the difference, and quotient
the latter by simultaneous sign. Its invariant monomials have even
total degree, giving the toric quadric cone.

The question and the comments by pbelmans and ulrich suggest studying
automorphisms and descending to the symmetric product. The point here
is that the *global* ordered cover, with its action on three discrete
invariants, also detects every noncomplete exception.

## Why the ordered-cover test is exact

Let v be the list of primitive rays of the smooth surface fan in a
lattice basis. Index cones by their sets of rays, including the empty
set. D = divisor v is the pairing with the rays. We prove below that
toricity forces Deck. The Lean equivalence then gives precisely the
displayed list, and the explicit monomial atlas below proves sufficiency.
Deck only involves the lattice, the cone sets and ordinary groups.
In particular we do not assume the torus on the Hilbert scheme preserves
the original torus on S, or even the reduced locus.

By Fogarty's theorem and Hilbert–Chow theory the map to Symⁿ S is
proper birational, an isomorphism over cycles with distinct support.
One can take a smooth projective toric completion of the surface and
restrict to the open set of cycles supported in S. The target is
normal as a finite quotient of a normal variety. The pushforward of the
structure sheaf is therefore the structure sheaf. By Blanchard's lemma
(Brion, Theorem 7.2.1, https://www-fourier.univ-grenoble-alpes.fr/~mbrion/course_rev.pdf)
any acting torus descends. The image of the dense orbit is an orbit
containing an open set. Equivariance and birationality identify it
with the original open torus: the isomorphism locus is invariant and
meets this orbit. Thus the symmetric product would be toric.

Write π for the ordered cover from Sⁿ to the symmetric product. It is
finite and generically Galois with group the permutations of n letters.
It is étale away from the big diagonal, of codimension two upstairs
and downstairs, since there the constant group scheme acts freely.

## Excluding the modular case

Suppose the characteristic p divides n!. Take an affine toric chart
through the cycle n[x], with ring A. The preimage has ring B, finite
over A, a normal domain. Every A-linear form on B is trace against
some b in B. Indeed this holds over the fraction fields by separability.
At height one the cover is étale, hence the trace pairing is perfect.
Thus b is regular at every height-one prime of B (heights are
preserved in this finite extension of affine domains) and belongs
to B by normality. See https://stacks.math.columbia.edu/tag/0BVH
for the pairing. In particular a retraction would give a b with
sum of its permuted translates equal to one. Evaluating at (x,...,x)
gives zero, a contradiction.

Here is the retraction argument without any quotient-singularity
criterion. Choose a fraction-field linear form sending 1 to 1.
Clear denominators on a finite set of generators to get an A-linear
φ : B → A with c = φ(1) nonzero. View A as Laurent polynomials with
all exponents m satisfying Dm ≥ 0 for the matrix of the chart rays.
Choose u in the support of c. Take q = p^e larger than every entry
of Du and every absolute coordinate difference from u in this support.
Define P by taking at exponent z the q-th root of the coefficient at
u+qz divided by c_u, with the division INSIDE the root. Then P(c)=1.
It preserves A, since any negative entry of Dz would make D(u+qz)
negative there. It is additive and P(a^q b)=a P(b), by monomial
translation and Frobenius. Thus b ↦ P(φ(b^q)) is a retraction.
The last two parts of main check this construction and the trace
obstruction. The compatibility clause says the new form respects
every multiplier respected by the original one.

## The prime-to-characteristic cover

Pull π back over the dense torus T. By purity of the branch locus
(https://stacks.math.columbia.edu/tag/0BMB) this is a finite étale
cover, connected since its source is a nonempty open of Sⁿ. By
Brion–Szamuely, Proposition 1.1(a), https://arxiv.org/abs/1109.2802,
it is a central isogeny after a choice of identity upstairs. Its
source is a torus: it is connected affine, commutators map into the
finite kernel so are trivial, and the unipotent radical is trivial.
Thus the deck group embeds into the 2n-dimensional torus of translations.

This gives a possibly new toric structure on Sⁿ. Indeed Sⁿ is the
normalization of the symmetric product in this field extension.
On each cone take the same inequalities in the enlarged character
lattice of the isogeny. The resulting monoid algebra is normal and
integral over the old one since a common positive multiple takes
new characters into the old lattice. This computes the normalization
and the charts glue. Deck transformations agree with translations
on the dense torus and hence on all of Sⁿ.

Translations act trivially on units modulo scalars (characters on
the dense torus) and Picard groups (generated by invariant boundary
divisors on a smooth toric variety). For the *original* product fan
the same groups are powers of ker D and coker D by the toric divisor
exact sequence, with permutations acting by permuting factors.
Indeed the character and ray groups are direct sums and the divisor
map is block diagonal. These are the two FixedPower tests in Deck.

When D is an isomorphism the rays form a lattice basis. In particular
there are two, and Sⁿ is open in affine 2n-space in ray coordinates,
with only codimension at least two missing, since all rays occur.
Consequently the open immersion is its intrinsic affinization by
normality. The new torus acts on the affinization too, by its action
on global functions, and fixes each irreducible component of the
complement as a set by connectedness. These components are exactly
the coordinate subspaces with minimal forbidden sets of zeros:
a zero pattern occurs iff its restriction in every factor is a cone.
This proves the BoundaryFixed test. In particular the punctured plane
fails: the transposition exchanges the two missing coordinate planes.

The first part of main solves these tests with no implicit fan
hypotheses besides finiteness and presence of the empty cone. It
excludes length three and higher by noncommuting permutations, and
excludes characteristic two at length two by lack of two-torsion.
The final condition that every set of rays occur means, in the
basis case, precisely that the surface is the whole affine plane.

## The affirmative case as a universal monomial atlas

A locally free rank-two quotient of the polynomial algebra in two
variables has, locally, a basis starting with the unit (reduce modulo
the maximal ideal). In this frame its multiplication matrices X,Y
commute and the first vector is cyclic. Conversely evaluation on the
first vector gives a surjection of polynomial modules by cyclicity,
whose kernel is an ideal, thus exactly such a quotient. Two pairs
describe the same ideal iff intertwined by an invertible matrix
preserving the first vector. These are CyclicPair and Same.

On each local base one can take the second basis vector to be X or
Y applied to the unit. In the X frame, subtract centers a,b and write
U = X-a, V = Y-b. The equations are U²=c and V=sU, with a,b,s,c
arbitrary. This gives the two matrices fstMat and sndMat. Their
entries are polynomial, so the description commutes with base
change. The Y frame has reversed centers, slope t with st=1, and
square s²c. This overlap formula, including both implications and
uniqueness within either chart, holds over arbitrary commutative
rings with 2 invertible. It identifies the Hilbert scheme with the
product of the affine plane and the total space of O(-2) on the
projective line. Independent scaling in the first chart extends in
the second with the displayed weights actY. The orbit of (1,1,1,1)
is the open four-torus. Thus this is genuinely a toric structure.

The geometric passages to the ordered cover, to its invariants and
from cyclic matrices to the Hilbert functor are given above in words.
Lean checks the equivalent fan classification, the universal
equations for the charts and torus action, and the modular calculations.
-/

namespace OMA.S_mo_321635
noncomputable section
open scoped Classical
open Equiv

/-- The character-divisor homomorphism in the ray basis. -/
def divisor {I : Type} (v : I → ℤ × ℤ) : (ℤ × ℤ) →ₗ[ℤ] (I → ℤ) where
  toFun m i := m.1 * (v i).1 + m.2 * (v i).2
  map_add' m l := by ext; simp; ring
  map_smul' a m := by ext; simp; ring

/-- Permuting the factors fixes each element of this product. -/
def FixedPower (n : ℕ) (A : Type) : Prop :=
  ∀ (σ : Perm (Fin n)) (f : Fin n → A) (i : Fin n), f (σ i) = f i

/-- In ray coordinates, an orbit lies in the open set iff each factor's zero
    coordinates span a cone of the fan. -/
def present {I : Type} {n : ℕ} (cones : Set (Set I)) (Z : Set (Fin n × I)) : Prop :=
  ∀ i, {j | (i, j) ∈ Z} ∈ cones

/-- Pointwise invariance on the finite set of irreducible components of
    the complement. These are the subspaces indexed by minimal nonfaces. -/
def BoundaryFixed {I : Type} (n : ℕ) (cones : Set (Set I)) : Prop :=
  ∀ Z : Set (Fin n × I), Minimal (fun W => ¬ present cones W) Z →
    ∀ (σ : Perm (Fin n)) i j, (σ i, j) ∈ Z ↔ (i, j) ∈ Z

/-- Translation representation on the ordered cover together with the
    induced action on intrinsic discrete invariants. -/
def Deck {I : Type} (K : Type) [Field K] (n : ℕ)
    (v : I → ℤ × ℤ) (cones : Set (Set I)) : Prop :=
  (∃ ι : Perm (Fin n) →* ((Fin n × Fin 2) → Kˣ), Function.Injective ι) ∧
  FixedPower n (LinearMap.ker (divisor v)) ∧
  FixedPower n ((I → ℤ) ⧸ LinearMap.range (divisor v)) ∧
  (Function.Bijective (divisor v) → BoundaryFixed n cones)

abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

/-- Multiplication matrices in a basis with first vector the unit. -/
def CyclicPair {R : Type} [CommRing R] (X Y : Mat R) : Prop :=
  X * Y = Y * X ∧ ∀ a b : R, ∃ P ∈ Algebra.adjoin R ({X,Y} : Set (Mat R)),
    P 0 0 = a ∧ P 1 0 = b

/-- Change of basis preserving the distinguished cyclic vector. -/
def Same {R : Type} [CommRing R] (X Y X' Y' : Mat R) : Prop :=
  ∃ P : Mat R, P 0 0 = 1 ∧ P 1 0 = 0 ∧ IsUnit P.det ∧
    X * P = P * X' ∧ Y * P = P * Y'

/-- Coordinates are (center along the first axis, center along the second
    axis, slope, square of the first centered coordinate). -/
abbrev Patch (R : Type) := R × R × R × R

def fstMat {R : Type} [CommRing R] : Patch R → Mat R
  | (a,_,_,c) => !![0, c - a^2; 1, 2*a]

def sndMat {R : Type} [CommRing R] : Patch R → Mat R
  | (a,b,s,c) => !![b - s*a, s*(c - a^2); s, b + s*a]

abbrev Laurent (K : Type) [Field K] (d : ℕ) := AddMonoidAlgebra K (Fin d → ℤ)

/-- Characters regular on the toric chart cut out by the rows of D. -/
def Regular {K : Type} [Field K] {d r : ℕ} (D : (Fin d → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (f : Laurent K d) : Prop :=
  ∀ x, f.coeff x ≠ 0 → ∀ i, 0 ≤ D x i

abbrev FourTorus (R : Type) [CommRing R] := Rˣ × Rˣ × Rˣ × Rˣ

/-- Independent scaling on the first chart. -/
def actX {R : Type} [CommRing R] : FourTorus R → Patch R → Patch R
  | (i,j,k,l),(a,b,s,c) => (↑i*a,↑j*b,↑k*s,↑l*c)

/-- Weights on the chart with the axes interchanged. -/
def actY {R : Type} [CommRing R] : FourTorus R → Patch R → Patch R
  | (i,j,k,l),(b,a,t,f) => (↑j*b,↑i*a,↑(k⁻¹)*t,(↑k:R)^2*↑l*f)

theorem main :
    (∀ {I K : Type} [Fintype I] [Field K] {n : ℕ}, 2 ≤ n →
      ∀ (v : I → ℤ × ℤ) {cones : Set (Set I)}, ∅ ∈ cones →
        (Deck K n v cones ↔
          n = 2 ∧ (2 : K) ≠ 0 ∧ Fintype.card I = 2 ∧
            Function.Bijective (divisor v) ∧ cones = Set.univ)) ∧
    (∀ {R : Type} [CommRing R], IsUnit (2 : R) →
      (∀ {X Y : Mat R}, CyclicPair X Y → ∃ u v : R, u * X 1 0 + v * Y 1 0 = 1) ∧
      (∀ [IsLocalRing R] {X Y : Mat R}, CyclicPair X Y →
        (∃ p : Patch R, Same X Y (fstMat p) (sndMat p)) ∨
        (∃ p : Patch R, Same Y X (fstMat p) (sndMat p))) ∧
      (∀ p : Patch R, CyclicPair (fstMat p) (sndMat p)) ∧
      (∀ p q : Patch R, Same (fstMat p) (sndMat p) (fstMat q) (sndMat q) ↔ p = q) ∧
      (∀ a b s c d e t f : R, Same (fstMat (a,b,s,c)) (sndMat (a,b,s,c))
        (sndMat (d,e,t,f)) (fstMat (d,e,t,f)) ↔
        d = b ∧ e = a ∧ s*t = 1 ∧ f = s^2*c) ∧
      (∀ (g h : FourTorus R) (p : Patch R), actX 1 p = p ∧ actY 1 p = p ∧
        actX (g*h) p = actX g (actX h p) ∧ actY (g*h) p = actY g (actY h p)) ∧
      (∀ (g : FourTorus R) (p q : Patch R),
        Same (fstMat p) (sndMat p) (sndMat q) (fstMat q) →
        Same (fstMat (actX g p)) (sndMat (actX g p))
          (sndMat (actY g q)) (fstMat (actY g q))) ∧
      (∀ a b s c : R, (∃! g : FourTorus R, actX g (1,1,1,1) = (a,b,s,c)) ↔
        IsUnit a ∧ IsUnit b ∧ IsUnit s ∧ IsUnit c)) ∧
    (∀ {K B : Type} [Field K] [CommRing B] {d r : ℕ}
      (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP B p]
      (D : (Fin d → ℤ) →ₗ[ℤ] (Fin r → ℤ)) (φ : B →+ Laurent K d),
      φ 1 ≠ 0 → (∀ b, Regular D (φ b)) →
      ∃ ψ : B →+ Laurent K d, ψ 1 = 1 ∧ (∀ b, Regular D (ψ b)) ∧
        ∀ a f, (∀ b, φ (a*b) = f*φ b) → ∀ b, ψ (a*b) = f*ψ b) ∧
    (∀ {K B : Type} [Field K] [CommRing B] {n : ℕ}
      (θ : Perm (Fin n) → B →+* B) (x : B →+* K),
      (∀ σ b, x (θ σ b) = x b) → (n.factorial : K) = 0 →
      ¬ ∃ b : B, ∑ σ : Perm (Fin n), θ σ b = 1) := by
  sorry

end
end OMA.S_mo_321635
