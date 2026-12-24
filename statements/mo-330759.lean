import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule

/-!
# Testing a graph by its image and by jets at a single point

Source: https://mathoverflow.net/questions/330759 (Zhiyu)
Credit: @Cameron-Lyons (Codex)

Two necessary and sufficient criteria. Write m = dim X and n = dim Y.
Use smooth integral projective varieties over any algebraically closed
field, scheme complete intersection and numerical nefness of cycles.
Below is the dictionary for the intersection-theoretic formulation.
The geometric interpretation uses the standard cycle class, proper
pushforward, Cartier divisor and unmixedness theorems. These background
theorems are not themselves claims of this formalization.

1. Nefness depends only on the image. Test the alternating trace of
every n-dimensional endocorrespondence of Y supported on f(X) × Y.
In particular a surjective morphism has nef graph iff Y has nef diagonal.

Use Z = X × Y, W = Y × Y, p = f × id. In Weil cohomology (e.g. étale
with rational ℓ-adic coefficients for ℓ invertible) choose homogeneous
bases x_j and y_i and left duals. Ignore twists over the closed field.
F is pullback by f. Sign i is (-1) to the degree of y_i. For z in Z,
take the reduced closure of z. T z is zero unless this has dimension n.
Otherwise T z i j is the integral of dual(y_i) times x_j on that cycle,
factors pulled back by their respective projections. Define H on W
the same way with Y in place of X. This uses all generic points, not
only geometric closed points.

By Künneth and duality the graph has coefficients F j i on the tensors
x_j times dual(y_i). Pair with dual(x_j) times y_i to see this. The
two Koszul signs in that pairing cancel. Therefore graphNef tests
exactly its intersection with all effective cycles, with one sign to
reverse the factors in T. The projection formula gives pushLaw entry by
entry. Residue degree is the generic degree in proper pushforward and
is zero for positive relative dimension, by the finrank convention.
In the equal-dimension case this includes inseparable degrees. Lean
proves existence of finite-degree lifts in all nonempty fibers and
the equivalence with the trace test. For a curve target the diagonal
has square 2-2g. A constant graph is always nef.

2. Fix any ample H on the product, and run the second test over all
ordered n-tuples B_i of ample line bundles. Set total = product of
the B_i times H^m, target = H^m on the graph. Take X and Y in Equations
to index their closed points. Each allowed set indexes ALL sections of
B_i vanishing on the graph. Use a disjoint union of labels and extend
unused values arbitrarily. For t take bases of these finite spaces.
Jet at x is the vertical differential at (x,f x), in coordinates on
the n-dimensional cotangent space and with trivialized line fibers.
Thus gen is linearity. The test needs only total = target and at ONE
point the rank inequalities for subsets of the finite list of bundles.

For clarity, here is why the Flag data are available even if a tuple
of sections has excess intersections. At a point with independent
vertical differentials every prefix cuts smoothly in the expected
codimension there. Take W k to be the unique component through that
point. It contains the irreducible graph. Its next divisor is proper
and has multiplicity one there. For parts use all components of this
Cartier divisor, weighted by their ordinary lengths. Another component
does not contain the graph. It meets the remaining ample divisors in
dimension at least m by successive hyperplane sections, hence has a
point in their intersection outside the graph. This gives meet.
For deg k take the product of the remaining bundles with H^m on the
component. Amplitude gives positivity and the Cartier divisor formula
gives bezout. Use arbitrary values off the indicated indices.

When the common support is the graph, the equations form a regular
sequence locally there by the codimension. Thus there are no embedded
components. Transversality at one point makes the intersection reduced
generically and hence everywhere. Conversely scheme equality gives a
basis of the conormal space at every point. This explains cutsOut.
The last clause checks the affine ideal argument as well. Q is the
unmixed ideal, P the graph prime. The right hand side says exactly
that the equations span P modulo its square at the generic point.
All data tests include n = 0 with the empty product convention.
-/

namespace OMA.S_mo_330759
noncomputable section
open scoped Classical
open Module Submodule
open CategoryTheory AlgebraicGeometry
universe u

variable {I S V : Type} {K : Type} [Field K]
  [AddCommGroup V] [Module K V]

def pool (K : Type) [Field K] [Module K V] (d : I × S → V)
    (t : Finset (I × S)) (u : Finset I) : Submodule K V :=
  span K (d '' {a | a ∈ t ∧ a.1 ∈ u})

def ranks (K : Type) [Field K] [Module K V] (d : I × S → V)
    (t : Finset (I × S)) : Prop :=
  ∀ u : Finset I, u.card ≤ finrank K (pool K d t u)

def independent (K : Type) [Field K] [Module K V] (d : I × S → V)
    (s : I → S) : Prop :=
  LinearIndependent K (fun i => d (i, s i))

/-- A proper Cartier cut of the carrier through a transverse point.
The other components may have arbitrary positive multiplicities. -/
structure Flag {A : Type} {n : ℕ} (G : Set A) (D : Fin n → Set A)
    (total target : ℕ) where
  W : ℕ → Set A
  start : W 0 = Set.univ
  finish : W n = G
  parts : Fin n → Finset (Set A)
  next : ∀ i, W (i.val+1) ∈ parts i
  cover : ∀ i p, p ∈ W i.val ∩ D i ↔ ∃ U ∈ parts i, p ∈ U
  /-- A component not through G meets the remaining ample hypersurfaces
  in dimension at least dim G. The transverse germ through G is unique. -/
  meet : ∀ i U, U ∈ parts i → U ≠ W (i.val+1) →
    ∃ p ∈ U, p ∉ G ∧ ∀ j, i < j → p ∈ D j
  deg : ℕ → Set A → ℕ
  mult : Fin n → Set A → ℕ
  firstDeg : deg 0 (W 0) = total
  lastDeg : deg n (W n) = target
  simple : ∀ i, mult i (W (i.val+1)) = 1
  positive : ∀ i U, U ∈ parts i → 0 < mult i U * deg (i.val+1) U
  bezout : ∀ i, deg i.val (W i.val) =
    ∑ U ∈ parts i, mult i U * deg (i.val+1) U

/-- One ordered tuple of ample line bundles on X × Y. Sections are
indexed in common type S with a separate allowed set for each bundle.
Take all global sections through the graph. The finite list t need
only generate their first derivatives, for instance use bases. -/
structure Equations (K X Y V S : Type) [Field K] [AddCommGroup V] [Module K V]
    (n : ℕ) (f : X → Y) where
  allowed : Fin n → Set S
  zero : Fin n × S → Set (X × Y)
  through : ∀ i s, s ∈ allowed i → ∀ x, (x,f x) ∈ zero (i,s)
  jet : X → Fin n × S → V
  t : Finset (Fin n × S)
  available : ∀ a ∈ t, a.2 ∈ allowed a.1
  gen : ∀ x i s, s ∈ allowed i → jet x (i,s) ∈ pool K (jet x) t {i}
  total : ℕ
  target : ℕ
  flag : ∀ s : Fin n → S, (∀ i, s i ∈ allowed i) →
    ∀ x, independent K (jet x) s →
    Nonempty (Flag {p : X × Y | p.2 = f p.1} (fun i => zero (i,s i)) total target)

variable {X Y : Type} {n : ℕ} {f : X → Y}

/-- Scheme complete intersection in point and conormal coordinates.
A transverse point suffices here because an intersection of the correct
codimension in a smooth variety has no embedded components. -/
def cutsOut (E : Equations K X Y V S n f) : Prop :=
  ∃ s : Fin n → S, (∀ i, s i ∈ E.allowed i) ∧
    (∀ p : X × Y, (∀ i, p ∈ E.zero (i,s i)) ↔ p.2 = f p.1) ∧
      ∃ x, independent K (E.jet x) s

def jetTest (E : Equations K X Y V S n f) : Prop :=
  E.total = E.target ∧ ∃ x, ranks K (E.jet x) E.t

/-- Residue degree, zero if not finite. Index the source points in the
fiber to avoid making any choice of a rational section. -/
def residueDegree {Z W : Scheme.{u}} (p : Z ⟶ W) (y : W) (z : p.fiber y) : ℕ :=
  let a := Spec.preimage ((p.fiber y).fromSpecResidueField z ≫ p.fiberToSpecResidueField y)
  letI := a.hom.toAlgebra
  finrank (W.residueField y) ((p.fiber y).residueField z)

/-- The value in a Weil cohomology field belongs to the nonnegative
rationals. In geometric applications the intersection is integral. -/
def positiveOrZero (x : K) : Prop :=
  ∃ a b : ℕ, 0 < b ∧ (b : K) * x = a

section Endomorphisms
variable {J : Type} [Fintype I] [Fintype J]

/-- Künneth pairing with every integral test cycle. I indexes a
homogeneous basis on Y and J one on X. Sign i is the Koszul sign.
Points index their reduced closures. Use zero in the wrong dimension. -/
def graphNef {Z : Scheme.{u}} (sign : I → K)
    (F : Matrix J I K) (T : Z → Matrix I J K) : Prop :=
  ∀ z : Z, positiveOrZero (∑ j, ∑ i, F j i * T z i j * sign i)

/-- Only endocorrespondences supported over the image are tested. -/
def imageTest {Z W : Scheme.{u}} (sign : I → K) (p : Z ⟶ W)
    (H : W → Matrix I I K) : Prop :=
  ∀ y ∈ Set.range p, positiveOrZero ((Matrix.diagonal sign * H y).trace)

/-- Coordinates for proper pushforward along p = f × id. -/
def pushLaw {Z W : Scheme.{u}} (p : Z ⟶ W) (F : Matrix J I K)
    (T : Z → Matrix I J K) (H : W → Matrix I I K) : Prop :=
  ∀ y (z : p.fiber y), T (p.fiberι y z) * F = residueDegree p y z • H y
end Endomorphisms

theorem main :
    (∀ {I J K : Type} [Field K] [Fintype I] [Fintype J]
      {Z W : Scheme.{u}} (sign : I → K) (p : Z ⟶ W) [IsProper p]
      (F : Matrix J I K) (T : Z → Matrix I J K) (H : W → Matrix I I K),
      pushLaw p F T H → (graphNef (Z := Z) sign F T ↔ imageTest sign p H)) ∧
    (∀ {K X Y V S : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      {n : ℕ} {f : X → Y} (E : Equations K X Y V S n f), cutsOut E ↔ jetTest E) ∧
    (∀ {R : Type} [CommRing R] [IsNoetherianRing R] {P Q : Ideal R}
      [P.IsPrime], Q.IsPrimary → Q.radical = P →
      (Q = P ↔ ∀ x ∈ P, ∃ s ∉ P, s * x ∈ Q ⊔ P ^ 2)) := by
  sorry

end
end OMA.S_mo_330759
