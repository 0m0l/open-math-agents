import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Computing all cohomology groups of toric polyvector fields

Source: https://mathoverflow.net/questions/100972 (Maria Pap).
Credit: @Cameron-Lyons (Codex)

We give a finite fan algorithm for H^q(X, ∧^p T_X), including a
uniform, if deliberately generous, bound on the weights to check.
On singular varieties we take the ordinary exterior power, as in
the clarification under the question. The computation retains
torsion. No projectivity, simpliciality or positivity is needed.

Use a split toric variety over a field k, a complete finite fan in
N of rank n, and a basis of N. Write m for an integral character,
a_ρ for a primitive ray vector. For nonsplit forms one can extend
scalars to a splitting field, since field extension commutes with
the coherent computations below, including dualizing the finitely
presented differential module. This determines the dimensions over
the original field. Galois descent recovers the spaces when desired.

## The small calculation for a smooth fan

Let V = ∧^p N_k. For each maximal cone take its affine open.
For each intersection use the common rays of its cones. Start with
V and impose one condition for each such ray. For h = ⟨a_ρ,m⟩:
  h ≥ 0     allow all of V,
  h = −1    require a_ρ ∧ v = 0,
  h ≤ −2    require v = 0.
Take the intersection of these subspaces. Restrictions are inclusions.
Use the usual alternating Čech differential. In degree q put one
copy of the indicated space for each (q+1)-tuple of opens and take
zero in degree −1. Increasing tuples suffice, or use all ordered
strings with repetitions as in Lean.

Indeed extend the ray vectors of the smooth intersection cone to
a lattice basis. On the torus a weight vector is a Laurent monomial
times a wedge of invariant fields, in these coordinates z_i ∂/∂z_i.
The exponent at each boundary coordinate is increased by one
exactly when the wedge uses that direction. Distinct basic wedges
have independent coefficients. This gives precisely the rule, since
wedging by a basis vector kills exactly the span of the wedges
containing it. Equivalently contract with a functional taking value
one on that vector. The rule works in positive characteristic too.
Here the weight convention labels the Laurent monomial itself.

The degree-q answer at m is the kernel of the outgoing matrix
modulo the image of the incoming one. Its dimension is the middle
dimension minus the two ranks. For the global answer sum these
spaces over just the integral weights satisfying
    |m_j| ≤ 2 M^(n−1),   M = 1 + 2 max_ρ Σ_j |a_ρj|.
Use a singleton for rank zero. The cutoff is proved below.
For computing dimensions one can cache the result for each ray
pattern and multiply by the number of weights giving it.

## Singular fans

Here are detailed instructions for replacing the ray subspaces.
They work for any equivariant coherent sheaf with given presentations.
For each intersection cone σ write S_σ = σ^∨ ∩ N^*, A_σ = k[S_σ].
A finite set of semigroup generators can be found by subdividing
a rational generating cone into simplicial pieces and including
lattice points in the half-open ray parallelepipeds, with both
signs of a basis for any lineality lattice. Indeed separate off
the saturated lineality lattice, lift generators of the quotient,
and subtract integer parts of cone coordinates. A binomial
presentation follows by eliminating Laurent variables from the
monomial parametrization, introducing inverses as extra variables.

Compute Der_k(A_σ) as the kernel of the equations on the images of
the generators obtained by differentiating the binomial relations.
Use the character grading: for a derivation of weight m the image
of a generator of degree u has degree m+u. Take the pth ordinary
exterior power by wedging the generators and imposing the relations
wedged with all (p−1)-tuples. For p=0 use A_σ. These are finite
module calculations by syzygies over a polynomial ring modulo
the presentation ideal. Homogeneous generators and lifts suffice
by taking components. Keep a graded presentation for every chart.

Restriction to a face is monomial localization. Differentiation
extends by the quotient rule and exterior powers commute with
localization. Express the images of the chosen generators in the
chosen target generators, using homogeneous lifts. One may use
syzygies, or enumerate the eligible target monomials for that
degree and solve for their scalar coefficients modulo relations.
Take signed sums to get the two Čech maps.

A free generator of degree u on σ contributes just one basis
symbol at m if m−u belongs to S_σ, and none otherwise. The symbol
is χ^(m−u) times the generator. Membership is the list of tests
    ⟨a_ρ,m⟩ ≥ ⟨a_ρ,u⟩     (ρ a ray of σ).
Use these tests for the generators and the relation generators.
Each homogeneous entry from degree u to degree v is a scalar
times χ^(u−v) when it exists. Multiplication sends the basis
symbol to the corresponding scalar times the target symbol.
Thus the entire calculation depends only on the answers to a
finite family of integral threshold tests. This includes the
restriction matrices. Absent symbols can just be omitted or
padded with zeros, imposing a unit relation at each inactive
generator and zeroing its column in maps out of that chart.

Here is a rank formula covering both versions. In ambient coordinates
let U₀ and V₀ be the previous and current allowed spaces, D,E the
incoming and outgoing maps, R,S the current and next relation spaces.
Use R=S=0 for smooth subspaces, and full U₀,V₀ for presentations.
In representatives the cycles and boundaries are
    Z = V₀ ∩ E⁻¹(S),      Bdy = R + D(U₀).
The Čech identities give Bdy ⊆ Z. The answer is Z/Bdy, of dimension
    dim V₀ + dim S − dim(E(V₀)+S) − dim Bdy.
Indeed E followed by the quotient by S has rank dim(E(V₀)+S)−dim S.
All dimensions can thus be computed by ordinary matrix ranks.

Affine intersections are acyclic for quasi-coherent sheaves. Čech
therefore computes the requested cohomology. The complex is the
direct sum of its weight complexes and cohomology respects this
sum. Properness from completeness makes each total cohomology
space finite-dimensional. For these two facts see the Stacks Project
https://stacks.math.columbia.edu/tag/01X8 and
https://stacks.math.columbia.edu/tag/02O3 .

## A finite box by simultaneous approximation

Write all tests as a_i·m ≥ b_i. Take B ≥ max |b_i| and a positive
integer M > 2 max Σ_j |a_ij|. In the smooth rule take B=1, using
the two thresholds −1 and 0. With n≥1 set
    L = 2 B M^(n−1) + 1,    D = M L.
Suppose some |m_j| ≥ L. Consider t m modulo D for 0 ≤ t ≤ M^n,
using residues in [0,D). Partition each coordinate into M intervals
of length L. Two points land in the same box. Subtract the lower
index from the higher to get 1 ≤ k ≤ M^n and an integral v with
    |k m_j − D v_j| < L   for all j.
Then v is nonzero by the large coordinate. For every row,
    |k a_i·m − D a_i·v| < D/2,      k |b_i| < D/2.
If the test holds then a_i·v > −1, so a_i·v ≥ 0. If it fails then
a_i·v < 1, so a_i·v ≤ 0. Thus all distinct weights m+t v for
nonnegative integers t give exactly the same complex. Any nonzero
cohomology there contradicts finite dimension. Consequently it
suffices to keep |m_j| < L. This proves the algorithm terminates.

## Why the singular prescription matters

For X = P(1,1,2) over characteristic zero the ordinary second
exterior power has 11 global sections, whereas its reflexive hull
has 9. Here are local and global checks. At the vertex the chart
is A=k[x²,xy,y²]. Let M be the A-module of odd polynomials.
Derivations have images (a,b,c) of the three generators satisfying
    y²a+x²c = 2xyb.
Coprimality gives a=xf, c=yg, 2b=yf+xg with f,g odd, so T is M⊕M.
The presentation of M on x,y has relations (yh,−xh) for h odd.
Thus ∧² M is one residue field at the vertex, killed by the
maximal ideal. Moreover multiplication M⊗M → (x²,xy,y²) has
kernel one residue field: its antisymmetric generator is killed
by that ideal and nonzero modulo the ideal. Indeed the symmetric
square maps isomorphically to the ideal, since all relations on
x²,xy,y² are (yu,yv−xu,−xv) with u,v odd by the same coprimality.
These are exactly the induced symmetric relations.

Taking ∧² of M⊕M therefore gives three skyscraper lengths in the
kernel of the map to the reflexive determinant. Under the smooth
locus identification the local determinant is multiplication up
to a unit, with image the vertex ideal. Globally the reflexive
determinant is O(4), by the toric canonical divisor formula.
It has 5+3+1 weighted monomials, with evaluation at the vertex
surjective by the square of the weight-two coordinate. Thus the
answer is 3+(9−1)=11 since skyscraper sheaves have no H¹.

For context see Markus Perling on graded equivariant sheaves,
https://arxiv.org/abs/math/0205311 , Eisenbud–Mustaţă–Stillman
on toric cohomology via local cohomology,
https://arxiv.org/abs/math/0001159 , and Wei Hong and Maosong
Xiang on global smooth polyvectors, https://arxiv.org/abs/2609.14315 .

Lean verifies the finite-box theorem including the direct-sum
isomorphism, the quotient rank formula, the ordered Čech complex,
the smooth fan calculation with the actual exterior spaces and
the two polynomial relation lemmas for the example. The geometric
identifications, proper finiteness input and construction of local
presentations are given in the argument above.
-/

namespace OMA.S_mo_100972
noncomputable section
open scoped Classical
open Module
open scoped BigOperators DirectSum

variable {n : ℕ} {I : Type}
variable {k U V W : Type} [Field k] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module k U] [Module k V] [Module k W]

abbrev Weight (n : ℕ) := Fin n → ℤ

def pairing (a w : Weight n) : ℤ := ∑ j, a j * w j

/-- Membership of Laurent monomial weights on all the charts. -/
def pattern (a : I → Weight n) (b : I → ℤ) (w : Weight n) (i : I) : Prop :=
  b i ≤ pairing (a i) w

def width (n M B : ℕ) : ℤ := 2*(B:ℤ)*(M:ℤ)^(n-1)+1

def window (n M B : ℕ) : Finset (Weight n) :=
  Fintype.piFinset fun _ => Finset.Icc (1 - width n M B) (width n M B - 1)

/-- Restriction of the weight space decomposition to a finite list. -/
def project (K : Type) [Field K] (E : Weight n → Type)
    [∀ w, AddCommGroup (E w)] [∀ w, Module K (E w)] (s : Finset (Weight n)) :
    (⨁ w, E w) →ₗ[K] (∀ w : s, E w) :=
  LinearMap.pi (fun w => DirectSum.component K _ E w.val)

/-- Three terms of a weight complex. The domains allow the smooth subspace
    model and the relation spaces allow nonfree modules on singular fans. -/
structure Step (k U V W : Type) [Field k] [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [Module k U] [Module k V] [Module k W] where
  prev : Submodule k U
  mid : Submodule k V
  rel : Submodule k V
  afterRel : Submodule k W
  enter : U →ₗ[k] V
  leave : V →ₗ[k] W

def cycles (P : Step k U V W) := P.mid ⊓ P.afterRel.comap P.leave

def boundaries (P : Step k U V W) := P.rel ⊔ P.prev.map P.enter

abbrev Coh (P : Step k U V W) :=
  ↥(cycles P) ⧸ ((boundaries P).comap (cycles P).subtype)

def byRanks (P : Step k U V W) : ℕ :=
  finrank k P.mid + finrank k P.afterRel - finrank k ↥(P.mid.map P.leave ⊔ P.afterRel) -
    finrank k ↥(P.rel ⊔ P.prev.map P.enter)

abbrev TotalCoh (a : I → Weight n) (b : I → ℤ) (P : (I → Prop) → Step k U V W) :=
  ⨁ w : Weight n, Coh (P (pattern a b w))

/-- Ordered Čech tuples, using strings of length r in degree r−1. -/
abbrev Strings (J V : Type) (r : ℕ) := (Fin r → J) → V

def coboundary (k J V : Type) [Field k] [AddCommGroup V] [Module k V]
    (r : ℕ) : Strings J V r →ₗ[k] Strings J V (r+1) where
  toFun x c := ∑ i : Fin (r+1), (-1:k)^i.val • x (c ∘ i.succAbove)
  map_add' x y := by
    funext c
    simp [smul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext c
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _

/-- Membership on an intersection is tested only at rays shared by
    every cone in the tuple. The empty string has zero space. -/
def regular {J : Type} (σ : J → Set I) (L : I → Submodule k V) (r : ℕ) :
    Submodule k (Strings J V r) where
  carrier := {x | (r = 0 → x = 0) ∧ ∀ c i, (∀ j, i ∈ σ (c j)) → x c ∈ L i}
  zero_mem' := ⟨fun _ => rfl, fun _ i _ => (L i).zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩
    exact ⟨fun h => by rw [hx h,hy h,add_zero],
      fun c i hc => (L i).add_mem (px c i hc) (py c i hc)⟩
  smul_mem' := by
    rintro a x ⟨hx,px⟩
    exact ⟨fun h => by rw [hx h,smul_zero],
      fun c i hc => (L i).smul_mem a (px c i hc)⟩

def cechStep {J : Type} (σ : J → Set I) (L : I → Submodule k V) (q : ℕ) :
    Step k (Strings J V q) (Strings J V (q+1)) (Strings J V (q+2)) where
  prev := regular σ L q
  mid := regular σ L (q+1)
  rel := ⊥
  afterRel := ⊥
  enter := coboundary k J V q
  leave := coboundary k J V (q+1)

abbrev LogVectors (k : Type) [Field k] (n p : ℕ) :=
  ↥(ExteriorAlgebra.exteriorPower k p (Fin n → k))

/-- An invariant p-vector containing the primitive ray as a wedge factor. -/
def wedgeKernel (k : Type) [Field k] (p : ℕ) (a : Weight n) :
    Submodule k (LogVectors k n p) :=
  LinearMap.ker ((LinearMap.mulLeft k (ExteriorAlgebra.ι k (fun j => (a j : k)))).comp
    (ExteriorAlgebra.exteriorPower k p (Fin n → k)).subtype)

def rayLevel (z : I × Bool) : ℤ := if z.2 then 0 else -1

def rayRow (a : I → Weight n) (z : I × Bool) : Weight n := a z.1

def raySpace (k : Type) [Field k] (a : I → Weight n) (p : ℕ)
    (m : I × Bool → Prop) (i : I) : Submodule k (LogVectors k n p) :=
  if m (i,true) then ⊤ else if m (i,false) then wedgeKernel k p (a i) else ⊥

def polyStep (k : Type) [Field k] {J : Type} (σ : J → Set I) (a : I → Weight n)
    (p q : ℕ) (m : I × Bool → Prop) := cechStep σ (raySpace k a p m) q

abbrev PolyCoh (k : Type) [Field k] {J : Type} (σ : J → Set I) (a : I → Weight n)
    (p q : ℕ) := TotalCoh (rayRow a) rayLevel (polyStep k σ a p q)

/-- Tangent equation and the relation module needed on the singular
    chart of the weighted plane P(1,1,2). Use x²,xy,y² as coordinates. -/
def tangentEq {R : Type} [CommRing R] (x y a b c : R) : Prop :=
  y^2*a+x^2*c = 2*x*y*b

theorem main :
    (∀ (k : Type) [Field k] {n : ℕ} {I J : Type} [Fintype J]
      (σ : J → Set I) (a : I → Weight n) (p q M : ℕ), 0 < M →
      (∀ i, 2*(∑ j, |a i j|) < M) → ∀ [FiniteDimensional k (PolyCoh k σ a p q)],
      Function.Bijective (project k (fun w => Coh (polyStep k σ a p q
        (pattern (rayRow a) rayLevel w))) (window n M 1)) ∧
      finrank k (PolyCoh k σ a p q) = ∑ w ∈ window n M 1,
        byRanks (polyStep k σ a p q (pattern (rayRow a) rayLevel w))) ∧
    (∀ (k : Type) [Field k] {n : ℕ} {I : Type} (a : I → Weight n)
      (p : ℕ) (w : Weight n) (i : I),
      raySpace k a p (pattern (rayRow a) rayLevel w) i =
        if 0 ≤ pairing (a i) w then ⊤ else
        if pairing (a i) w = -1 then wedgeKernel k p (a i) else ⊥) ∧
    (∀ (k : Type) [Field k] {n : ℕ} (p : ℕ) (a : Weight n), (∃ j, (a j : k) ≠ 0) →
      ∀ x : LogVectors k n p, x ∈ wedgeKernel k p a ↔
        ∃ y : ExteriorAlgebra k (Fin n → k),
        x.val = ExteriorAlgebra.ι k (fun j => (a j:k)) * y) ∧
    (∀ (k J V : Type) [Field k] [AddCommGroup V] [Module k V] (r : ℕ) (x : Strings J V r),
      coboundary k J V (r+1) (coboundary k J V r x) = 0) ∧
    (∀ {n : ℕ} {I : Type} (a : I → Weight n) (b : I → ℤ) (M B : ℕ), 0 < M →
      (∀ i, 2*(∑ j, |a i j|) < M) → (∀ i, |b i| ≤ B) →
      ∀ w : Weight n, w ∉ window n M B → ∃ γ : ℕ → Weight n,
        Function.Injective γ ∧ ∀ t, pattern a b (γ t) = pattern a b w) ∧
    (∀ {n : ℕ} {I k U V W : Type} [Field k] [AddCommGroup U] [AddCommGroup V]
      [AddCommGroup W] [Module k U] [Module k V] [Module k W]
      [FiniteDimensional k V] [FiniteDimensional k W]
      (a : I → Weight n) (b : I → ℤ) (M B : ℕ), 0 < M →
      (∀ i, 2*(∑ j, |a i j|) < M) → (∀ i, |b i| ≤ B) →
      ∀ P : (I → Prop) → Step k U V W,
      (∀ w, boundaries (P (pattern a b w)) ≤ cycles (P (pattern a b w))) →
      ∀ [FiniteDimensional k (TotalCoh a b P)],
      Function.Bijective (project k (fun w => Coh (P (pattern a b w))) (window n M B)) ∧
      finrank k (TotalCoh a b P) = ∑ w ∈ window n M B, byRanks (P (pattern a b w))) ∧
    ∀ {R : Type} [CommRing R] [IsDomain R] (x y : R), Prime x → Prime y →
      (¬ x ∣ y) → (¬ y ∣ x) → ∀ a b c : R,
      (tangentEq x y a b c ↔ ∃ f g : R, a = x*f ∧ c = y*g ∧ 2*b = y*f+x*g) ∧
      (a*x^2+b*x*y+c*y^2 = 0 ↔ ∃ u v : R, a = y*u ∧ b = y*v-x*u ∧ c = -x*v) := by
  sorry

end
end OMA.S_mo_100972
