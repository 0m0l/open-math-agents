import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Two different divisorial contractions of the required kind

Source: https://mathoverflow.net/questions/375897 (user125056 and clarification).
Credit: @Cameron-Lyons (Codex)

No to both questions, even with normal projective targets over ℂ
and an isomorphism off the stated divisor. The following comparison
uses n for the dimension of an auxiliary vector space.

* n = 5 gives a three-dimensional image, terminal singularities
  and multiplicity 4 everywhere along the image.
* n = 6 gives a four-dimensional image and canonical nonterminal
  singularities. The multiplicity is 2 at a general image point
  and 6 along a smooth curve where the fiber dimension jumps.

## Construction and smoothness

Let G = Gr(2,V) with dim V = n and take a nondegenerate symmetric
bilinear form B. Write H for the Plücker hyperplane class. Let X
be a general section of G by c = 2n − 10 Plücker hyperplanes,
written as alternating forms A_i. Thus X is a smooth sixfold.
The divisor D is det(B restricted to U) = 0, with U the varying
plane. In orthonormal coordinates the determinant is the sum of
the squares of the Plücker coordinates, so D is cut by a quadric.
Its singular locus is Y, the section of the totally isotropic
Grassmannian by the same hyperplanes.

In fact at an isotropic plane the derivative of the restricted
form on Hom(U,V/U) is onto Sym² U*. Pairing with U maps V/U
onto U*, and symmetrization is onto. Away from this stratum,
at a rank-one restriction, moving a vector spanning the radical
changes its self-pairing to first order. Thus the determinant is
smooth there. The isotropic locus has codimension three and is
irreducible. Indeed isotropic flags of a line in such a plane
fiber over the smooth quadric of lines with fibers the quadrics
of isotropic lines in the nondegenerate space r^⊥/r of dimension
n−2. These are smooth connected quadrics for both n. Bertini
applied successively on G, the isotropic locus and the smooth
stratum of the determinant gives the assertions for X, including
a smooth irreducible Y of dimension three. The three Gram entries
are local parameters transverse to Y. The blow-up Z along Y
resolves D since its transverse equation is ac−b². Its strict
transform T is smooth. The exceptional divisor of Z → X is E.

## The second morphism

Use the symmetric tensor S obtained by inserting the adjugate of
the Gram matrix into Sym² V. For the Plücker bivector P this is
the form (l,k) ↦ B(P l,P k) on the dual space. Its entries are
quadrics with base ideal exactly the three Gram entries locally,
since inclusion of the plane splits locally. Their graph is Z.
With S represented by a nonzero symmetric matrix (a,b,b,c) in a
two-frame (u,v), the only additional relation is
    (Buu, Buv, Bvv) = t (c,−b,a).
This includes every projective direction over Y. The map
f : Z → W to the reduced projective image of the tensor system
has pullback class M = 2H−E. The divisor T = 2H−2E has equation
ac−b² = 0 on the graph. Off it the plane is the image of S as
a map from the dual, giving a regular inverse on the rank-two
locus. This works also above Y for invertible tensor directions.

Rank-one tensors give squares of lines r on the quadric Q of
isotropic lines, in its Veronese embedding. Their fibers are
the projective spaces of lines in the kernels on r^⊥/r of
the rows A_i(r,−). Indeed U contains r and is orthogonal to r,
and these are precisely the remaining linear conditions on U/r.
This flag description is scheme theoretic. In a frame starting
with r the projective tensor is (1,0,0) and the Gram equations
are Brr = Brv = 0. Conversely these equations give the graph
point. With no rows the fibers are planes, and with two rows
on a four-space they are at least lines. Every r occurs and
the image has dimension n−2.

For n = 6 the rows have rank two in general and never rank zero
for general A_i. At any fixed r evaluation onto the space of
pairs of rows is surjective, and simultaneous vanishing has
codimension eight, greater than dim Q = 4. Rank one does occur.
For example choose the first alternating form nondegenerate.
An eigenvector of the invertible B-skew operator it defines
is isotropic and annihilates its row on r^⊥/r.

Near a rank-one value pivot on a unit entry. After eliminating
one coordinate the incidence T has equation h(z)·w = 0 with
[w] in P² and z local coordinates on Q. At h = 0 smoothness
of T requires the derivative of h to be onto the space of
three row entries. Otherwise a nonzero annihilating w would
give a singular point. Thus the jump locus is a smooth curve.
Its inverse image has dimension three, so the open projective
bundle over the complement is dense in the smooth divisor T.
This proves irreducibility and gives exactly one exceptional
divisor in both examples.

## Normality and the local rings of W

Normalize by l(S l) = 1 and put x = S l. Then S = x xᵀ + y yᵀ,
where l x = 1, l y = 0 and y is unique up to sign. Explicitly
in the graph frame y is a square root of ac−b² times P l.
The equations for this double cover are
    Bxx = Byy,   Bxy = 0,   A_i(x,y) = 0.
For y nonzero the reverse construction takes the frame (x,y)
with identity matrix. For y zero use any of the kernel lines
above. The affine image ring is the invariant ring. In fact x
and all products of two y entries are recovered from S, and
they generate the invariants, also after imposing the equations
by averaging a lift. The local models below are reduced.

Around an isotropic line use Witt coordinates for which B is
R on n−2 coordinates plus a hyperbolic pair, with l the first
hyperbolic coordinate. Solve the first two equations as
    x = (z,1,(Rww−Rzz)/2),   y = (w,0,−Rzw).
The remaining equations are rows M_i(z,w) times w, with M_i
even in w and at w = 0 the incidence rows considered above.
Where the rows have full rank, the implicit function theorem
eliminates c odd variables equivariantly. This gives a smooth
factor of dimension n−2 times the quotient of affine (8−n)-space
by simultaneous negation.

At a rank jump eliminate one odd variable by the same pivot.
The remaining row has three even entries whose derivatives
in z are independent by the flag calculation. Use these entries
as three coordinates s_i together with a fourth coordinate u
and the three surviving odd variables w_i. The analytic inverse
function theorem gives the exact model
    ∑ s_i w_i = 0,  i = 1,2,3,   modulo w ↦ −w.
The cover is a smooth line times a five-dimensional ordinary
quadric cone. It is normal by the hypersurface criterion.
All the finite invariant rings are normal. Together with the
isomorphism off T this proves normality of W.

## Canonical classes and multiplicities

Adjunction on the Grassmannian with tangent bundle Hom(U,V/U)
and the codimension-three blow-up formula give
    K_Z = (n−10)H + 2E = (n−8)M + (6−n)T/2.
Pushing forward gives K_W linearly equivalent over the rationals
to (n−8) times the tensor hyperplane class, so it is ℚ-Cartier.
The discrepancy is exactly (6−n)/2 since T has degree −2 on
a line in a fiber. Indeed H has degree one there and M degree
zero. Z is smooth with just one smooth exceptional divisor,
so this proves the claimed singularity classes everywhere.

For the general local models use degree one for the fixed
variables and for each quadratic product of odd variables.
The even monomials in k odd variables in degree j are counted
by choose(2j+k−1,k−1). At the jump the equation is odd, so
its invariant multiples come from the odd part of the polynomial
ring. An odd monomial with w-degree 2j+1 becomes one with w-degree
2j+2 and one more fixed variable, a shift of two. Multiplication
is injective. Thus before adjoining four fixed variables the
series is the even series in three variables minus the odd
series shifted by two. These standard graded rings give the
associated graded rings at the origins, unchanged by completion.
The Hilbert series with denominator (1−t)^6 have numerators
1+3t, 1+t and 1+4t+t² respectively. Equivalently the sixth
differences of the cumulative dimensions stabilize to 4, 2, 6.

Lean checks the coordinate models, including the exact exceptional
image, fibers, sign quotient equations and polynomial generators,
the divisor-class identity, transversality test and all-degree
multiplicity calculations. The geometric applications of Bertini,
the graph construction of a blow-up, analytic coordinates,
normality and the canonical divisor formulas are given above.
-/

namespace OMA.S_mo_375897
noncomputable section
open scoped Classical
open Module

variable {V : Type} [AddCommGroup V] [Module ℂ V] {I : Type}

/-- Symmetric tensors as maps from the dual into the vector space. -/
abbrev Tensor (W : Type) [AddCommGroup W] [Module ℂ W] := Dual ℂ W → W
abbrev Form (W : Type) [AddCommGroup W] [Module ℂ W] := W →ₗ[ℂ] W →ₗ[ℂ] ℂ

def frame (u v : V) : Prop :=
  ∃ l k : Dual ℂ V, l u = 1 ∧ l v = 0 ∧ k u = 0 ∧ k v = 1

def plane (u v : V) : Set V := {x | ∃ s t : ℂ, x = s • u + t • v}

def wedge (u v : V) (l : Dual ℂ V) : V := l u • v - l v • u

def outer (x : V) : Tensor V := fun l => l x • x

def mat (u v : V) (a b c : ℂ) : Tensor V :=
  fun l => (a * l u + b * l v) • u + (b * l u + c * l v) • v

def quadric (B : Form V) (u v : V) : ℂ := B u u * B v v - (B u v)^2

def gram (B : Form V) (u v : V) : Tensor V :=
  mat u v (B v v) (-(B u v)) (B u u)

def symmetric (B : Form V) := ∀ x y, B y x = B x y
def skewFamily (A : I → Form V) := ∀ i x, A i x x = 0

/-- In a two-frame, the graph of the resolved system is obtained by
    setting the three entries of the restricted Gram form equal to a
    common scalar times the adjugate of the tensor. -/
def Graph (B : Form V) (A : I → Form V) (U : Set V) (S : Tensor V) : Prop :=
  ∃ (u v : V) (a b c t : ℂ), frame u v ∧ U = plane u v ∧ (∀ i, A i u v = 0) ∧
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ B u u = t*c ∧ B u v = -(t*b) ∧ B v v = t*a ∧
    S = mat u v a b c

def Chart (B : Form V) (A : I → Form V) (l : Dual ℂ V) (x y : V) : Prop :=
  l x = 1 ∧ l y = 0 ∧ B x x = B y y ∧ B x y = 0 ∧ ∀ i, A i x y = 0

def Cover (x y : V) : Tensor V := outer x + outer y

def direction (B : Form V) (A : I → Form V) (l : Dual ℂ V) (x : V) :
    V →ₗ[ℂ] ((ℂ × ℂ) × (I → ℂ)) :=
  (l.prod (B x)).prod (LinearMap.pi (fun i => A i x))

/-- The graph in an affine tensor chart. Its exceptional fibers use
    projective directions w. The scalar z is a coordinate of weight −2
    under rescaling w. -/
def Lift (B : Form V) (A : I → Form V) (l : Dual ℂ V) (U : Set V) (S : Tensor V) : Prop :=
  ∃ (x w : V) (z : ℂ), l x = 1 ∧ l w = 0 ∧ w ≠ 0 ∧ U = plane x w ∧
    S = outer x + z • outer w ∧ B x x = z * B w w ∧ B x w = 0 ∧ ∀ i, A i x w = 0

/-- Witt coordinates, with first isotropic coordinate normalized to 1
    on x and 0 on y. -/
abbrev Witt (W : Type) := W × ℂ × ℂ

def polar (R : Form V) (x y : Witt V) : ℂ :=
  R x.1 y.1 + x.2.1 * y.2.2 + x.2.2 * y.2.1

def basePt (R : Form V) (z : V) : Witt V := (z,1,-R z z / 2)
def oddPt (R : Form V) (z w : V) : Witt V := (w,0,-R z w)
def evenPt (R : Form V) (z w : V) : Witt V := (z,1,(R w w - R z z) / 2)

/-- Rows of a matrix with coefficients even in w. -/
def row (R : Form V) (L : Form (Witt V)) (z w v : V) : ℂ :=
  L (basePt R z) (oddPt R z v) + R w w / 2 * L (0,0,1) (oddPt R z v)

abbrev SeqInt := ℕ → ℤ

/-- Monomial counts in the variables on which the sign acts. -/
def monomials (r d : ℕ) : ℤ := Fintype.card (Sym (Fin r) d)
def evens (r : ℕ) : SeqInt := fun n => monomials r (2*n)
def odds (r : ℕ) : SeqInt := fun n => monomials r (2*n+1)

def shiftTwo (f : SeqInt) : SeqInt
  | 0 => 0
  | 1 => 0
  | n+2 => f n

/-- Prefix sums adjoin one variable of degree one to a Hilbert series. -/
def accum (f : SeqInt) (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n+1), f i

def adjoinVars : ℕ → SeqInt → SeqInt
  | 0, f => f
  | n+1, f => accum (adjoinVars n f)

def difference (f : SeqInt) : SeqInt
  | 0 => f 0
  | n+1 => f (n+1) - f n

def differences : ℕ → SeqInt → SeqInt
  | 0, f => f
  | n+1, f => differences n (difference f)

/-- Six-dimensional local graded rings. At a rank jump the equation
    has odd sign, one fixed variable and one odd variable. Its
    invariant multiples come from the odd summand with a shift by two. -/
def regularStratum (r : ℕ) : SeqInt := adjoinVars (6-r) (evens r)
def jumpStratum : SeqInt := adjoinVars 4 (evens 3 - shiftTwo (odds 3))

def hvec (a b c : ℤ) : SeqInt
  | 0 => a
  | 1 => b
  | 2 => c
  | _+3 => 0

abbrev Poly (J K : Type) := MvPolynomial (J ⊕ K) ℂ

open MvPolynomial in
def fixedRing (J K : Type) : Subalgebra ℂ (Poly J K) :=
  Algebra.adjoin ℂ ({p | ∃ j, p = X (Sum.inl j)} ∪
    {p | ∃ k l, p = X (Sum.inr k) * X (Sum.inr l)})

open MvPolynomial in
def reflection (J K : Type) : Poly J K →ₐ[ℂ] Poly J K :=
  aeval (fun i => match i with
    | Sum.inl j => X (Sum.inl j)
    | Sum.inr k => -X (Sum.inr k))

def contracts (B : Form V) (A : I → Form V) (S : Tensor V) : Prop :=
  ∃ U U' : Set V, Graph B A U S ∧ Graph B A U' S ∧ U ≠ U'

def headForm : Dual ℂ (Witt V) where
  toFun x := x.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def splitForm (R : Form V) : Form (Witt V) where
  toFun x :=
    { toFun := polar R x
      map_add' y z := by simp [polar]; ring
      map_smul' a y := by simp [polar]; ring }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change polar R (x+y) z = polar R x z + polar R y z
    simp [polar]
    ring
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    change polar R (a • x) z = a * polar R x z
    simp [polar]
    ring

/-- Concrete coordinate assertions for the two blow-ups. Here n is
    the ambient vector dimension, c the number of linear sections,
    b the dimension of the image quadric and k the generic dimension
    of the vector kernel whose lines form a fiber. The last entries
    give twice the discrepancy and the generic multiplicity. -/
def Model (n c b k : ℕ) (a μ : ℤ) : Prop :=
  2 * (n-2) = 6+c ∧ n = b+2 ∧
  (∀ {W J : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Fintype J],
    finrank ℂ W = n → Fintype.card J = c →
    ∀ (B : Form W) (A : J → Form W), symmetric B → skewFamily A →
      (∀ U S, Graph B A U S → ∃ l : Dual ℂ W, l (S l) = 1) ∧
      (∀ l U S, Graph B A U S ∧ l (S l) = 1 ↔ Lift B A l U S) ∧
      (∀ (l : Dual ℂ W) U S, Graph B A U S → l (S l) = 1 →
        S ≠ outer (S l) → U = Set.range S) ∧
      (∀ (l : Dual ℂ W) (S : Tensor W), l (S l) = 1 →
        (contracts B A S ↔ S = outer (S l) ∧ B (S l) (S l) = 0)) ∧
      (∀ (l : Dual ℂ W) x U, l x = 1 → (Graph B A U (outer x) ↔ B x x = 0 ∧
        ∃ w ∈ LinearMap.ker (direction B A l x), w ≠ 0 ∧ U = plane x w)) ∧
      (∀ (l : Dual ℂ W) x,
        let r := finrank ℂ (LinearMap.range (direction B A l x))
        let j := finrank ℂ (LinearMap.ker (direction B A l x))
        j ≥ 2 ∧ (r = 2+c → j = k ∧ b+(j-1) = 5) ∧ (n = 6 → r = 3 → j = 3)) ∧
      (∀ (l : Dual ℂ W) S, ((∃ U, Graph B A U S) ∧ l (S l) = 1) ↔
        ∃ x y, Chart B A l x y ∧ S = Cover x y) ∧
      (∀ l x y u v, Chart B A l x y → Chart B A l u v →
        (Cover x y = Cover u v ↔ x = u ∧ (y = v ∨ y = -v)))) ∧
  (∀ {W J : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Fintype J],
    finrank ℂ W = b → Fintype.card J = c →
    ∀ (R : Form W) (A : J → Form (Witt W)), symmetric R → skewFamily A →
      (∀ S, (contracts (splitForm R) A S ∧ headForm (S headForm) = 1) ↔
        ∃ z, S = outer (basePt R z)) ∧
      ∀ z, (outer (basePt R z) headForm).1 = z) ∧
  (∀ {P : Type} [AddCommGroup P] (H E : P),
    (2:ℤ) • (((n:ℤ)-10) • H + (2:ℤ) • E) =
      (2*((n:ℤ)-8)) • ((2:ℤ) • H - E) + a • ((2:ℤ) • H - (2:ℤ) • E)) ∧
  ∀ d, 2 ≤ d → differences 6 (accum (regularStratum k)) d = μ

theorem main :
    Model 5 0 3 3 1 4 ∧ Model 6 2 4 2 0 2 ∧
    (∀ d, 2 ≤ d → differences 6 (accum jumpStratum) d = 6) ∧
    (∀ (n : ℕ) (u v : Fin n → ℂ),
      ∑ i, ∑ j, (u i * v j - u j * v i)^2 =
        2 * ((∑ i, (u i)^2)*(∑ i, (v i)^2) - (∑ i, u i*v i)^2)) ∧
    (∀ {W : Type} [AddCommGroup W] [Module ℂ W] (B : Form W), symmetric B →
      ∀ u v (l k : Dual ℂ W), k (gram B u v l) = B (wedge u v l) (wedge u v k)) ∧
    (∀ {W : Type} [AddCommGroup W] [Module ℂ W] (B : Form W) (u v : W)
      (a b c t : ℂ) (l : Dual ℂ W), frame u v → B u u = t*c → B u v = -(t*b) →
      B v v = t*a → l (mat u v a b c l) = 1 →
      quadric B u v = t^2*(a*c-b^2) ∧ gram B u v = t • mat u v a b c ∧
      (a*c-b^2 = 0 ↔ mat u v a b c = outer (mat u v a b c l))) ∧
    (∀ {W : Type} [AddCommGroup W] [Module ℂ W] (l : Dual ℂ W) (x u v : W),
      l x = 1 → l u = 0 → l v = 0 → u ≠ 0 →
      (plane x u = plane x v ↔ ∃ c : ℂ, c ≠ 0 ∧ u = c • v)) ∧
    (∀ {W : Type} [AddCommGroup W] [Module ℂ W] (R : Form W) (x y : Witt W),
      x.2.1 = 1 ∧ y.2.1 = 0 ∧ polar R x x = polar R y y ∧ polar R x y = 0 ↔
      x = evenPt R x.1 y.1 ∧ y = oddPt R x.1 y.1) ∧
    (∀ {W : Type} [AddCommGroup W] [Module ℂ W] (R : Form W) (L : Form (Witt W))
      (z w v u : W) (a : ℂ),
      L (evenPt R z w) (oddPt R z w) = row R L z w w ∧
      row R L z (-w) v = row R L z w v ∧
      row R L z w (v + a • u) = row R L z w v + a * row R L z w u ∧
      row R L z 0 v = L (basePt R z) (oddPt R z v)) ∧
    (∀ {W X : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      [AddCommGroup X] [Module ℂ X] (D : X →ₗ[ℂ] Dual ℂ W),
      (∀ v : W, v ≠ 0 → ∃ x : X, D x v ≠ 0) → Function.Surjective D) ∧
    (∀ {J K : Type} (p : Poly J K), reflection J K p = p → p ∈ fixedRing J K) ∧
    (∀ {R : Type} [CommRing R] [IsDomain R] (σ : R →+* R) (f g : R),
      f ≠ 0 → σ f = -f → (σ (f*g) = f*g ↔ σ g = -g)) := by
  sorry

end
end OMA.S_mo_375897
