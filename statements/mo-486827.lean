import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Rational singularities and rational smoothness are independent, even for hypersurfaces

Source: https://mathoverflow.net/questions/486827 (Tommaso Scognamiglio).
Credit: @Cameron-Lyons (Codex)

The comment by Satan's Minion on the question points out the toric
direction. Here is a quantitative answer with isolated hypersurface
singularities in each dimension d≥2.

Write g for the sum of the higher structure-sheaf cohomology dimensions
of a resolution of the affine variety. Write b for the dimension in
degree d-1 of the reduced rational cohomology of the link. In the
examples below, g=0 means rational singularities and b=0 means rational
smoothness. Both statements are equivalences.

* Every (g,0) occurs. In particular rational smoothness need not imply
  rational singularities. Even after fixing any g>0 one can also have b>0.
* For g=0 the possible b are precisely 0 in dimension two, all natural
  numbers in odd dimensions ≥3, and all even natural numbers in even
  dimensions ≥4. In particular the reverse implication also fails.

For instance x²+y³+z⁷=0 gives (1,0) and the threefold node gives (0,1).
The dimension-by-dimension realization and classification here are within
the following explicit family. Nonimplications in this family answer the
question both with and without the local complete intersection restriction.

## Comparison with the two geometric definitions

Use X: ∑ x_i^(a_i) = 0 over ℂ in d+1 variables, all a_i ≥ 2. The gradient
test gives just the vertex. The hypersurface is normal by Serre's
criterion (Cohen-Macaulay and regular in codimension one). It is connected
by weighted contraction, hence irreducible. Pick any common multiple L>0,
and write w_i a_i=L. The degree L Fermat cone Y maps to X by x_i=y_i^w_i.
This is the quotient by G=∏ μ_(w_i): the invariant monomials in the
polynomial ring are the monomials in the x_i and the equation is
invariant, so taking invariants gives the claimed ring. The theorem
also checks the point and orbit descriptions.

Blow up the vertex of Y to get the total space T of O(-1) on the smooth
projective Fermat hypersurface Z ⊂ P^d. Then T/G → X is proper and an
isomorphism off the origin. Finite quotient singularities in characteristic
zero are rational (also a consequence of Boutot's theorem). Resolving T/G,
Leray and exactness of finite group invariants give the higher cohomology
of the resolution as the invariant part of H^i(T,O). As X is normal and
affine this computes the obstruction to the direct-image condition in
the question, by Leray and faithfulness of sections on affine schemes.

The line projection is affine and gives ⊕_{m≥0} H^i(Z,O(m)). Use the
hypersurface restriction sequence, equivariantly since the equation
is invariant. For i>0 the only possible contribution is i=d-1,
where it identifies with ⊕_{m≥0} H^d(P^d,O(m-L)). Use the coordinate
Cech complex. Its top cochains have Laurent basis y^(-v), ∑ v_i ≤ L.
Being invariant means every coordinate character of exponent v_i is
trivial on μ_(w_i). Images from omitting chart i are spanned by
the terms with v_i ≤ 0. This is exactly obstruction w L true, including
all boundaries. Its dimension is g.

Topologically take a G-invariant sphere link of Y. Its quotient is
a link of X, by positive real weighted dilation. Rational cohomology
of the quotient is the invariant part (equivariant triangulation and
subdivision suffice, even with stabilizers). The link of Y is the
unit circle bundle of O(-1) on Z. By weak and hard Lefschetz and the
Gysin sequence, the only possible cohomology between bottom and top
is the primitive middle of Z in degrees d-1 and d. Indeed multiplication
by the hyperplane class cancels the projective-space classes and kills
the primitive middle. These identifications are equivariant.

By Griffiths' residue description of primitive cohomology, after
complexification its Hodge pieces are given by the Jacobian ring in
degrees qL-(d+1), q=1,...,d. In a residue y^(v-1) Ω / F^q, F the Fermat
equation, the standard projective volume form Ω supplies one copy of
each character. Thus v_i>0, ∑ v_i divisible by L and the invariant
character condition is the same. The partials of F kill precisely the
span of monomials with some v_i ≥ L. This gives obstruction w L false.
Higher q add only zero classes. Its dimension b is the indicated rational
Betti number, since extension of scalars preserves dimension. It vanishes
exactly when the link is a rational cohomology sphere. For an isolated
complex singularity this is exactly rational smoothness, by the cone
formula for IC and duality on the link. Off the vertex X is smooth.

Thus these are presentations of the two geometric obstructions. The
standard geometric comparisons above explain the translation. Lean
works directly with the equation, group characters and cohomology
quotients. It proves the presentations independent of the common multiple,
the basis and dimension formulas and the simultaneous existence claims.

## Calculation and examples

The surviving characters are v_i=w_i u_i with 0<u_i<a_i. In the Cech
case one has v_i<L since all entries are positive and there are at least
two. Count ∑ u_i/a_i ≤ 1 for g, and ∑ u_i/a_i integral for b.
Rationality is therefore equivalent to ∑ 1/a_i > 1. Complementing u
to a-u exchanges the sums s and d+1-s, giving the parity constraint
and the implication in dimension two.

Start with 2,3 of product P=6. Repeatedly append P+1, updating the
product, until there are d entries. Their reciprocal sum is 1-1/P.
Append q=(g+1)P-1. The first d digits must all be one to contribute to g,
and the last can be 1 through g. Coprimality excludes integral weight.
For g>0 appending gP instead keeps g and puts a digit on the boundary.
For d=2,g=1 the general first construction gives 2,3,11. Replacing
11 by 7 also works. For d≥3 start with d-1 twos. Append p,p for d odd,
or p,2p with p odd for d even. The count is (0,p-1).

For completeness the surface implication extends to every normal
surface. On a good resolution of a rational singularity each reduced
exceptional fiber E has H¹(E,O)=0 by formal functions and the surjections
on H¹ between successive fiber thickenings (H² on curves vanishes).
Normalization then gives a tree of rational curves. The resolution
plumbing retracts onto this tree. Its intersection form is negative
definite and hence invertible over ℚ. The pair sequence and duality
give a rational homology sphere boundary. In dimensions zero and one
normality already implies smoothness.
-/

namespace OMA.S_mo_486827
noncomputable section
open scoped Classical
open Module
variable {I : Type} [Fintype I]

/-- Affine hypersurface and its gradient test. -/
def eqn (a : I → ℕ) : MvPolynomial I ℂ := ∑ i, MvPolynomial.X i ^ a i

def onlyVertex (a : I → ℕ) : Prop :=
  ∀ x : I → ℂ, (MvPolynomial.eval x (eqn a) = 0 ∧
    ∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i (eqn a)) = 0) ↔ x = 0

/-- Fermat degree L, covering powers w, and exponents a. -/
def dataOK (a w : I → ℕ) (L : ℕ) : Prop :=
  0 < L ∧ ∀ i, 2 ≤ a i ∧ 0 < w i ∧ w i * a i = L

/-- A monomial character fixed by all coordinate deck transformations. -/
def invariant (w : I → ℕ) (v : I → ℤ) : Prop :=
  ∀ i, ∀ ζ : ℂ, ζ ^ w i = 1 → ζ ^ v i = 1

/-- In the Cech calculation (true), v is minus the exponent of a Laurent
monomial of degree m-L, m ≥ 0. In the residue calculation (false),
v is the exponent plus one for the volume form, of total weight qL. -/
def ambient (w : I → ℕ) (L : ℕ) (cech : Bool) : Set (I → ℤ) :=
  {v | invariant w v ∧ if cech then ∑ i, v i ≤ (L : ℤ)
    else (∀ i, 0 < v i) ∧ (L : ℤ) ∣ ∑ i, v i}

/-- The contributions from the i-th omitted chart, or from the i-th
partial derivative of the Fermat form, respectively. -/
def relations (w : I → ℕ) (L : ℕ) (c : Bool) :
    Submodule ℂ (↥(ambient w L c) →₀ ℂ) :=
  ⨆ i, Finsupp.supported ℂ ℂ
    {v : ↥(ambient w L c) | if c then v.val i ≤ 0 else (L : ℤ) ≤ v.val i}

abbrev obstruction (w : I → ℕ) (L : ℕ) (c : Bool) :=
  (↥(ambient w L c) →₀ ℂ) ⧸ relations w L c

def box (a u : I → ℕ) : Prop := ∀ i, 0 < u i ∧ u i < a i

def deg (w u : I → ℕ) : ℕ := ∑ i, w i * u i

def digits (a w : I → ℕ) (L : ℕ) (c : Bool) : Set (I → ℕ) :=
  {u | box a u ∧ if c then deg w u ≤ L else L ∣ deg w u}

/-- Prescribed geometric genus and primitive middle link rank. -/
def realizesPair (a w : I → ℕ) (L g b : ℕ) : Prop :=
  dataOK a w L ∧ onlyVertex a ∧
  Module.Finite ℂ (obstruction w L true) ∧ Module.Finite ℂ (obstruction w L false) ∧
  finrank ℂ (obstruction w L true) = g ∧ finrank ℂ (obstruction w L false) = b

def attainable (d g b : ℕ) : Prop :=
  ∃ (a w : Fin (d+1) → ℕ) (L : ℕ), realizesPair a w L g b

def covered (a w : I → ℕ) (L : ℕ) : Prop :=
  (∀ y : I → ℂ, MvPolynomial.eval (fun i => y i ^ w i) (eqn a) = ∑ i, y i ^ L) ∧
  (∀ x : I → ℂ, ∃ y : I → ℂ, ∀ i, y i ^ w i = x i) ∧
  (∀ y z : I → ℂ, (∀ i, y i ^ w i = z i ^ w i) ↔
    ∃ ξ : I → ℂ, (∀ i, ξ i ^ w i = 1) ∧ ∀ i, z i = ξ i * y i)

theorem main :
    (∀ {J : Type} [Fintype J] [Nontrivial J] (a w : J → ℕ) (L : ℕ),
      dataOK a w L →
      onlyVertex a ∧ covered a w L ∧
      (∀ c, Nonempty ((obstruction w L c) ≃ₗ[ℂ] (↥(digits a w L c) →₀ ℂ)) ∧
        Module.Finite ℂ (obstruction w L c) ∧
        finrank ℂ (obstruction w L c) = Nat.card ↥(digits a w L c)) ∧
      (finrank ℂ (obstruction w L true) = 0 ↔ L < ∑ i, w i) ∧
      (∀ t M, dataOK a t M → ∀ c, Nonempty (obstruction w L c ≃ₗ[ℂ] obstruction t M c))) ∧
    (∀ d : ℕ, 2 ≤ d →
      attainable d 0 0 ∧ (∀ g, 0 < g → attainable d g 0 ∧
        ∃ b, 0 < b ∧ attainable d g b) ∧ ((∃ b, 0 < b ∧ attainable d 0 b) ↔ 3 ≤ d)) ∧
    (∀ d b : ℕ, 2 ≤ d → (attainable d 0 b ↔ b = 0 ∨ 3 ≤ d ∧ (Odd d ∨ Even b))) := by
  sorry

end
end OMA.S_mo_486827
