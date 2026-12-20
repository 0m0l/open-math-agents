import Mathlib.Init

/-!
Yes, no modification is needed. Use a rational section trivializing L
on the generic fiber. Triviality there and on geometric generic fibers
of divisors follows also from the closed-point hypothesis: spread out
on each stratum, apply generic base change to sections of L and its
inverse and their multiplication (rank of the product map after
shrinking); on a dense open the identity is in the image. Equivalently,
use constructibility of fiberwise isomorphisms. In the latter argument
at the generic point, descent from a field extension uses Hilbert 90
for scalar automorphisms on the proper geometrically integral generic
fiber. Its integrality follows by generic smoothness and connectedness.

The divisor D of this section is vertical. By flatness, vertical primes
lie over primes of Y. B indexes the finite set of prime divisors below
its support. At each b work over the strict henselization of the DVR.
I indexes the components of the special fiber F, including those not
in D. Clear denominators by m so that the coefficient of mD on each
component is h_i times the multiplicity of F there. All valuations
may be checked after strict henselization (unramified). The conclusion
gives integral coefficients on B, hence a Cartier divisor since Y is
smooth. Equality after pullback at every prime gives equality of Cartier
divisors on normal X.

Local inputs in each trait: minimum on finitely many components,
connectedness via the intersection graph, and the canonical section
of mD − qF whenever all its coefficients are nonnegative. On F its
line bundle is trivial, so the section is constant on each proper
reduced component, with equal values at intersections. A nowhere
vanishing section trivializes the power of L. For the last integral
step use Kummer exactness, proper base change on H¹(μ_m), and
surjectivity of the m-th power map on units of the special fiber
(finite-dimensional algebra over a separably closed field of
characteristic zero). A local trivialization expresses the original
section as a scalar from the fraction field on the generic fiber;
its valuation multiplies the fiber multiplicities.
No assumption of a reduced special fiber or of relative torsion.
-/
namespace OMA.S_mo_394454

def TraitData (I : Type) (a e : I → Int) : Prop :=
  ∃ (m : Nat) (h : I → Int) (edge : I → I → Prop),
    (0 < m ∧ ∀ i, 0 < e i ∧ (m:Int) * a i = e i * h i) ∧
    (∃ i, ∀ j, h i ≤ h j) ∧
    (∀ i (P : I → Prop), P i → (∀ j k, edge j k → P j → P k) → ∀ j, P j) ∧
    ∃ (Scalar : Type) (z : Scalar) (Pic H K : Type) (zero ell : Pic)
      (pow : Nat → Pic → Pic) (cl : H → Pic) (res : H → K),
    ∃ (zeroK : K) (PicF : Type) (ofK : K → PicF) (toF : Pic → PicF),
    (∀ q, (∀ i, q ≤ h i) → ∃ v : I → Scalar,
      (∀ i j, edge i j → v i = v j) ∧
      (∀ i, v i = z ↔ q < h i) ∧
      ((∀ i, v i ≠ z) → pow m ell = zero)) ∧
    (pow m ell = zero → ∃ x, cl x = ell) ∧
    (∀ x, ofK (res x) = toF (cl x)) ∧
    toF ell = toF zero ∧ (∀ t, ofK t = toF zero → t = zeroK) ∧
    ∃ trivial : H, cl trivial = zero ∧
      (res trivial = zeroK ∧ (∀ x y, res x = res y → x = y)) ∧
      ∃ (R : Type) (ord : R → Int) (val : R → I → Int),
        (∀ t i, val t i = ord t * e i) ∧
        (ell = zero → ∃ u, ∀ i, a i = val u i)

theorem main :
    ∀ (B : Type) (I : B → Type) (coeff mult : ∀ b, I b → Int),
    (∀ b, TraitData (I b) (coeff b) (mult b)) →
    ∃ d : B → Int, ∀ b i, coeff b i = d b * mult b i := by
  sorry

end OMA.S_mo_394454
