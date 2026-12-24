import Mathlib

/-!
# The geometric meaning of the sign in the functional equation

Source: https://mathoverflow.net/questions/297895
Asked by Alex Gavrilov.

Does every smooth projective variety X of dimension n over a finite field of size q
have sign (-1)^E in the functional equation of its zeta function, where E is its
Euler characteristic?

The opening sentence, beginning *Let X be a smooth projective variety*, is read
using the convention that a variety is an integral scheme of finite type over the
ground field. Projectivity is expressed by a closed immersion over that field into
some projective space, and n is the Krull dimension. The size q is the cardinality
of the ground field. In the displayed guess, t and T denote the same indeterminate.
The equation is an identity of real rational functions, with the positive square
root of q^n used for q^(n/2) and integer powers used for E.

For *its zeta function*, the characterization used is the value 1 at T = 0 and
the ordinary formal logarithmic derivative with coefficient of T^(r-1) equal to
the number of points over the degree r extension. The index m in the code denotes
r - 1. The degree r extension is represented by the splitting field of
U^(q^r) - U over the ground field.

For *the Euler characteristic of X*, E is represented by the order of its zeta
function at infinity, namely denominator degree minus numerator degree. This
order equals the Euler characteristic by the cohomological factorization of
the zeta function, in which each Frobenius characteristic factor has degree
equal to its Betti number.

Not stated here: the edited request for an explicit example with odd multiplicity
of the negative middle Frobenius eigenvalue, the interpretation of the sign, and
the identity after quadratic base extension. The theorem states the original
guess, which is the equality these follow-up questions concern.

Controls over F₃: at T = 1/2, the left and guessed right sides agree for P¹, P²,
and the split quadric x² - y² = z² - w², using their zeta products. The split and
nonsplit quadrics have E = 4. Enumeration of normalized projective coordinates
over F₃, F₉, and F₂₇ gave 16, 100, 784 points for the split quadric and 10, 100, 730
for the nonsplit quadric x² - y² = z² + w² from the final edit. These match the
zeta products with reciprocal poles 1, 3, 3, 9 and 1, 3, -3, 9, respectively.
At T = 1/2 the nonsplit quadric gives -81/35 on the left and 81/35 on the guessed
right, a counterexample in dimension two.
-/

namespace OMA.S_mo_297895

open AlgebraicGeometry CategoryTheory

universe u

noncomputable instance (k : Type u) [Field k] (d : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k) :=
  MvPolynomial.gradedAlgebra

noncomputable def projectiveSpaceMap (k : Type u) [Field k] (d : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k) ⟶ Spec (CommRingCat.of k) :=
  let grading := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k
  let constants : k →+* ↥(grading 0) :=
    MvPolynomial.C.codRestrict (SetLike.GradeZero.subring grading)
      (MvPolynomial.isHomogeneous_C (Fin (d + 1)))
  Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom constants)

def IsProjectiveOver {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) :
    Prop :=
  ∃ (d : ℕ) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k)),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceMap k d = f

abbrev FiniteExtension (k : Type u) [Field k] [Finite k] (r : ℕ) :=
  (Polynomial.X ^ (Nat.card k ^ r) - Polynomial.X : Polynomial k).SplittingField

noncomputable def pointCount {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (r : ℕ) : ℕ :=
  Nat.card { x : Spec (CommRingCat.of (FiniteExtension k r)) ⟶ X //
    x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (FiniteExtension k r))) }

def IsZetaFunction {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (Z : RatFunc ℝ) : Prop :=
  let P := Z.num.toPowerSeries
  let Q := Z.denom.toPowerSeries
  let counts := PowerSeries.mk fun m => (pointCount f (m + 1) : ℝ)
  PowerSeries.constantCoeff P = PowerSeries.constantCoeff Q ∧
    PowerSeries.constantCoeff Q ≠ 0 ∧
    PowerSeries.derivative ℝ P * Q - P * PowerSeries.derivative ℝ Q = counts * P * Q

noncomputable def eulerCharacteristic (Z : RatFunc ℝ) : ℤ :=
  (Z.denom.natDegree : ℤ) - (Z.num.natDegree : ℤ)

theorem main :
    ∀ (k : Type u) [Field k] [Finite k] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)) (n : ℕ)
      (hIntegral : IsIntegral X) (hSmooth : Smooth f) (hProjective : IsProjectiveOver f)
      (hDim : topologicalKrullDim (↑X : Type u) = ((n : ℕ∞) : WithBot ℕ∞))
      (Z : RatFunc ℝ) (hZeta : IsZetaFunction f Z),
    let q : ℝ := Nat.card k
    let T : RatFunc ℝ := RatFunc.X
    let E := eulerCharacteristic Z
    RatFunc.eval (RatFunc.C (K := ℝ)) ((RatFunc.C (q ^ n) * T)⁻¹) Z =
      (-RatFunc.C (Real.sqrt (q ^ n)) * T) ^ E * Z := by
  sorry

end OMA.S_mo_297895
