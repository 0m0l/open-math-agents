import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
A coefficient test for the first question, in homogeneous coordinates.
It applies in every degree. For quadratic P,Q use the homogeneous one-form
(-Z Qh, Z Ph, X Qh - Y Ph) in coordinates (X,Y,Z), with Ph,Qh their
degree-two homogenizations; remove common factors for a saturated foliation.
The input is its homogeneous coefficient triple A satisfying Euler's relation.
Regular points are the nonzero z where A(z) does not vanish.

Use the usual homogeneous-coordinate formula for unparametrized
Fubini–Study geodesics: for a horizontal velocity v at z the great-circle
projection near [z] is [z + t v] with t real (the tangent of the angle,
up to constant scale). The leaf is totally geodesic precisely when each
such initially tangent geodesic stays tangent locally. This is tested on
all regular points, including those at infinity.

The criterion is one polynomial identity in nine indeterminates, i.e.
vanishing of finitely many explicit coefficients. It uses no classification
of totally geodesic submanifolds. It concerns the fixed Fubini–Study metric.
-/

namespace OMA.S_mo_291910
open MvPolynomial Matrix Filter Topology

abbrev N := Fin 3
abbrev V := N → ℂ
abbrev Form := N → MvPolynomial N ℂ
abbrev Var := N ⊕ N ⊕ N
abbrev R := MvPolynomial Var ℂ

noncomputable def coeffs (A : Form) (z : V) : V := fun i => eval z (A i)

def FS (A : Form) : Prop :=
  ∀ z v : V, z ≠ 0 → coeffs A z ≠ 0 → star z ⬝ᵥ v = 0 → coeffs A z ⬝ᵥ v = 0 →
    ∀ᶠ t : ℝ in 𝓝 0, coeffs A (z + (t : ℂ) • v) ⬝ᵥ v = 0

noncomputable def Z : N → R := fun i => X (.inl i) + C Complex.I * X (.inr (.inl i))
noncomputable def B : N → R := fun i => X (.inl i) - C Complex.I * X (.inr (.inl i))
noncomputable def U : N → R := fun i => X (.inr (.inr i))

noncomputable def substitute (A : Form) (p : N → R) : N → R :=
  fun i => bind₁ p (A i)

noncomputable def horizontal {K : Type} [CommRing K] (z b w : N → K) : N → K :=
  (b ⬝ᵥ z) • w - (b ⬝ᵥ w) • z

noncomputable def test (A : Form) : R :=
  let h := horizontal Z B (substitute A Z ⨯₃ U)
  substitute A (Z + h) ⬝ᵥ h

theorem main :
    ∀ (A : Form) (d : ℕ),
      (∀ (c : ℂ) (z : V), coeffs A (c • z) = (c ^ d) • coeffs A z) →
      (∀ z : V, coeffs A z ⬝ᵥ z = 0) →
      (FS A ↔ test A = 0) := by
  sorry

end OMA.S_mo_291910
