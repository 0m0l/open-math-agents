import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# MathOverflow 332709: Weak amenability hereditary properties

Source: https://mathoverflow.net/questions/332709

Let `A` and `B` be complex Banach algebras (`NormedRing`, `CompleteSpace`, `NormedAlgebra ℂ`),
and let `θ : A →ₐ[ℂ] B` be a continuous algebra homomorphism with dense range.
When `A` is commutative and weakly amenable, `B` is automatically weakly amenable.
MathOverflow 332709 asks whether the same hereditary property holds for general (not necessarily
commutative) weakly amenable Banach algebras `A`.

A Banach algebra `A` is weakly amenable if every continuous derivation `D : A → A*` into the
dual Banach `A`-bimodule `A*` (with bimodule actions `(a · φ)(c) = φ(c * a)` and
`(φ · b)(c) = φ(b * c)`) is inner, i.e., of the form `D(a)(c) = φ(c * a - a * c)` for some
`φ ∈ A*`.

The answer is negative (`OMA.disproof`): weak amenability does not pass to dense-range
continuous homomorphic images (or even finite-dimensional quotients) of non-commutative
weakly amenable Banach algebras.
-/

namespace OMA.S_mo_332709

/-- A complex Banach algebra `A` is weakly amenable if every continuous `ℂ`-linear derivation
`D : A →L[ℂ] (A →L[ℂ] ℂ)` into the dual bimodule `A*` is inner. -/
def IsWeaklyAmenable (A : Type) [NormedRing A] [CompleteSpace A] [NormedAlgebra ℂ A] : Prop :=
  ∀ D : A →L[ℂ] (A →L[ℂ] ℂ),
    (∀ a b c : A, D (a * b) c = D b (c * a) + D a (b * c)) →
    ∃ φ : A →L[ℂ] ℂ, ∀ a c : A, D a c = φ (c * a - a * c)

theorem main :
    ∀ (A B : Type)
      [NormedRing A] [CompleteSpace A] [NormedAlgebra ℂ A]
      [NormedRing B] [CompleteSpace B] [NormedAlgebra ℂ B]
      (θ : A →ₐ[ℂ] B),
      Continuous θ →
      DenseRange θ →
      IsWeaklyAmenable A →
      IsWeaklyAmenable B := by
  sorry

end OMA.S_mo_332709
