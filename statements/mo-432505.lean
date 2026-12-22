import Mathlib

/-!
Source: https://mathoverflow.net/questions/432505

The author's follow-up asks whether the abstract hyperelliptic curve determines the root
coordinates. The reply claims that using `y² = x(x-1)f(x)` rigidifies the curve enough
to determine the roots of `f`. We formalize this claim for the stated degree range
(at least five) and simple roots. The roots of the auxiliary polynomial must also be
simple, so the roots of `f` are distinct from zero and one.

Over ℂ, the function field determines the smooth projective model, or equivalently the
compact Riemann surface, up to isomorphism (https://stacks.math.columbia.edu/tag/09IB).
The isomorphism in the claim is over ℂ, since the question asks about the abstract
surface. It need not preserve the function `x` or any labeling of the branch points.
The conclusion is equality of the actual root sets in ℂ. Recovery up to a change of
coordinates and recovery from additional marking data are distinct questions.
-/

namespace OMA.S_mo_432505

open Polynomial

/-- The auxiliary polynomial for a monic polynomial specified by its complex roots. -/
noncomputable def branchPolynomial {n : ℕ} (r : Fin n → ℂ) : ℂ[X] :=
  X * (X - 1) * ∏ i, (X - C (r i))

/-- The affine coordinate algebra of `y² = x(x-1)f(x)`. -/
abbrev CurveRing {n : ℕ} (r : Fin n → ℂ) :=
  QuadraticAlgebra ℂ[X] (branchPolynomial r) 0

/-- The function field of the smooth projective model for distinct branch roots. -/
abbrev CurveField {n : ℕ} (r : Fin n → ℂ) := FractionRing (CurveRing r)

noncomputable instance curveFieldAlgebra {n : ℕ} (r : Fin n → ℂ) : Algebra ℂ (CurveField r) :=
  ((algebraMap (CurveRing r) (CurveField r)).comp (algebraMap ℂ (CurveRing r))).toAlgebra

theorem main :
    ∀ {n m : ℕ}, 5 ≤ n → 5 ≤ m → ∀ (r : Fin n → ℂ) (s : Fin m → ℂ),
      Function.Injective r → Function.Injective s →
      (∀ i, r i ≠ 0) → (∀ i, r i ≠ 1) → (∀ i, s i ≠ 0) → (∀ i, s i ≠ 1) →
      Nonempty (CurveField r ≃ₐ[ℂ] CurveField s) → Set.range r = Set.range s := by sorry

end OMA.S_mo_432505
