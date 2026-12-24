import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Trace.Basic

/-!
# Intersection Form on a Jacobian (MO 382757)

On a `g`-dimensional principally polarized complex abelian variety / Jacobian
`J = ℂ^g / Λ` with positive definite Hermitian polarization matrix `P`, the
Rosati involution `A† = P⁻¹ A* P` identifies Rosati-symmetric endomorphisms
with Hermitian Néron–Severi forms `H_A(u, v) = H_P(A u, v)`.

By Riemann–Roch and Poincaré's formula `[C] = [Θ]^(g-1) / (g-1)!`, the
intersection polynomial `(t Θ + D_A)^g / g! = det(t I_g + A)` has `t^(g-1)`
coefficient `q(A) = D_A · C`. We prove:
1. The Rosati involution is an anti-involution, the `H_P`-adjoint, and
   `A ↦ P * A` gives a bijection between Rosati-symmetric matrices and
   Hermitian forms.
2. `q(A) = Tr_ℂ(A)` (the analytic trace), and for scalar multiplication by
   `m : ℤ`, `q(m) = m * g` (in particular `Θ · C = g`).
3. For any rational representation `M ∈ M_{2g}(ℤ)` of `A` on an `ℝ`-basis of
   `ℂ^g`, `Tr_ℤ(M) = 2 Re Tr_ℂ(A)`; for Rosati-symmetric `A`, `q(A)` is real
   and `2 * q(A) = Tr_ℤ(M)`.
4. Positivity of the Rosati trace form: for `A ≠ 0`, `A† A` is Rosati-symmetric
   with strictly positive real `q(A† A)`.
5. Real multiplication by a degree-`g` `ℚ`-algebra `K`: `q(ρ_a(α)) = Tr_{K/ℚ}(α)`.
-/

namespace OMA.S_mo_382757

/-- The sesquilinear form `H_P(u, v) = v* P u` associated to `P ∈ M_g(ℂ)`. -/
def hermitianForm {g : ℕ} (P : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℂ) : ℂ :=
  ∑ i, ∑ j, star (v i) * P i j * u j

/-- `P ∈ M_g(ℂ)` is a positive definite Hermitian matrix (a principal polarization
on `ℂ^g`). -/
def IsPosDefHermitian {g : ℕ} (P : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  P.conjTranspose = P ∧ ∀ v : Fin g → ℂ, v ≠ 0 → 0 < (hermitianForm P v v).re

/-- The Rosati involution `A† = P⁻¹ A* P` induced by a polarization `P` with
inverse `Pinv`. -/
def rosati {g : ℕ} (P Pinv A : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Pinv * A.conjTranspose * P

/-- An analytic endomorphism `A ∈ M_g(ℂ)` is Rosati-symmetric if `A† = A`. -/
def IsRosatiSymmetric {g : ℕ} (P Pinv A : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  rosati P Pinv A = A

/-- The Riemann–Roch intersection polynomial `p_A(t) = det(t I_g + A) ∈ ℂ[t]`
representing `(t Θ + D_A)^g / g!`. -/
noncomputable def intersectionPoly {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) : Polynomial ℂ :=
  Matrix.det ((Polynomial.X : Polynomial ℂ) • (1 : Matrix (Fin g) (Fin g) (Polynomial ℂ)) +
    A.map Polynomial.C)

/-- The intersection form `q(A) = D_A · C`, given by the `t^(g-1)` coefficient
of `det(t I_g + A)`. -/
noncomputable def intersectionForm {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  (intersectionPoly A).coeff (g - 1)

theorem main :
    ∀ (g : ℕ) (_ : 0 < g)
      (P Pinv : Matrix (Fin g) (Fin g) ℂ)
      (_ : IsPosDefHermitian P)
      (_ : Pinv * P = 1)
      (_ : P * Pinv = 1),
      (∀ A B : Matrix (Fin g) (Fin g) ℂ,
        rosati P Pinv (rosati P Pinv A) = A ∧
        rosati P Pinv (A * B) = rosati P Pinv B * rosati P Pinv A) ∧
      (∀ (A : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℂ),
        hermitianForm P (A.mulVec u) v = hermitianForm P u ((rosati P Pinv A).mulVec v)) ∧
      (∀ A : Matrix (Fin g) (Fin g) ℂ,
        IsRosatiSymmetric P Pinv A ↔ (P * A).conjTranspose = P * A) ∧
      (∀ H : Matrix (Fin g) (Fin g) ℂ,
        H.conjTranspose = H →
        IsRosatiSymmetric P Pinv (Pinv * H) ∧ P * (Pinv * H) = H) ∧
      (∀ A : Matrix (Fin g) (Fin g) ℂ,
        intersectionForm A = A.trace) ∧
      (∀ m : ℤ,
        intersectionForm ((m : ℂ) • (1 : Matrix (Fin g) (Fin g) ℂ)) = (m : ℂ) * (g : ℂ)) ∧
      (∀ (A : Matrix (Fin g) (Fin g) ℂ)
        (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ))
        (M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
        (∀ j, A.mulVec (b j) = ∑ i, (M i j : ℂ) • b i) →
        (M.trace : ℝ) = 2 * A.trace.re ∧
        (IsRosatiSymmetric P Pinv A →
          (intersectionForm A).im = 0 ∧ 2 * intersectionForm A = (M.trace : ℂ))) ∧
      (∀ A : Matrix (Fin g) (Fin g) ℂ,
        A ≠ 0 →
        IsRosatiSymmetric P Pinv (rosati P Pinv A * A) ∧
        (intersectionForm (rosati P Pinv A * A)).im = 0 ∧
        0 < (intersectionForm (rosati P Pinv A * A)).re) ∧
      (∀ (K : Type) [CommRing K] [Algebra ℚ K]
        (e : Module.Basis (Fin g) ℚ K)
        (α : K)
        (A S Sinv : Matrix (Fin g) (Fin g) ℂ),
        Sinv * S = 1 →
        A = S * (Algebra.leftMulMatrix e α).map (Rat.cast : ℚ → ℂ) * Sinv →
        intersectionForm A = ((Algebra.trace ℚ K α : ℚ) : ℂ)) := by
  sorry

end OMA.S_mo_382757
