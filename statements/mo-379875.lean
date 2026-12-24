import Mathlib

/-!
# Singular fibers of the hyperelliptic curve family `y^2 = x^n + t x + 1`

Source: https://mathoverflow.net/questions/379875 (question body and comment).
The question considers the family of hyperelliptic curves `y^2 = x^n + t x + 1` parametrized by
`t ∈ ℙ¹`, throws away the singular fibers to get an open subset `U ⊆ ℙ¹`, and asks about the
monodromy image inside the symplectic group (with comment noting Picard-Lefschetz transvections
preserving the cup-product form).

Here we formalize two exact foundational facts from the question setup and comment:
1. For every integer `n ≥ 2` and every `t : ℂ`, the defining polynomial `X^n + t X + 1 ∈ ℂ[X]`
   fails to be separable (i.e. has a repeated root in `ℂ`, making the affine curve `y^2 = f_t(x)`
   singular) if and only if `(n - 1 : ℂ) ^ (n - 1) * t ^ n = (-(n : ℂ)) ^ n`.
   Equivalently, the finite singular locus `S ⊂ ℂ` has exact cardinality `n`, so its complement
   `U = {t : ℂ | Separable (X^n + C t * X + 1)}` omits exactly `n` affine parameter values.
2. For any commutative ring `R`, module `M`, alternating bilinear form `ω`, and vector `v : M`,
   the Picard-Lefschetz transvection `T_v(x) = x + ω x v • v` preserves `ω` (i.e. `ω (T_v x) (T_v y) = ω x y`).

Not stated here: the fundamental group `π₁(U)`, the monodromy action on étale cohomology
`H¹(X_η, ℤ_ℓ)`, Picard-Lefschetz generation, or the Zariski/ℓ-adic closure of the monodromy image.

Credit: @yhay81
-/

namespace OMA.S_mo_379875

open Polynomial

theorem main :
    (∀ (n : ℕ), 2 ≤ n →
      (∀ t : ℂ,
        ¬ Separable (X ^ n + C t * X + 1 : ℂ[X]) ↔
          ((n - 1 : ℂ) ^ (n - 1) * t ^ n = (-(n : ℂ)) ^ n)) ∧
      (∃ S : Finset ℂ,
        S.card = n ∧
        ∀ t : ℂ, t ∈ S ↔ ¬ Separable (X ^ n + C t * X + 1 : ℂ[X]))) ∧
    (∀ (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
      (ω : M →ₗ[R] M →ₗ[R] R), (∀ x : M, ω x x = 0) →
      ∀ v x y : M,
        ω (x + ω x v • v) (y + ω y v • v) = ω x y) := by
  sorry

end OMA.S_mo_379875
