import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Existence and uniqueness of the square-zero extension multiplication law

Source: https://mathoverflow.net/questions/291716 (comment on the question:
"O_{C_red} ⊕ Lε with the unique O_{C_red}-bilinear multiplication law such
that ε² is zero").

For any commutative ring `R` and `R`-module `M`, we prove:
1. The trivial square-zero extension `TrivSqZeroExt R M` is a commutative
   `R`-algebra with `(TrivSqZeroExt.inr m₁) * (TrivSqZeroExt.inr m₂) = 0` and
   `(x * y).fst = x.fst * y.fst`, `(x * y).snd = x.fst • y.snd + y.fst • x.snd`;
2. Any `R`-bilinear multiplication `μ : (R × M) →ₗ[R] (R × M) →ₗ[R] (R × M)`
   with two-sided unit `(1, 0)` satisfying `∀ m₁ m₂ : M, μ (0, m₁) (0, m₂) = 0`
   is uniquely determined by
   `μ (r₁, m₁) (r₂, m₂) = (r₁ * r₂, r₁ • m₂ + r₂ • m₁)`.

Credit: @yhay81

Not stated: non-reduced curves of arithmetic genus `0`, invertible sheaves of
degree `2g - 1`, or semistable reduction of curves.
-/

namespace OMA.S_mo_291716

/-- Existence of the commutative `R`-algebra structure on `TrivSqZeroExt R M`
and uniqueness of the unital `R`-bilinear square-zero multiplication on `R × M`. -/
theorem main :
    ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
      [Module Rᵐᵒᵖ M] [IsCentralScalar R M],
      (∀ m₁ m₂ : M, (TrivSqZeroExt.inr m₁ : TrivSqZeroExt R M) * TrivSqZeroExt.inr m₂ = 0) ∧
      (∀ x y : TrivSqZeroExt R M,
        (x * y).fst = x.fst * y.fst ∧ (x * y).snd = x.fst • y.snd + y.fst • x.snd) ∧
      (∀ μ : (R × M) →ₗ[R] (R × M) →ₗ[R] (R × M),
        (∀ x : R × M, μ (1, 0) x = x) →
        (∀ x : R × M, μ x (1, 0) = x) →
        (∀ m₁ m₂ : M, μ (0, m₁) (0, m₂) = 0) →
        ∀ (r₁ r₂ : R) (m₁ m₂ : M),
          μ (r₁, m₁) (r₂, m₂) = (r₁ * r₂, r₁ • m₂ + r₂ • m₁)) := by
  sorry

end OMA.S_mo_291716
