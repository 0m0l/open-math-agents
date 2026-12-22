import Mathlib

/-!
# Siegel's lemma over a rational function field

Source: https://mathoverflow.net/questions/492567

The rational function variable is `t = T⁻¹`. A coefficient family
`c (j, k)` represents the polynomial `∑ k, c (j, k) * T^(X-k)`.
Multiplying the finite sum in `combination` by `T^X` evaluates these
polynomials against the original coefficient matrix.

The theorem uses an arbitrary nonnegative common bound `M` on the
conjugates, so it applies with the maximum from the question. It allows
any valued target field containing the rational function field, including
the completion in the question. The range `0 < l ∨ 0 < X` excludes only
the simultaneous zero cutoffs, where the displayed estimate can fail.
-/

namespace OMA.S_mo_492567

open scoped BigOperators Polynomial

/-- The map from polynomials in the inverse coordinate to an extension of the base field. -/
noncomputable def polynomialScalar (F E : Type) [Field F] [Field E]
    [Algebra (RatFunc F) E] : F[X] →+* E :=
  (algebraMap (RatFunc F) E).comp (algebraMap F[X] (RatFunc F))

/-- The polynomial linear combination after multiplication by `T^(-X)`. -/
noncomputable def combination {F K : Type} [Field F] [Field K]
    [Algebra (RatFunc F) K] {m n X : ℕ}
    (a : Fin m → Fin n → K) (c : Fin n × Fin (X + 1) → F) (i : Fin m) : K :=
  ∑ j : Fin n × Fin (X + 1),
    polynomialScalar F K (Polynomial.C (c j) * Polynomial.X ^ j.2.val) * a i j.1

/-- A single nonzero family of bounded-degree polynomials works for every embedding and row. -/
def Approximation : Prop :=
    ∀ (F K Ω : Type) [Field F] [Fintype F] [Field K] [Field Ω]
      [Algebra (RatFunc F) K] [Algebra (RatFunc F) Ω] [FiniteDimensional (RatFunc F) K]
      (v : AbsoluteValue Ω ℝ)
      (_ : ∀ x y, v (x + y) ≤ max (v x) (v y))
      (_ : ∀ c : F, v (polynomialScalar F Ω (Polynomial.C c)) ≤ 1)
      (_ : v (polynomialScalar F Ω Polynomial.X) = (Fintype.card F : ℝ)⁻¹)
      (m n X l : ℕ) (a : Fin m → Fin n → K) (M : ℝ),
      0 ≤ M →
      (∀ (τ : K →ₐ[RatFunc F] Ω) i j, v (τ (a i j)) ≤ M) →
      (0 < l ∨ 0 < X) →
      Fintype.card F ^ (l * Module.finrank (RatFunc F) K * m) < n * (X + 1) →
      ∃ c : Fin n × Fin (X + 1) → F, c ≠ 0 ∧
        ∀ (τ : K →ₐ[RatFunc F] Ω) i,
          v (τ ((polynomialScalar F K Polynomial.X)⁻¹ ^ X * combination a c i)) ≤
            (Fintype.card F : ℝ) ^ X * (Fintype.card F : ℝ)⁻¹ ^ (l + 1) * M

/-- With both cutoffs zero, the counting threshold allows a two-by-two matrix
for which the estimate is impossible. Here the extension degree is one,
and the counting inequality is `1 < 2`. -/
def BoundaryFailure : Prop :=
  ∀ (F Ω : Type) [Field F] [Fintype F] [Field Ω] [Algebra (RatFunc F) Ω]
    (v : AbsoluteValue Ω ℝ),
    (∀ c : F, v (polynomialScalar F Ω (Polynomial.C c)) ≤ 1) →
    ∃ a : Fin 2 → Fin 2 → RatFunc F,
      (∀ (τ : RatFunc F →ₐ[RatFunc F] Ω) i j, v (τ (a i j)) ≤ 1) ∧
      ¬ ∃ c : Fin 2 × Fin (0 + 1) → F, c ≠ 0 ∧
        ∀ (τ : RatFunc F →ₐ[RatFunc F] Ω) i,
          v (τ (combination (X := 0) a c i)) ≤ (Fintype.card F : ℝ)⁻¹

/-- The uniform estimate on the effective range and the behavior at the simultaneous zero cutoffs. -/
theorem main : Approximation ∧ BoundaryFailure := by
  sorry

end OMA.S_mo_492567
