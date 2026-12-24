import Mathlib

/-!
# No elliptic curve with j = 1728 has everywhere good reduction over Z[i]

Source: https://mathoverflow.net/questions/155698
Claim source: comments [0] on the question body (by Joe): the curve E : y^2 = x^3 + x has complex
multiplication by Z[i] (so K = Q(i) has Hilbert class field F = Q(i)), yet regardless of which
Q(i)-model or twist of y^2 = x^3 + x is chosen, it does not acquire everywhere good reduction over
Spec(Z[i]).

Conventions mapped to Mathlib:
- `GaussianInt` is the ring of Gaussian integers Z[i], and `K := FractionRing GaussianInt` is its
  fraction field Q(i).
- `E₀ : WeierstrassCurve GaussianInt := ⟨0, 0, 0, 1, 0⟩` represents y^2 = x^3 + x. We state that
  its base change to `K` is an elliptic curve with `j`-invariant `1728` and admits the order-4
  `GaussianInt`-automorphism `(x, y) ↦ (-x, i * y)` preserving the Weierstrass equation.
- Because `GaussianInt` is a PID, every elliptic curve over `K` with everywhere good reduction
  admits a global Weierstrass model `E : WeierstrassCurve GaussianInt` with `IsUnit E.Δ` (which is
  `E.IsElliptic` in Mathlib). We state that no `E : WeierstrassCurve GaussianInt` with
  `E.IsElliptic` has `(E.map (algebraMap GaussianInt K)).j = 1728`.

Credit: @yhay81

Note: The broader question in MO 155698 asking how to determine a field of everywhere good
reduction for general higher-dimensional CM abelian varieties is not formalized here; only the
explicit elliptic-curve counterexample remark over Z[i] is stated. The reduction from an elliptic
scheme / Neron model over Spec(Z[i]) to a global Weierstrass model with unit discriminant over the
PID Z[i] is not re-formalized (Mathlib does not yet define Neron models).
-/

open WeierstrassCurve

namespace OMA.S_mo_155698

theorem main :
    ∀ (K : Type 0) [Field K] [Algebra GaussianInt K] [IsFractionRing GaussianInt K],
      let E₀ : WeierstrassCurve GaussianInt := ⟨0, 0, 0, 1, 0⟩
      let E₀K : WeierstrassCurve K := E₀.map (algebraMap GaussianInt K)
      ∃ (hE₀ : E₀K.IsElliptic),
        (@WeierstrassCurve.j K _ E₀K hE₀ = 1728) ∧
        (∀ x y : GaussianInt,
          E₀.toAffine.Equation x y → E₀.toAffine.Equation (-x) (Zsqrtd.sqrtd * y)) ∧
        (∀ (E : WeierstrassCurve GaussianInt) (hE : E.IsElliptic),
          @WeierstrassCurve.j K _ (E.map (algebraMap GaussianInt K))
            (by
              rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
              exact hE.isUnit.map _) ≠ 1728) := by
  sorry

end OMA.S_mo_155698
