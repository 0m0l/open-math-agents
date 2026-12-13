import Mathlib

/-!
# MathOverflow 255229: integrating with respect to parameters in beta function

Source: https://mathoverflow.net/questions/255229
Credit: @YevhenDiachenko0

For p ∈ (0,1) and φ > 0 the asker considers
  ∫_t^1 p^(sφ) (1-p)^(φ(1-s)) / B(1+sφ, 1+φ(1-s)) ds
and guesses that it equals the incomplete beta function B(p; tφ, 1+φ(1-t)),
asking whether this intuition is correct. We state the guess for all t ∈ (0,1).
The Beta function is B(a,b) = ∫_0^1 u^(a-1)(1-u)^(b-1) du and the (standard, non-regularized)
incomplete beta function is B(x;a,b) = ∫_0^x u^(a-1)(1-u)^(b-1) du (real rpow; the endpoint
u = 0 is a null set). To cover both common conventions, the statement is the disjunction of the
guess with B(p;·,·) and the guess with the regularized I_p = B(p;a,b)/B(a,b).
-/

namespace OMA.S_mo_255229

noncomputable def betaFn (a b : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, u ^ (a - 1) * (1 - u) ^ (b - 1)

noncomputable def incBeta (x a b : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..x, u ^ (a - 1) * (1 - u) ^ (b - 1)

noncomputable def lhs (t p φ : ℝ) : ℝ :=
  ∫ s in t..1, p ^ (s * φ) * (1 - p) ^ (φ * (1 - s)) / betaFn (1 + s * φ) (1 + φ * (1 - s))

theorem main :
    (∀ t p φ : ℝ, 0 < t → t < 1 → 0 < p → p < 1 → 0 < φ →
      lhs t p φ = incBeta p (t * φ) (1 + φ * (1 - t))) ∨
    (∀ t p φ : ℝ, 0 < t → t < 1 → 0 < p → p < 1 → 0 < φ →
      lhs t p φ = incBeta p (t * φ) (1 + φ * (1 - t)) / betaFn (t * φ) (1 + φ * (1 - t))) := by
  sorry

end OMA.S_mo_255229
