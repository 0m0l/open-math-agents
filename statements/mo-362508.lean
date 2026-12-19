import Mathlib

/-!
# MathOverflow 362508: If a stochastic flow is Fréchet differentiable in the spatial parameter, does the induced transition semigroup preserve differentiability?

Source: https://mathoverflow.net/questions/362508
Credit: @YevhenDiachenko0

Setting of the post: a probability space `(Ω, P)`, a state space `E`, a jointly measurable map
`X : Ω × [0,∞) × E → E`, and `(κ_t f)(x) = E[f(X(·, t, x))]` for measurable `f` with
`(κ_t |f|)(x) < ∞` for all `(t, x)`. Question (1), the precise yes/no question of the post:
if every `X(ω, t, ·)` is Fréchet differentiable, is `κ_t f` Fréchet differentiable for every
Fréchet differentiable `f : E → ℝ`?

Conventions. `E` is a real Banach space with its Borel sigma-algebra (needed to speak of
Fréchet derivatives), time is `ℝ≥0`, joint measurability is for the product sigma-algebra on
`Ω × ℝ≥0 × E`, the finiteness condition is integrability of `ω ↦ f (X ω t x)`, and
`κ_t f` is the Bochner integral `x ↦ ∫ f (X ω t x) dP(ω)`.
-/

namespace OMA.S_mo_362508

open MeasureTheory

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (X : Ω → NNReal → E → E),
    Measurable (fun p : Ω × NNReal × E => X p.1 p.2.1 p.2.2) →
    (∀ ω t, Differentiable ℝ (X ω t)) →
    ∀ f : E → ℝ, Differentiable ℝ f →
    (∀ t x, Integrable (fun ω => f (X ω t x)) P) →
    ∀ t, Differentiable ℝ (fun x => ∫ ω, f (X ω t x) ∂P) := by
  sorry

end OMA.S_mo_362508
