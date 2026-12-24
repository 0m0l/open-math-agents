import Mathlib

/-!
LeftToSolve finance-sabr-right-wing-correction
Source: https://arxiv.org/abs/2610.04209
Credit: @asieke
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal ENNReal

namespace OMA.S_finance_sabr_right_wing_correction

/-- `B` is a Brownian motion relative to the filtration `𝓕`: it is a (standard, continuous)
Brownian motion, it is adapted, and its increments after time `s` are independent of `𝓕 s`. -/
structure IsFBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) : Prop where
  brownian : IsBrownianReal B P
  adapted : ∀ t, StronglyMeasurable[𝓕 t] (B t)
  indep : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P

/-- The left-endpoint Riemann sum, at time `t ≤ T`, of `∫ H dB` along the uniform partition
of `[0, T]` into `n` intervals. -/
noncomputable def riemannSum {Ω : Type*} (H B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, H (i * T / n) ω *
    (B (min ((i + 1) * T / n) t) ω - B (min (i * T / n) t) ω)

/-- `I t = ∫₀ᵗ H dB` (Itô integral of a continuous adapted integrand): the left-endpoint Riemann
sums converge to `I`, uniformly on compact time intervals, in probability. -/
def IsItoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (H B I : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => P {ω | ∃ t ≤ T, ε ≤ |riemannSum H B T n t ω - I t ω|}) atTop (𝓝 0)

/-- `(F, a)` is a solution, driven by `(W, Z)`, of the SABR system
`dF = a F^β dW`, `da = ν a dZ`, `d⟨W, Z⟩ = ρ dt`, `F₀ = f₀`, `a₀` given,
with `F` absorbed at `0`. -/
structure IsAbsorbedSABR {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 mΩ) (β ρ ν f₀ a₀ : ℝ) (W Z F a : ℝ≥0 → Ω → ℝ) : Prop where
  brownian_W : IsFBrownian P 𝓕 W
  brownian_Z : IsFBrownian P 𝓕 Z
  /-- `⟨W, Z⟩ₜ = ρ t`, i.e. `W Z - ρ t` is a martingale. -/
  covariation : Martingale (fun (t : ℝ≥0) ω => W t ω * Z t ω - ρ * t) 𝓕 P
  adapted_F : ∀ t, StronglyMeasurable[𝓕 t] (F t)
  adapted_a : ∀ t, StronglyMeasurable[𝓕 t] (a t)
  continuous_F : ∀ᵐ ω ∂P, Continuous fun t => F t ω
  continuous_a : ∀ᵐ ω ∂P, Continuous fun t => a t ω
  init_F : ∀ᵐ ω ∂P, F 0 ω = f₀
  init_a : ∀ᵐ ω ∂P, a 0 ω = a₀
  nonneg_F : ∀ᵐ ω ∂P, ∀ t, 0 ≤ F t ω
  pos_a : ∀ᵐ ω ∂P, ∀ t, 0 < a t ω
  /-- once `F` has reached `0` it stays there -/
  absorbed : ∀ᵐ ω ∂P, ∀ s t, s ≤ t → F s ω = 0 → F t ω = 0
  /-- `Fₜ = f₀ + ∫₀ᵗ aₛ Fₛ^β dWₛ` -/
  sde_F : IsItoIntegral P (fun t ω => a t ω * F t ω ^ β) W (fun t ω => F t ω - f₀)
  /-- `aₜ = a₀ + ∫₀ᵗ ν aₛ dZₛ` -/
  sde_a : IsItoIntegral P (fun t ω => ν * a t ω) Z (fun t ω => a t ω - a₀)

theorem main : ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) (W Z F a : ℝ≥0 → Ω → ℝ)
    (β ρ ν f₀ a₀ : ℝ) (T : ℝ≥0)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 0)
    (hν : 0 < ν) (hT : 0 < T) (hf₀ : 0 < f₀) (ha₀ : 0 < a₀)
    (hsol : IsAbsorbedSABR P 𝓕 β ρ ν f₀ a₀ W Z F a),
    (fun k : ℝ =>
        -Real.log (P.real {ω | f₀ * Real.exp k ≤ F T ω}) -
          ((1 - β) ^ 2 / (2 * ν ^ 2 * T * (1 - ρ ^ 2)) * k ^ 2 +
            √(2 * β) * (1 - β) * |ρ| / (ν * (1 - ρ ^ 2) * √(T : ℝ)) * k ^ (3 / 2 : ℝ)))
      =o[atTop] fun k : ℝ => k ^ (3 / 2 : ℝ) := by
  sorry

end OMA.S_finance_sabr_right_wing_correction
