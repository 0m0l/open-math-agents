import Mathlib

/-!
LeftToSolve finance-rough-cev-critical-uniqueness
Source: https://arxiv.org/abs/2612.11270
Credit: @asieke
-/

namespace OMA.S_finance_rough_cev_critical_uniqueness

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- `B` is a Brownian motion relative to the filtration `𝓕`, which satisfies the usual
conditions (right-continuous, and every `P`-null set belongs to `𝓕 0`). -/
structure IsBrownianSetup {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 m) (B : ℝ≥0 → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  complete : ∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s
  rightCont : 𝓕.IsRightContinuous
  brownian : IsBrownianReal B P
  adapted : ∀ t, Measurable[𝓕 t] (B t)
  indep : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P

/-- Elementary predictable integrands `∑ i, coef i * 1_(l i, r i]`, where `coef i` is
`𝓕 (l i)`-measurable. -/
structure SimpleProcess {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) where
  n : ℕ
  l : Fin n → ℝ≥0
  r : Fin n → ℝ≥0
  le : ∀ i, l i ≤ r i
  coef : Fin n → Ω → ℝ
  meas : ∀ i, Measurable[𝓕 (l i)] (coef i)

/-- The value at time `s` of an elementary integrand. -/
noncomputable def SimpleProcess.val {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} (V : SimpleProcess 𝓕) (s : ℝ) (ω : Ω) : ℝ :=
  ∑ i, (Set.Ioc (V.l i : ℝ) (V.r i)).indicator (fun _ => V.coef i ω) s

/-- The elementary stochastic integral `∑ i, coef i * (B (r i) - B (l i))`. -/
noncomputable def SimpleProcess.integ {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} (V : SimpleProcess 𝓕) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, V.coef i ω * (B (V.r i) ω - B (V.l i) ω)

/-- `I` is (a version of) the Itô integral `∫_0^∞ G_s dB_s`: there are elementary integrands
`V` with `∫_0^∞ (V - G)^2 ds` and `V • B - I` both arbitrarily small in probability. -/
def IsItoIntegral {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 m) (B : ℝ≥0 → Ω → ℝ) (G : ℝ → Ω → ℝ) (I : Ω → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ V : SimpleProcess 𝓕,
    P {ω | ε ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((V.val s ω - G s ω) ^ 2)} ≤ ε ∧
    P {ω | ε ≤ ENNReal.ofReal |V.integ B ω - I ω|} ≤ ε

/-- Nonnegative, continuous, adapted solutions of
`X_t = b ∫_0^t (t-s)^(-α) ds + ν ∫_0^t (t-s)^(-α) X_s^(1/(2(1-α))) dB_s`, almost surely for
all `t ≥ 0`. The process `J` is the stochastic convolution; its value at `t` is the Itô integral
of the integrand `(t-s)^(-α) X_s^ξ` on `(0,t)`, and the equation selects its continuous version. -/
structure IsSolution {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 m) (B : ℝ≥0 → Ω → ℝ) (α b ν : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop where
  nonneg : ∀ t ω, 0 ≤ X t ω
  cont : ∀ ω, Continuous fun t => X t ω
  adapted : ∀ t, Measurable[𝓕 t] (X t)
  eq : ∃ J : ℝ≥0 → Ω → ℝ,
    (∀ t : ℝ≥0, IsItoIntegral P 𝓕 B
      (fun s ω => (Set.Ioo (0 : ℝ) t).indicator
        (fun s => ((t : ℝ) - s) ^ (-α) * X s.toNNReal ω ^ (1 / (2 * (1 - α)))) s) (J t)) ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = b * (∫ s in (0 : ℝ)..t, ((t : ℝ) - s) ^ (-α)) + ν * J t ω

theorem main : ∀ (α b ν : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hb : 0 < b) (hν : 0 < ν)
    {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianSetup P 𝓕 B) (X Y : ℝ≥0 → Ω → ℝ)
    (hX : IsSolution P 𝓕 B α b ν X) (hY : IsSolution P 𝓕 B α b ν Y),
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  sorry

end OMA.S_finance_rough_cev_critical_uniqueness
