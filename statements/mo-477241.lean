import Mathlib

/-!
# MathOverflow 477241: Impulse signal detection

Source: https://mathoverflow.net/questions/477241
Credit: @YevhenDiachenko0

`X` is uniform on `[0,1]`, `0 < δ < 1`, `A, σ > 0`, `W` a standard Brownian motion independent of
`X` (Mathlib's `IsBrownianReal`, time index `ℝ≥0`, with measurable coordinates), and `Y` the
solution of `dY = A 1_{[0,δ]}({t - X}) dt + σ dW`, `Y_0 = 0`; since the drift does not involve `Y`,
`Y_t = A ∫₀ᵗ 1_{[0,δ]}({s - X}) ds + σ W_t` (`{·}` = `Int.fract`). `𝒴_t = σ(Y_s : s ≤ t)`.
The asker's claim: `E[X | 𝒴_t] → X` almost surely and in `L¹` as `t → ∞`. Since each `E[X | 𝒴_t]`
is only defined up to a null set, the almost sure convergence is stated along every nondecreasing
sequence of times tending to infinity; `L¹` convergence along all such sequences is equivalent to
`L¹` convergence as the real parameter `t → ∞`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace OMA.S_mo_477241

/-- The solution `Y_t = A ∫₀ᵗ 1_{[0,δ]}({s - X}) ds + σ W_t` of the SDE. -/
noncomputable def Ysol {Ω : Type} (X : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (A σ δ : ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  A * (∫ s in (0 : ℝ)..(t : ℝ), Set.indicator (Set.Icc 0 δ) (fun _ => (1 : ℝ)) (Int.fract (s - X ω)))
    + σ * W t ω

/-- The natural filtration `σ(Y_s : s ≤ t)` of a process `Y`. -/
def natFilt {Ω : Type} (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (Y s) (borel ℝ)

theorem main : ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (A σ δ : ℝ), 0 < δ → δ < 1 → 0 < A → 0 < σ →
    Measurable X → HasLaw X (volume.restrict (Set.Icc (0 : ℝ) 1)) P →
    (∀ t, Measurable (W t)) → IsBrownianReal W P → IndepFun X (fun ω t => W t ω) P →
    ∀ τ : ℕ → ℝ≥0, Monotone τ → Tendsto τ atTop atTop →
      (∀ᵐ ω ∂P, Tendsto (fun n => (P[X | natFilt (Ysol X W A σ δ) (τ n)]) ω) atTop (𝓝 (X ω))) ∧
      Tendsto (fun n => ∫ ω, |(P[X | natFilt (Ysol X W A σ δ) (τ n)]) ω - X ω| ∂P) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_477241
