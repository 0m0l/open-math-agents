import Mathlib

/-!
# Are the free-energy minimisers of Onsager's rod fluid always uniaxial?

Source: Ball (2020)
Problem page: https://lefttosolve.com/chemistry/p/onsager-rod-fluid-minimisers-are-uniaxial
Credit: @nlhoahiep

Let `S²` be the unit sphere of `ℝ³` with its area measure `dp`. For `τ > 0` and measurable `ρ ≥ 0` on `S²` with
`∫ ρ dp = 1` let `I_τ(ρ) = τ ∫ ρ log ρ dp + (1/2) ∫∫ √(1 - (p·q)²) ρ(p) ρ(q) dp dq`, with `0 log 0 = 0` and value
`+∞` if `ρ log ρ` is not integrable. `ρ` is axisymmetric if `ρ(p) = f(p·e)` for almost every `p`, for some `e ∈ S²` and
some function `f`. Question: for every `τ > 0`, is every global minimiser of `I_τ` axisymmetric?

Formalisation: the area measure is `volume.toSphere` (total mass `4π`). `I_τ` takes values in `EReal`; `Real.log 0 = 0`
gives `0 log 0 = 0`. The interaction term is finite for every density, its kernel being bounded.
-/

namespace OMA.S_onsager_rod_fluid_minimisers_are_uniaxial

open MeasureTheory

/-- `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `S²`. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- The area measure on `S²`. -/
noncomputable def area : Measure S2 := (volume : Measure E3).toSphere

/-- An orientation distribution: measurable, nonnegative, of total mass 1. -/
def IsDensity (ρ : S2 → ℝ) : Prop :=
  Measurable ρ ∧ (∀ p, 0 ≤ ρ p) ∧ Integrable ρ area ∧ ∫ p, ρ p ∂area = 1

open scoped Classical in
/-- Onsager's free energy `I_τ(ρ)`. -/
noncomputable def freeEnergy (τ : ℝ) (ρ : S2 → ℝ) : EReal :=
  if Integrable (fun p => ρ p * Real.log (ρ p)) area then
    ((τ * (∫ p, ρ p * Real.log (ρ p) ∂area) +
      (1 / 2) * (∫ p, (∫ q, Real.sqrt (1 - inner ℝ (p : E3) (q : E3) ^ 2) * ρ p * ρ q ∂area) ∂area) : ℝ) : EReal)
  else ⊤

/-- `ρ` is axisymmetric. -/
def IsAxisymmetric (ρ : S2 → ℝ) : Prop :=
  ∃ (e : S2) (f : ℝ → ℝ), ∀ᵐ p ∂area, ρ p = f (inner ℝ (p : E3) (e : E3))

/-- Every global minimiser of Onsager's free energy is axisymmetric. -/
theorem main : ∀ τ : ℝ, 0 < τ → ∀ ρ : S2 → ℝ, IsDensity ρ →
    (∀ σ : S2 → ℝ, IsDensity σ → freeEnergy τ ρ ≤ freeEnergy τ σ) → IsAxisymmetric ρ := by
  sorry

end OMA.S_onsager_rod_fluid_minimisers_are_uniaxial
