import Mathlib

/-!
# Contraction of the collision gain operator in W₁
Source: https://mathoverflow.net/questions/486745

Use the one-dimensional CDF representation of W₁. Subtracting the CDF of
δ₀ gives affine L¹ coordinates on probabilities with finite first moment.
The classical evolution equation is written in these coordinates on t ≥ 0.
-/
namespace OMA.S_mo_486745
open MeasureTheory ProbabilityTheory

noncomputable def centeredCDF (μ : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  cdf (μ : Measure ℝ) x - cdf (Measure.dirac (0 : ℝ)) x

abbrev P₁ := {μ : ProbabilityMeasure ℝ // MemLp (centeredCDF μ) 1 volume}

noncomputable def F (μ : P₁) : Lp ℝ 1 (volume : Measure ℝ) := μ.property.toLp _

noncomputable def W₁ (μ ν : P₁) : ℝ := ‖F μ - F ν‖

theorem main :
    ∀ (Q : P₁ → P₁) (ρ : ℝ → P₁) (π : P₁) (γ : ℝ),
    0 < γ → γ < 1 →
    (∀ μ ν, W₁ (Q μ) (Q ν) ≤ γ * W₁ μ ν) →
    Q π = π →
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s => F (ρ s))
      (F (Q (ρ t)) - F (ρ t)) (Set.Ici 0) t) →
    ∀ t ≥ 0, W₁ (ρ t) π ≤ W₁ (ρ 0) π * Real.exp ((γ - 1) * t) := by
  sorry

end OMA.S_mo_486745
