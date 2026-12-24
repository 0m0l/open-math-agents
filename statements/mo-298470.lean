import Mathlib

namespace OMA.S_mo_298470
open MeasureTheory FourierTransform

/-- The multiplier agrees with the Plancherel operator on the entire common domain. -/
def IsIndicatorMultiplier (M : Set ℝ) (p : ENNReal) [Fact (1 ≤ p)] : Prop :=
  ∃ T : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ),
    ∀ (f : Lp ℂ 2 (volume : Measure ℝ)) (g : Lp ℂ p (volume : Measure ℝ)),
      (⇑f =ᵐ[volume] ⇑g) →
      ∃ h : Lp ℂ 2 (volume : Measure ℝ),
        (⇑h =ᵐ[volume] M.indicator (⇑(𝓕 f : Lp ℂ 2 (volume : Measure ℝ)))) ∧
        (⇑(𝓕⁻ h : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] ⇑(T g))

theorem main :
    ∃ M : Set ℝ, NullMeasurableSet M volume ∧
      0 < volume M ∧ volume M < ⊤ ∧
      (∀ r : ℝ, 0 < r → 0 < volume (M \ Set.Icc (-r) r)) ∧
      (∃ (p : ENNReal) (hp : 1 ≤ p), p ≠ 2 ∧ @IsIndicatorMultiplier M p ⟨hp⟩) ∧
      (∀ q : ENNReal, 1 < q → q < ⊤ →
        MemLp (𝓕⁻ (M.indicator (fun _ : ℝ => (1 : ℂ)))) q volume) := by sorry

end OMA.S_mo_298470
