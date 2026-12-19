import Mathlib

/-!
# Injectivity of a neural integral operator on Wasserstein space

MathOverflow 371845 asks whether the integral operator with a ridge activation
is injective on probability measures of finite second moment. The inputs
consist of a threshold and a direction, and the output is taken in the
square-integrable space of the input probability measure.
https://mathoverflow.net/questions/371845
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace OMA.S_mo_371845

abbrev Weights (d : ℕ) := EuclideanSpace ℝ (Fin d)

def P2 (d : ℕ) :=
  {ρ : Measure (Weights d) // IsProbabilityMeasure ρ ∧ MemLp id 2 ρ}

noncomputable def sigmoid (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

noncomputable def response {d : ℕ} (ρ : P2 d) (x : ℝ × Weights d) : ℝ :=
  ∫ w, sigmoid (⟪w, x.2⟫ - x.1) ∂ρ.val

theorem main :
    ∀ (d : ℕ), 0 < d →
    ∀ (ν : Measure (ℝ × Weights d)), IsProbabilityMeasure ν →
    ∀ (h : ∀ ρ : P2 d, MemLp (response ρ) 2 ν),
      Function.Injective (fun ρ : P2 d => (h ρ).toLp (response ρ)) := by
  sorry

end OMA.S_mo_371845
