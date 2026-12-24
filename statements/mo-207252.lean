import Mathlib

namespace OMA.S_mo_207252

def cubic (a₀ a₁ a₂ a₃ : ℂ) (t : ℝ) : ℂ :=
  a₀ + a₁ * t + a₂ * (t : ℂ) ^ 2 + a₃ * (t : ℂ) ^ 3

def cubicDeriv (a₁ a₂ a₃ : ℂ) (t : ℝ) : ℂ :=
  a₁ + 2 * a₂ * t + 3 * a₃ * (t : ℂ) ^ 2

noncomputable def outwardNormal (a₁ a₂ a₃ : ℂ) (t : ℝ) : ℂ :=
  -Complex.I * (cubicDeriv a₁ a₂ a₃ t / ‖cubicDeriv a₁ a₂ a₃ t‖)

def isOutward (a₀ a₁ a₂ a₃ : ℂ) (z : ℂ) : Prop :=
  ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ, 0 < s ∧
    z = cubic a₀ a₁ a₂ a₃ t + s * outwardNormal a₁ a₂ a₃ t

theorem main :
    ∀ (a₀ a₁ a₂ a₃ : ℂ),
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, cubicDeriv a₁ a₂ a₃ t ≠ 0) →
    ∀ z : ℂ,
    isOutward a₀ a₁ a₂ a₃ z ↔
      ∃ t ∈ Set.Ioo (0 : ℝ) 1,
        ((z - cubic a₀ a₁ a₂ a₃ t) * starRingEnd ℂ (cubicDeriv a₁ a₂ a₃ t)).re = 0 ∧
        ((z - cubic a₀ a₁ a₂ a₃ t) * starRingEnd ℂ (cubicDeriv a₁ a₂ a₃ t)).im < 0 := by
  sorry

end OMA.S_mo_207252
