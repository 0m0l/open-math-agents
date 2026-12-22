import Mathlib

/-!
# Left and right random products on the Poincaré disk

Source: https://mathoverflow.net/questions/387430
Credit: @romechenko

Two explicit disk isometries preserve the first quadrant and drive
its points radially to the boundary. Independent fair choices give
almost-sure failure of boundary convergence for the left product
in the question. With the same choices, the right product converges.
-/

open Filter MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace OMA.S_mo_387430

noncomputable def translation (z : ℂ) : ℂ :=
  (z + 1 / 2) / (1 + z / 2)

noncomputable def step (b : Bool) (z : ℂ) : ℂ :=
  if b then Complex.I * translation (-Complex.I * z) else translation z

noncomputable def distance (z w : ℂ) : ℝ :=
  let ρ := ‖(z - w) / (1 - (conj w) * z)‖
  Real.log ((1 + ρ) / (1 - ρ))

noncomputable def leftWalk (w : ℕ → Bool) : ℕ → ℂ
  | 0 => 0
  | n + 1 => step (w n) (leftWalk w n)

noncomputable def rightWalk (w : ℕ → Bool) : ℕ → ℂ → ℂ
  | 0, z => z
  | n + 1, z => rightWalk w n (step (w n) z)

def Fair (μ : Measure (ℕ → Bool)) : Prop :=
  ∀ (n : ℕ) (b : Fin n → Bool),
    μ {w | ∀ i : Fin n, w i.val = b i} = ((2 : ℝ≥0∞) ^ n)⁻¹

theorem main :
    (∀ (b : Bool) (z w : ℂ), ‖z‖ < 1 → ‖w‖ < 1 →
      ‖step b z‖ < 1 ∧ ‖step b w‖ < 1 ∧ distance (step b z) (step b w) = distance z w) ∧
    (∀ (w : ℕ → Bool) (n : ℕ),
      1 - ‖leftWalk w n‖ ^ 2 ≤ (3 / 4 : ℝ) ^ n) ∧
    (∀ w : ℕ → Bool, Tendsto (fun n => distance 0 (leftWalk w n)) atTop atTop) ∧
    (∀ (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ], Fair μ →
      ∀ᵐ w ∂μ, ¬ ∃ a : ℂ, Tendsto (leftWalk w) atTop (𝓝 a)) ∧
    (∀ w : ℕ → Bool, ∃ a : ℂ, ‖a‖ = 1 ∧
      Tendsto (fun n => rightWalk w n 0) atTop (𝓝 a)) := by
  sorry

end OMA.S_mo_387430
