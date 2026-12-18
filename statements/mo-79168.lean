import Mathlib

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.S_mo_79168

noncomputable section

/-- The squared Sobolev norm on the dense core of compactly supported continuously
differentiable functions. The bounded coefficient operators extend to the completion. -/
def energy (u : ℝ → ℝ) : ℝ := ∫ x, ((deriv u x) ^ 2 + (u x) ^ 2)

def residual (g u : ℝ → ℝ) : ℝ := ∫ x, (deriv u x + g x * u x) ^ 2

def ratios (g : ℝ → ℝ) : Set ℝ :=
  {r | ∃ u : ℝ → ℝ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ 0 < energy u ∧
    r = residual g u / energy u}

def coercivitySq (g : ℝ → ℝ) : ℝ := sInf (ratios g)

def inverseNorm (g : ℝ → ℝ) : ℝ := (Real.sqrt (coercivitySq g))⁻¹

def step (cMinus cPlus : ℝ) (x : ℝ) : ℝ := if x ≤ 0 then cMinus else cPlus

/-- The limit as the scaling parameter tends to infinity in MO 79168.
The quotient over compactly supported `C¹` functions gives the optimal Sobolev
estimate by density in `H¹(ℝ)` and boundedness of the multiplier. For an injective
operator this optimal constant is also the norm of the inverse on its range. -/
theorem main :
    ∀ (f : ℝ → ℝ) (T cMinus cPlus : ℝ),
    0 < T → 0 < cMinus → cPlus < 0 → Continuous f →
    (∀ x < -T, f x = cMinus) → (∀ x > T, f x = cPlus) →
    Tendsto (fun scale => inverseNorm (fun x => f (scale * x))) atTop
      (𝓝 ((Real.sqrt (min 1 (min (cMinus ^ 2) (cPlus ^ 2))))⁻¹)) := by
  sorry

end

end OMA.S_mo_79168
