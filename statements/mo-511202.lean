import Mathlib

/-!
Source: https://mathoverflow.net/questions/511202
Credit: @kent234535
-/

namespace OMA.S_mo_511202

def HasAnalyticFirstIntegral (a01 a02 a10 : ℝ) : Prop :=
  ∃ (U : Set (ℝ × ℝ)) (H : ℝ × ℝ → ℝ),
    IsOpen U ∧
    IsPreconnected U ∧
    ((0 : ℝ), (0 : ℝ)) ∈ U ∧
    AnalyticOnNhd ℝ H U ∧
    (∃ p ∈ U, H p ≠ H (0, 0)) ∧
    ∀ p ∈ U,
      p.2 ^ 2 * fderiv ℝ H p (1, 0) +
        (a02 * p.2 ^ 2 + a01 * p.2 + a10 * p.1) * fderiv ℝ H p (0, 1) = 0

def statement : Prop :=
  ∀ a01 a02 a10 : ℝ, a10 ≠ 0 →
    (HasAnalyticFirstIntegral a01 a02 a10 ↔
      (a02 = 0 ∧ a01 = 0) ∨ (a01 ≠ 0 ∧ a02 = -(a10 / a01)))

theorem main : statement := by
  sorry

end OMA.S_mo_511202
