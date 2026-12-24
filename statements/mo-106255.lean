import Mathlib

/-!
# Some constants in Martingale Stein inequality

Source: https://mathoverflow.net/questions/106255

For `1 < p < ∞`, the optimal constant `γ_p` in the martingale Stein inequality
is the infimum of all `γ ≥ 0` such that for every probability space `(Ω, μ)`,
every filtration `ℱ : Filtration ℕ m`, every `n : ℕ`, and every sequence
`f : Fin n → Ω → ℝ` in `L^p(Ω, μ)`,
`‖(∑ k, |E[f k | ℱ k]|^2)^(1/2)‖_p ≤ γ * ‖(∑ k, |f k|^2)^(1/2)‖_p`.
The question asks whether there exists `M > 0` such that `γ_p ≥ 1 + M (p - 2)`
when `0 < p - 2 ≪ 1`.
-/

namespace OMA.S_mo_106255

open MeasureTheory

/-- `γ` is an admissible constant in the martingale Stein inequality at exponent `p`. -/
def IsSteinConstant (p γ : ℝ) : Prop :=
  0 ≤ γ ∧
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m) (n : ℕ) (f : Fin n → Ω → ℝ),
    (∀ k : Fin n, MemLp (f k) (ENNReal.ofReal p) μ) →
    eLpNorm (fun ω => Real.sqrt (∑ k : Fin n, (condExp (ℱ k) μ (f k) ω) ^ 2))
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal γ *
        eLpNorm (fun ω => Real.sqrt (∑ k : Fin n, (f k ω) ^ 2))
          (ENNReal.ofReal p) μ

/-- The optimal constant `γ_p` in the martingale Stein inequality. -/
noncomputable def steinConstant (p : ℝ) : ℝ :=
  sInf {γ : ℝ | IsSteinConstant p γ}

/-- Does there exist `M > 0` such that `γ_p ≥ 1 + M (p - 2)` for `0 < p - 2 ≪ 1`? -/
theorem main :
    ∃ M : ℝ, 0 < M ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ p : ℝ, 2 < p → p < 2 + δ → 1 + M * (p - 2) ≤ steinConstant p := by
  sorry

end OMA.S_mo_106255
