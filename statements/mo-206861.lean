import Mathlib

/-!
# Independent symmetric 3-valued random variables in L_p with prescribed L_p and L_2 norms
Source: https://mathoverflow.net/questions/206861
Question 1 of the asker: for `1 < p < 2`, `0 < w ≤ 1` and `n`, do there exist independent,
symmetric, 3-valued random variables `f_1, ..., f_n` with `‖f_j‖_{L_p} = 1` and
`‖f_j‖_{L_2} = 1/w`?  The claim below says yes, with the values `-a, 0, a` where
`a = w^(-2/(2-p))`, all on one probability space.  When `w < 1` each of the three values is taken
with positive probability, so the variables are genuinely 3-valued.
-/

namespace OMA.S_mo_206861

open MeasureTheory ProbabilityTheory

theorem main : ∀ (p w : ℝ), 1 < p → p < 2 → 0 < w → w ≤ 1 → ∀ n : ℕ,
    ∀ a : ℝ, a = w ^ (-2 / (2 - p)) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (f : Fin n → Ω → ℝ),
      iIndepFun f μ ∧ (∀ j, Measurable (f j)) ∧
      (∀ j ω, f j ω ∈ ({-a, 0, a} : Set ℝ)) ∧
      (∀ j, μ.map (f j) = μ.map (fun ω => - f j ω)) ∧
      (∀ j, eLpNorm (f j) (ENNReal.ofReal p) μ = 1) ∧
      (∀ j, eLpNorm (f j) 2 μ = ENNReal.ofReal (1 / w)) ∧
      (w < 1 → ∀ j, ∀ v ∈ ({-a, 0, a} : Set ℝ), 0 < μ (f j ⁻¹' {v})) := by
  sorry

end OMA.S_mo_206861
