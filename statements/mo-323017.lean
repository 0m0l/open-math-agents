import Mathlib

open scoped Real Topology
open Filter MeasureTheory

namespace OMA.S_mo_323017

noncomputable section

abbrev Phase := AddCircle (2 * π)

instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def sign (n : ℕ) : ℝ :=
  if n = 0 then 1
  else if n % 2 = 0 then sign (n / 2) else -sign (n / 2)
termination_by n
decreasing_by all_goals omega

def amplitude (N : ℕ) (q : Phase) : ℂ :=
  ∑ j ∈ Finset.range N, (sign (j + 1) : ℂ) * fourier ((j : ℤ) + 1) q

def intensity (N : ℕ) (q : Phase) : ℝ :=
  Complex.normSq (amplitude N q) / N

theorem main :
    ∃ μ : ProbabilityMeasure Phase, ∀ f : C(Phase, ℂ),
      Tendsto (fun N : ℕ => ∫ q, (intensity N q : ℂ) * f q
          ∂AddCircle.haarAddCircle) atTop (𝓝 (∫ q, f q ∂(μ : Measure Phase))) := by
  sorry

end

end OMA.S_mo_323017
