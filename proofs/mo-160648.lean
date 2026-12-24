import OMAStatements.S_mo_160648
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_160648.main := by
  intro Ω _ μ α p X W hX hΦ hW mX mW mY hmap hWmap
  have h1 : (∫ ω, (X ω - OMA.S_mo_160648.normalCDF (α * X ω) +
        if W ω then (1 : ℝ) else 0) ∂μ) = ∫ ω, X ω ∂μ := by
    have e1 := integral_map (μ := μ) mY.aemeasurable
      (f := fun x : ℝ => x) aestronglyMeasurable_id
    have e2 := integral_map (μ := μ) mX.aemeasurable
      (f := fun x : ℝ => x) aestronglyMeasurable_id
    rw [← e1, ← e2, hmap]
  have h2 : (∫ ω, (if W ω then (1 : ℝ) else 0) ∂μ) = (p : ℝ) := by
    have e := integral_map (μ := μ) mW.aemeasurable
      (f := fun b : Bool => if b then (1 : ℝ) else 0)
      (Measurable.aestronglyMeasurable (measurable_of_countable _))
    rw [← e, hWmap, integral_bernoulliMeasure]
    simp
  have h3 : (∫ ω, (X ω - OMA.S_mo_160648.normalCDF (α * X ω) +
        if W ω then (1 : ℝ) else 0) ∂μ) = (∫ ω, X ω ∂μ) -
        (∫ ω, OMA.S_mo_160648.normalCDF (α * X ω) ∂μ) +
        ∫ ω, (if W ω then (1 : ℝ) else 0) ∂μ := by
    rw [integral_add (f := fun ω => X ω - OMA.S_mo_160648.normalCDF (α * X ω)) (hX.sub hΦ) hW,
      integral_sub hX hΦ]
  linarith
