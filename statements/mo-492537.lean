import Mathlib
/-! # Series expansion on Wasserstein space
https://mathoverflow.net/questions/492537

Obstruction to (1) already for the second moment on the real line with origin law δ₀.
The lift of the second moment is the squared L² norm and its Lions gradient is 2x.
Testing a Lions derivative at δₐ on translation by the constant velocity 1 gives the
ordinary derivative along a ↦ δₐ. We only require the proposed family on these laws.
-/
namespace OMA.S_mo_492537
open MeasureTheory
noncomputable def moment (μ : Measure ℝ) : ℝ := ∫ x, x^2 ∂μ
noncomputable def firstTerm (π : Measure (ℝ × ℝ)) : ℝ := ∫ p, (2*p.1)*(p.2-p.1) ∂π
 theorem main : (∀ a : ℝ, HasDerivAt (fun s : ℝ => moment (Measure.dirac s)) (2*a) a) ∧
 (LipschitzWith 2 (fun x : ℝ => 2*x)) ∧
 ¬ ∃ π : ℝ → Measure (ℝ × ℝ), (∀ a, IsProbabilityMeasure (π a) ∧
 (π a).map Prod.fst = Measure.dirac 0 ∧ (π a).map Prod.snd = Measure.dirac a) ∧
 (∀ a, HasDerivAt (fun s => firstTerm (π s)) (2*a) a) := by sorry
end OMA.S_mo_492537
