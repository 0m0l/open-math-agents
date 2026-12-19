import Mathlib
/-! # Bessel decay for nonhomogeneous PDE
https://mathoverflow.net/questions/312141 -/
namespace OMA.S_mo_312141
open scoped ContDiff
abbrev Pt := ℝ × ℝ
noncomputable def rad (p : Pt) := Real.sqrt (p.1^2+p.2^2)
noncomputable def lap (u : Pt → ℝ) (p : Pt) := deriv (deriv (fun t => u (t,p.2))) p.1 + deriv (deriv (fun t => u (p.1,t))) p.2
def decay (k : ℝ) (f : Pt → ℝ) := ∃ C R : ℝ, 0 < C ∧ ∀ p, 0 < p.2 → R ≤ rad p → |f p| ≤ C * Real.exp (-k * rad p) / Real.sqrt (rad p)
theorem main : ∀ (k : ℝ), 0 < k → ∀ u g : Pt → ℝ,
    ContDiffOn ℝ ∞ u {p | 0 ≤ p.2} → ContDiffOn ℝ ∞ g {p | 0 ≤ p.2} →
    ContDiff ℝ ∞ (fun x : ℝ => u (x,0)) → MeasureTheory.Integrable (fun x : ℝ => u (x,0)) →
    (∀ p, 0 < p.2 → 0 < g p ∧ lap u p - k^2*u p = -g p) → decay k g → decay k u := by sorry
end OMA.S_mo_312141
