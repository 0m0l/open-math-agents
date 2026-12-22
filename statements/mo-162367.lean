import Mathlib
/-! # Asymptotic comparison of L² sections versus generating sections
https://mathoverflow.net/questions/162367

Counterexample on the complex projective plane in the chart Z=1 (the omitted line has smooth volume zero). Take L=O(1), E=O(2), and the independent sections X²,Y². Sections of O(d) are recorded by the coefficients of X^i Y^j Z^(d-i-j). The measure can be the chart restriction of any smooth projective volume. -/
namespace OMA.S_mo_162367
open MeasureTheory
abbrev Chart := ℂ × ℂ
def inds (d : ℕ) := ((Finset.range (d+1)).product (Finset.range (d+1))).filter (fun ij => ij.1 + ij.2 ≤ d)
noncomputable def mono (ij : ℕ × ℕ) (z : Chart) : ℂ := z.1 ^ ij.1 * z.2 ^ ij.2
noncomputable def ratio (m : ℕ) (c : ℕ × ℕ → ℂ) (z : Chart) : ℝ :=
  ‖∑ ij ∈ inds (m+2), c ij * mono ij z‖^2 / ((∑ ij ∈ inds m, ‖mono ij z‖^2) * (‖z.1‖^4 + ‖z.2‖^4))
theorem main : ∀ (μ : Measure Chart) [IsFiniteMeasure μ], ∀ m : ℕ, ∃ c : ℕ × ℕ → ℂ,
  Integrable (ratio m c) μ ∧ ¬ ∃ a b : ℕ × ℕ → ℂ, ∀ ij ∈ inds (m+2), c ij =
    ∑ uv ∈ inds m, ((if ij = (uv.1+2,uv.2) then a uv else 0) + (if ij = (uv.1,uv.2+2) then b uv else 0)) := by sorry
end OMA.S_mo_162367
