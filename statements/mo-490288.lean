import Mathlib

/-! Source: https://mathoverflow.net/questions/490288 -/

namespace OMA.S_mo_490288

open MeasureTheory Set Filter
open scoped Topology ENNReal

abbrev Path (d : ℕ) := C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d))

/-- Uniform tightness after weighting the path measures by a positive continuous function gives a vaguely convergent subsequence. -/
theorem main : ∀ d : ℕ, letI : MeasurableSpace (Path d) := borel (Path d)
    ∀ (μ : ℕ → Measure (Path d)) (w : C(Path d, ℝ)), (∀ x, 0 < w x) →
    let ν := fun n => (μ n).withDensity (fun x => ENNReal.ofReal (w x))
    (∀ n, IsProbabilityMeasure (ν n)) →
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (Path d), IsCompact K ∧ ∀ n, ν n Kᶜ ≤ ε) →
    ∃ (ρ : Measure (Path d)) (φ : ℕ → ℕ), SigmaFinite ρ ∧ StrictMono φ ∧
      ∀ f : C(Path d, ℝ),
        (HasCompactSupport f ∨ ∃ C : ℝ, ∀ x, ‖f x / w x‖ ≤ C) →
        Tendsto (fun n => ∫ x, f x ∂μ (φ n)) atTop (𝓝 (∫ x, f x ∂ρ)) := by sorry

end OMA.S_mo_490288
