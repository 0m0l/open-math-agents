import Mathlib

namespace OMA.S_mo_427468

open Finset MeasureTheory ProbabilityTheory

/-- https://mathoverflow.net/questions/427468 asks for the decay of the expected
squared Gram–Schmidt residual when independent Gaussian vectors with variances
1,1/2,...,1/d are first normalized. Independent standard normal coordinates are
scaled by the square roots of those variances. The distance to the span of the
first k vectors is the infimum over all their linear combinations. Dividing its
square by the squared length of the fresh vector gives exactly the squared
residual after normalization, since normalizing the earlier vectors preserves
their span. H is the harmonic sum. The lower bound removes the first k weights;
the upper bound allows any cutoff m at the cost of the displayed sampling error.
Choosing m near k/H(d) gives the explicit uniform error shown in the last bound. There was no posted answer on MathOverflow.
Credit: @mjkang-estrella -/
noncomputable def H (d : ℕ) : ℝ := ∑ i ∈ range d, ((i:ℝ)+1)⁻¹

noncomputable def normal (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)

noncomputable def vector {d : ℕ} (g : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => Real.sqrt (((j.val:ℝ)+1)⁻¹)*g j)

noncomputable def residual {d k : ℕ} (X : Fin k → Fin d → ℝ) (g : Fin d → ℝ) : ℝ :=
  let dist := ⨅ a : Fin k → ℝ, ‖vector g-∑ h, a h • vector (X h)‖
  dist^2/‖vector g‖^2

noncomputable def expected (d k : ℕ) : ℝ :=
  ∫ X, ∫ g, residual X g ∂normal d ∂Measure.pi (fun _ : Fin k => normal d)

theorem main : (∀ d, 0<d → expected d 0=1) ∧ ∀ (d k : ℕ), 0<d → 0<k → k≤d →
    H d-H k-2 ≤ H d*expected d k ∧
    (∀ m : ℕ, m≤d → H d*expected d k ≤ H d-H m+((m:ℝ)*H d+H m)/k+2) ∧
    |expected d k-(1-H k/H d)|≤(5+Real.log (H d))/H d := by
  sorry

end OMA.S_mo_427468
