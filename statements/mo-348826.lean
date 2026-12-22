import Mathlib

/- Source: https://mathoverflow.net/questions/348826
   In a two-dimensional isothermal chart with metric w times the
   Euclidean metric, the eigenfunction equation is Δf + eigwf = 0.
   At wavelength scale the derivative bound holds for any smooth
   positive w; there is no constant mean curvature hypothesis.
   The sphere version uses its area measure and geodesic radius,
   written in stereographic coordinates centered at the north pole. -/

namespace OMA.S_mo_348826

open MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def axis (i : Fin 2) : Plane := WithLp.toLp 2 (Pi.single i 1)

noncomputable def lap (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ i : Fin 2, (fderiv ℝ (fun y => fderiv ℝ f y (axis i)) x) (axis i)

noncomputable def sphereDensity (x : Plane) : ℝ := ((1 + ‖x‖^2 / 4)^2)⁻¹

noncomputable def sphereBall (r : ℝ) : Set Plane :=
  {x | 2 * Real.arctan (‖x‖ / 2) < r}

theorem main :
    (∀ (w : Plane → ℝ) (r₀ R : ℝ), 0 < R → R < r₀ →
      ContDiffOn ℝ ⊤ w (Metric.ball 0 r₀) → (∀ x ∈ Metric.ball 0 r₀, 0 < w x) →
      ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ (eig : ℝ) (f : Plane → ℝ), 1 ≤ eig →
          ContDiffOn ℝ ⊤ f (Metric.ball 0 r₀) →
          (∀ x ∈ Metric.ball 0 r₀, lap f x + eig * w x * f x = 0) →
          ‖iteratedFDeriv ℝ j f 0‖^2 ≤ C * eig^(j+1) *
            (∫ x in Metric.ball 0 (R / Real.sqrt eig), f x ^ 2 * w x)) ∧
    (∀ (R : ℝ), 0 < R → ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 0 < n → ∀ f : Plane → ℝ, ContDiff ℝ ⊤ f →
        let eig : ℝ := (n : ℝ) * (n + 1)
        (∀ x, lap f x + eig * sphereDensity x * f x = 0) →
        Integrable (fun x => f x^2 * sphereDensity x) volume →
        ‖iteratedFDeriv ℝ j f 0‖^2 ≤ C * eig^(j+1) *
          (∫ x in sphereBall (R / Real.sqrt eig), f x ^ 2 * sphereDensity x)) := by
  sorry

end OMA.S_mo_348826
