import OMAStatements.S_mo_264083

/-!
Credit: @bigdegenenergy

For a conformal metric, interpolate its logarithmic factor with that of the
round metric. The round logarithmic factor is `log ((1 + |x|²) / 2)` in both
charts. On a Euclidean orthonormal pair, the conformal curvature sign is the
sign of the Hessian trace on the spanned plane minus the squared norm of the
orthogonal projection of the gradient onto its complement. This expression
is concave under the interpolation, so the conformal step includes starting
metrics with flat planes and asks for strict positivity at every positive time.
The two endpoint factors have the same additive chart-overlap law.

The complementary step is restricted to metrics with no such log factor
in the fixed charts; it does not assert a specific deformation for them.
-/

namespace OMA.R_mo_264083_R1

open OMA.S_mo_264083 (Point Coefficients ChartPair SphereMetric CurvatureSign SmoothTopologyPath)

/-- The explicit conformal interpolation preserves the metric and curvature
conditions, including strict curvature for positive time. -/
def H1 : Prop :=
  ∀ (n : ℕ), 7 ≤ n → ∀ (g : ChartPair n) (w : Bool → Point n → ℝ),
    SphereMetric g → CurvatureSign g false →
    (∀ c x, g c x = Real.exp (-2 * w c x) • (1 : Matrix (Fin n) (Fin n) ℝ)) →
    let path : unitInterval → ChartPair n := fun t c x =>
      Real.exp (-2 * ((1 - (t : ℝ)) * w c x +
        (t : ℝ) * Real.log ((1 + ∑ j, (x j) ^ 2) / 2))) • (1 : Matrix (Fin n) (Fin n) ℝ)
    SmoothTopologyPath path ∧
      (∀ t, SphereMetric (path t) ∧ CurvatureSign (path t) false) ∧
      (∀ t : unitInterval, 0 < (t : ℝ) → CurvatureSign (path t) true)

/-- The open remainder: deformation for nonconformal starting metrics. -/
def H2 : Prop :=
  ∀ (n : ℕ), 7 ≤ n → ∀ g : ChartPair n, SphereMetric g → CurvatureSign g false →
    (¬ ∃ w : Bool → Point n → ℝ,
      ∀ c x, g c x = Real.exp (-2 * w c x) • (1 : Matrix (Fin n) (Fin n) ℝ)) →
    ∃ path : unitInterval → ChartPair n,
      path 0 = g ∧ SmoothTopologyPath path ∧
      (∀ t, SphereMetric (path t) ∧ CurvatureSign (path t) false) ∧
      CurvatureSign (path 1) true

theorem main : H1 → H2 → type_of% @OMA.S_mo_264083.main := by
  intro h₁ h₂ n hn g hg hk
  by_cases hc : ∃ w : Bool → Point n → ℝ,
      ∀ c x, g c x = Real.exp (-2 * w c x) • (1 : Matrix (Fin n) (Fin n) ℝ)
  · obtain ⟨w, hw⟩ := hc
    let path : unitInterval → ChartPair n := fun t c x =>
      Real.exp (-2 * ((1 - (t : ℝ)) * w c x +
        (t : ℝ) * Real.log ((1 + ∑ j, (x j) ^ 2) / 2))) • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hp : SmoothTopologyPath path ∧
        (∀ t, SphereMetric (path t) ∧ CurvatureSign (path t) false) ∧
        (∀ t : unitInterval, 0 < (t : ℝ) → CurvatureSign (path t) true) :=
      h₁ n hn g w hg hk hw
    refine ⟨path, ?_, hp.1, hp.2.1, hp.2.2 1 ?_⟩
    · funext c x
      simpa [path] using (hw c x).symm
    · change (0 : ℝ) < 1
      exact zero_lt_one
  · exact h₂ n hn g hg hk hc

end OMA.R_mo_264083_R1
