import Mathlib

/-!
# Total curvature of real-analytic metrics on planar open surfaces
Source: https://mathoverflow.net/questions/402738

The asker asks whether on a real-analytic open (noncompact, boundaryless) surface `M` every real
number `λ` is the total Gaussian curvature `∫_M κ_g dA_g` of some real-analytic Riemannian metric
`g` on `M`.

We prove that the answer is yes for every planar open surface: every nonempty open subset `U` of
the plane with its standard real-analytic structure (this covers the plane itself, discs,
punctured planes, annuli, complements of Cantor sets, and so on).

The metric produced is conformal, `g = e^{2u} (dx² + dy²)` with `u` real analytic on `U` (so `g` is
a real-analytic Riemannian metric on `U`). For such a metric the Gaussian curvature is
`K = -e^{-2u} Δu` (Liouville's formula, `Δu = u_xx + u_yy`) and the area form is `e^{2u} dx dy`.
The theorem gives such a `u` for which `K e^{2u}` is Lebesgue integrable over `U` (so the total
curvature converges absolutely) and `∫_U K dA = λ`.
-/

namespace OMA.S_mo_402738

/-- The Laplacian `u_xx + u_yy` of `u` at `p`, computed with partial derivatives. -/
noncomputable def lap (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s => deriv (fun t => u (t, p.2)) s) p.1 +
    deriv (fun s => deriv (fun t => u (p.1, t)) s) p.2

/-- Gaussian curvature of the conformal metric `e^{2u} (dx² + dy²)` at `p`. -/
noncomputable def gaussCurv (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -Real.exp (-2 * u p) * lap u p

theorem main : ∀ (U : Set (ℝ × ℝ)), IsOpen U → U.Nonempty → ∀ lam : ℝ,
    ∃ u : ℝ × ℝ → ℝ, AnalyticOnNhd ℝ u U ∧
      MeasureTheory.IntegrableOn (fun p => gaussCurv u p * Real.exp (2 * u p)) U ∧
      ∫ p in U, gaussCurv u p * Real.exp (2 * u p) = lam := by
  sorry

end OMA.S_mo_402738
