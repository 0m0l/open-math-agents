import Mathlib

/-!
# The trace of Fisher information as averaged local KL curvature

Source: https://mathoverflow.net/questions/344015
Credit: @romechenko

The parameter coordinates carry their Euclidean metric. The trace is
the squared length of the score averaged over the sample distribution.
For a finite positive smooth model, the trace divided by the parameter
dimension is also the mean KL curvature over unit parameter directions.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace OMA.S_mo_344015

abbrev Point (d : ℕ) := Fin d → ℝ

noncomputable def logScore {d m : ℕ} (p : Point d → Fin m → ℝ) (θ : Point d) (x : Fin m) (i : Fin d) : ℝ :=
  deriv (fun t : ℝ => Real.log (p (θ + t • Pi.single i 1) x)) 0

noncomputable def fisher {d m : ℕ} (p : Point d → Fin m → ℝ) (θ : Point d) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∑ x, p θ x * logScore p θ x i * logScore p θ x j

noncomputable def divergence {d m : ℕ} (p : Point d → Fin m → ℝ) (θ θ₀ : Point d) : ℝ :=
  ∑ x, p θ x * Real.log (p θ x / p θ₀ x)

noncomputable def sphereLaw (d : ℕ) : Measure (Point d) :=
  (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (fun z =>
    fun i => z i / Real.sqrt (∑ j, (z j) ^ 2))

noncomputable def quadratic {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : Point d) : ℝ :=
  ∑ i, ∑ j, u i * A i j * u j

theorem main :
    (∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ), 0 < d →
      (∫ u, quadratic A u ∂(sphereLaw d)) = A.trace / (d : ℝ)) ∧
    (∀ (d m : ℕ) (p : Point d → Fin m → ℝ) (θ₀ : Point d),
      0 < d → (∀ θ x, 0 < p θ x) → (∀ θ, ∑ x, p θ x = 1) →
      (∀ x, ContDiff ℝ 2 (fun θ => p θ x)) →
      (fisher p θ₀).trace = ∑ x, p θ₀ x * ∑ i, (logScore p θ₀ x i) ^ 2 ∧
      Tendsto (fun r : ℝ =>
        (∫ u, divergence p (θ₀ + r • u) θ₀ ∂(sphereLaw d)) / r ^ 2)
        (nhdsWithin (0 : ℝ) ({0}ᶜ)) (𝓝 ((fisher p θ₀).trace / (2 * (d : ℝ))))) := by
  sorry

end OMA.S_mo_344015
