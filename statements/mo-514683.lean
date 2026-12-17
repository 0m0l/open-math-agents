import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Analytic flows avoiding returns to Hopf fibers

MathOverflow question 514683
https://mathoverflow.net/questions/514683/the-orbit-of-an-arbitrary-hopf-circle-under-the-flow-of-an-analytic-counter-examp
Credit: @deepqntm
-/

namespace OMA.S_mo_514683

private abbrev Ambient := EuclideanSpace ℂ (Fin 2)
private abbrev Sphere := Metric.sphere (0 : Ambient) 1

/-- Does the unit sphere in $\mathbb C^2$ carry a nowhere-zero real-analytic
vector field whose flow at every nonzero time maps each Hopf fiber disjointly
from itself? The fibers are the orbits of complex scalars of norm one. The
ambient vector field is analytic on a neighborhood of the sphere and tangent
along the sphere. The derivative condition makes the flow solve its ODE. -/
theorem main :
    ∃ (V : Ambient → Ambient) (φ : ℝ → Sphere → Sphere),
      AnalyticOnNhd ℝ V (Metric.sphere (0 : Ambient) 1) ∧
      (∀ p : Sphere, V p ≠ 0 ∧ (inner ℂ (p : Ambient) (V p)).re = 0) ∧
      Continuous (Function.uncurry φ) ∧
      (∀ p : Sphere, φ 0 p = p) ∧
      (∀ (s t : ℝ) (p : Sphere), φ (s + t) p = φ s (φ t p)) ∧
      (∀ (t : ℝ) (p : Sphere), HasDerivAt (fun s : ℝ => (φ s p : Ambient)) (V (φ t p)) t) ∧
      ∀ (t : ℝ) (p : Sphere) (z : ℂ),
        t ≠ 0 → ‖z‖ = 1 → (φ t p : Ambient) ≠ z • (p : Ambient) := by
  sorry

end OMA.S_mo_514683
