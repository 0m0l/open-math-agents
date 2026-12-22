import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_2511_14757

/-- Equation (5.2), differentiating the transition density in (5.1)
with respect to its starting point, at terminal time one. -/
theorem main :
    ∀ (d : ℕ) (η s : ℝ), 0 < η → s < 1 →
    ∀ x y : EuclideanSpace ℝ (Fin d),
    let p := fun z : EuclideanSpace ℝ (Fin d) =>
      (2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2) *
        Real.exp (-(‖z - y‖ ^ 2) / (2 * η * (1 - s)))
    η • gradient (fun z => Real.log (p z)) x = (1 - s)⁻¹ • (y - x) := by
  sorry

end OMA.S_arxiv_2511_14757
