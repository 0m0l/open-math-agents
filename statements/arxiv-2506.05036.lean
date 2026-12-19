import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open Filter
open scoped Topology

namespace OMA.S_arxiv_2506_05036

/-- The center angle for two equal hyperbolic radii. For the acute angle
in Lemma 2.13, its sine-squared formula is equivalent to this tangent formula. -/
noncomputable def equalRadiusAngle (Θ t : ℝ) : ℝ :=
  Real.arctan (Real.tan (Θ / 2) / Real.cosh t)

/-- Ge, Hua, Yu and Zhou, Lemma 2.13, hyperbolic case. -/
theorem main :
    ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
      ContDiffOn ℝ 1 (equalRadiusAngle Θ) (Set.Ioi 0) ∧
      StrictAntiOn (equalRadiusAngle Θ) (Set.Ioi 0) ∧
      Tendsto (equalRadiusAngle Θ) (𝓝[>] 0) (𝓝 (Θ / 2)) ∧
      Tendsto (equalRadiusAngle Θ) atTop (𝓝 0) := by sorry

end OMA.S_arxiv_2506_05036
