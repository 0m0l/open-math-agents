import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Connected.Basic

/-!
# Projectively flat Hermitian curvature proportional to Kähler form

Source: https://mathoverflow.net/questions/172931

We formalize the rigidity theorem from the answer for the closed (Kähler) case:
on a connected open domain `U` in a complex vector space `E` of complex
dimension at least `2` equipped with a non-degenerate alternating real 2-form
`ω`, if `s : E → ℝ` is differentiable on `U` and `d(s ω) = 0` reduces via
`dω = 0` to `ds ∧ ω = 0` on `U`, then `s` is constant on `U`.
(The general non-closed Hermitian case and bundle classification are not
formalized here.)
-/

namespace OMA.S_mo_172931

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
      [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
      (_ : 2 ≤ Module.finrank ℂ E)
      (U : Set E) (_ : IsOpen U) (_ : IsPreconnected U)
      (ω : E → AlternatingMap ℝ E ℝ (Fin 2))
      (_ : ∀ p ∈ U, ∀ u : E, (∀ v : E, ω p ![u, v] = 0) → u = 0)
      (s : E → ℝ) (_ : DifferentiableOn ℝ s U)
      (_ : ∀ p ∈ U, ∀ x y z : E,
        fderiv ℝ s p x * ω p ![y, z] +
        fderiv ℝ s p y * ω p ![z, x] +
        fderiv ℝ s p z * ω p ![x, y] = 0),
      ∀ p ∈ U, ∀ q ∈ U, s p = s q := by
  sorry

end OMA.S_mo_172931
