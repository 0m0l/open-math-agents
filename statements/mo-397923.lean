import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Strong convergence under Friedrichs exhaustion of a connection Laplacian

Source: https://mathoverflow.net/questions/397923
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

This is the form-domain formulation of the exhaustion in the question.
For a connection Laplacian, H is the space of square-integrable
sections and V is the completion of compactly supported smooth
sections for the norm (‖u‖² + ‖∇u‖²)^(1/2). The inclusion J : V → H
and the closed subspaces V_j obtained from sections supported in U_j
encode the original Friedrichs forms. Every compactly supported
section is supported in some U_j, so the union of these subspaces
is dense in V. The orthogonal projection in V inserts the Dirichlet
condition into the shifted resolvent. The heat operators on U_j
are restricted and then extended by zero in H.
-/

namespace OMA.S_mo_397923

open Filter
open scoped Topology

noncomputable section

def heatFromResolvent {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (t : ℝ) (R : H →L[ℂ] H) : H →L[ℂ] H :=
  cfc (fun r : ℝ => if 0 < r then Real.exp (-t * (r⁻¹ - 1)) else 0) R

theorem main :
    ∀ (H V : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (J : V →L[ℂ] H) (D : ℕ → Submodule ℂ V) [∀ j, (D j).HasOrthogonalProjection],
        Function.Injective J → DenseRange J → ‖J‖ ≤ 1 →
        Monotone D → (⨆ j, D j).topologicalClosure = ⊤ →
        let R := J.comp J.adjoint
        let Rj := fun j => J.comp ((D j).starProjection.comp J.adjoint)
        let Hj := fun j => ((D j).map J.toLinearMap).topologicalClosure
        (∀ f : H, Tendsto (fun j => (Hj j).starProjection f) atTop (𝓝 f)) ∧
        (∀ (t : ℝ), 0 < t → ∀ f : H,
          Tendsto (fun j => heatFromResolvent t (Rj j) f) atTop
            (𝓝 (heatFromResolvent t R f))) := by
  sorry

end

end OMA.S_mo_397923
