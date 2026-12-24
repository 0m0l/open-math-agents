import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Local stability of level sets under spatial C¹ convergence

Source: https://mathoverflow.net/questions/165929
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The constant family exhibits loss of a singular level set. A split
surjective derivative at a point of the limiting fiber gives graphs
on one common neighborhood for all sufficiently small positive times.
Their convergence is uniform on the chosen kernel ball.
-/

namespace OMA.S_mo_165929

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def C1ConvergenceOnBalls (f : ℝ → E → F) (g : E → F) : Prop :=
  ∀ R : ℝ, 0 < R →
    TendstoUniformlyOn f g (𝓝[>] (0 : ℝ)) (Metric.closedBall 0 R) ∧
    TendstoUniformlyOn (fun t => fderiv ℝ (f t)) (fderiv ℝ g)
      (𝓝[>] (0 : ℝ)) (Metric.closedBall 0 R)

def IsLocalFiberGraph (K : Submodule ℝ E) (L : F →L[ℝ] E) (x : E) (a : F)
    (r s : ℝ) (f : E → F) (g : K → F) : Prop :=
  ContDiffOn ℝ 1 g (Metric.ball 0 r) ∧
    ∀ v ∈ Metric.ball (0 : K) r, g v ∈ Metric.ball (0 : F) s ∧
      ∀ w ∈ Metric.ball (0 : F) s, f (x + (v : E) + L w) = a ↔ w = g v

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
      C1ConvergenceOnBalls (fun t (_ : E) => t) (fun _ => (0 : ℝ)) ∧
      ∀ t : ℝ, 0 < t → {x : E | (fun _ : E => t) x = 0} = ∅) ∧
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : ℝ → E → F) (g : E → F) (x : E) (L : F →L[ℝ] E),
      ContDiff ℝ 1 g → (∀ t : ℝ, 0 < t → ContDiff ℝ 1 (f t)) →
      C1ConvergenceOnBalls f g → (fderiv ℝ g x).comp L = ContinuousLinearMap.id ℝ F →
      let K := (fderiv ℝ g x).toLinearMap.ker
      ∃ (r s : ℝ) (h : K → F) (H : ℝ → K → F),
        0 < r ∧ 0 < s ∧ h 0 = 0 ∧
        IsLocalFiberGraph K L x (g x) r s g h ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), IsLocalFiberGraph K L x (g x) r s (f t) (H t)) ∧
        TendstoUniformlyOn H h (𝓝[>] (0 : ℝ)) (Metric.ball 0 r) := by
  sorry

end

end OMA.S_mo_165929
