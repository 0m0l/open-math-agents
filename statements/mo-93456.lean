import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Analytic extension of harmonic functions with Robin boundary data

Source: https://mathoverflow.net/questions/93456
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

Analytic boundary charts are given by regular local defining functions,
negative inside the domain. The Robin condition uses the outward unit
normal and the derivative of the solution from the closed domain.
-/

namespace OMA.S_mo_93456

open scoped ContDiff InnerProductSpace

noncomputable section

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

def regularAnalyticPatch {d : ℕ} (D : Set (Point d)) (x : Point d)
    (r : ℝ) (ρ : Point d → ℝ) : Prop :=
  0 < r ∧ ρ x = 0 ∧ gradient ρ x ≠ 0 ∧
    (∀ y ∈ Metric.ball x r, AnalyticAt ℝ ρ y) ∧
    (∀ y ∈ Metric.ball x r, y ∈ D ↔ ρ y < 0)

def hasRobinData {d : ℕ} (D : Set (Point d)) (u : Point d → ℝ) (lam : ℝ) : Prop :=
  ∀ x ∈ frontier D, ∃ (r : ℝ) (ρ : Point d → ℝ),
    regularAnalyticPatch D x r ρ ∧
      fderivWithin ℝ u (closure D) x ((‖gradient ρ x‖ : ℝ)⁻¹ • gradient ρ x) =
        lam * u x

theorem main :
    ∀ (d : ℕ) (D : Set (Point d)) (u : Point d → ℝ) (lam : ℝ),
      0 < d → IsOpen D → ContDiffOn ℝ 1 u (closure D) → ContDiffOn ℝ 2 u D →
      (∀ x ∈ D, InnerProductSpace.laplacianWithin u D x = 0) →
      hasRobinData D u lam →
      ∃ (U : Set (Point d)) (v : Point d → ℝ),
        IsOpen U ∧ closure D ⊆ U ∧ Set.EqOn v u (closure D) ∧
        ∀ x ∈ U, AnalyticAt ℝ v x := by
  sorry

end

end OMA.S_mo_93456
