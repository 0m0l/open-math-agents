import Mathlib

/-!
# Differentiability of the center manifold reduction conjugacy

In the discrete-time reduction principle, the model map is the restriction to
an invariant center graph times the transverse linear map. We ask whether a
local conjugacy to that model can be chosen with derivative equal to the identity
at the fixed point. We use smooth real maps with an invertible linearization
and a twice continuously differentiable local center graph.

Source: https://mathoverflow.net/questions/510775
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_510775

open Filter
open scoped ContDiff

abbrev Coords (n : ℕ) := Fin n → ℝ
abbrev Phase (c d : ℕ) := Coords c × Coords d

/-- The continuous linear map given by a real matrix in the standard basis. -/
noncomputable def linearPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Coords n →L[ℝ] Coords n :=
  LinearMap.toContinuousLinearMap A.toLin'

/-- Eigenvalues are taken over the complex numbers, also for real matrices. -/
def IsEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) : Prop :=
  (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot z

theorem main :
    ∀ (c d : ℕ) (B : Matrix (Fin c) (Fin c) ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
      (F : Phase c d → Phase c d),
      (∀ z : ℂ, IsEigenvalue B z → ‖z‖ = 1) →
      (∀ z : ℂ, IsEigenvalue C z → ‖z‖ ≠ 1) → C.det ≠ 0 →
      F 0 = 0 → ContDiffAt ℝ ∞ F 0 →
      HasFDerivAt F ((linearPart B).prodMap (linearPart C)) 0 →
      ∃ (h : Coords c → Coords d) (H : OpenPartialHomeomorph (Phase c d) (Phase c d)),
        h 0 = 0 ∧ ContDiffAt ℝ 2 h 0 ∧
        HasFDerivAt h (0 : Coords c →L[ℝ] Coords d) 0 ∧
        (∀ᶠ ξ in nhds 0, (F (ξ, h ξ)).2 = h (F (ξ, h ξ)).1) ∧
        0 ∈ H.source ∧ H 0 = 0 ∧
        HasFDerivAt (fun z ↦ H z) (ContinuousLinearMap.id ℝ (Phase c d)) 0 ∧
        ∀ᶠ z in nhds 0,
          H (F z) = ((F ((H z).1, h (H z).1)).1, linearPart C (H z).2) := by
  sorry

end OMA.S_mo_510775
