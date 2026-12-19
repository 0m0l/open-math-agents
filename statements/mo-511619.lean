import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Symmetries of the spinor cross-ratio on a sphere

Source: https://mathoverflow.net/questions/511619
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This is the third question in the post. We use matrices for the Clifford
action on the spinor space and compute the volume of a pair of eigenbases
using their concatenated determinant. The group SO⁺(1,d) is described
by determinant, Lorentz form preservation, and future-cone preservation.
-/

namespace OMA.S_mo_511619

open scoped Manifold ContDiff RealInnerProductSpace

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Sphere (d : ℕ) := Metric.sphere (0 : Euclidean d) 1

abbrev Spinors (r : ℕ) := Fin (r + r) → ℂ

/-- A real-linear Clifford action with negative Euclidean sign. -/
def IsSpinAction {d r : ℕ} (action : Euclidean d →ₗ[ℝ] Module.End ℂ (Spinors r)) : Prop :=
  (∀ v, action v * action v = (-((‖v‖ ^ 2 : ℝ) : ℂ)) • 1) ∧
  ∀ W : Submodule ℂ (Spinors r),
    (∀ v, ∀ s ∈ W, action v s ∈ W) → W = ⊥ ∨ W = ⊤

abbrev Eigenbasis {d r : ℕ} (action : Euclidean d →ₗ[ℝ] Module.End ℂ (Spinors r))
    (v : Sphere d) := Module.Basis (Fin r) ℂ ((action v.val).eigenspace Complex.I)

/-- The complex volume of the concatenation of the two eigenbases. -/
noncomputable def pairVolume {d r : ℕ} {action : Euclidean d →ₗ[ℝ] Module.End ℂ (Spinors r)}
    {v w : Sphere d} (a : Eigenbasis action v) (b : Eigenbasis action w) : ℂ :=
  (Matrix.of fun i => Fin.addCases (fun j => (a j : Spinors r) i)
    (fun j => (b j : Spinors r) i)).det

/-- The determinant cross-ratio from the four +i eigenspaces. -/
noncomputable def crossRatio {d r : ℕ}
    {action : Euclidean d →ₗ[ℝ] Module.End ℂ (Spinors r)}
    (basis : ∀ v, Eigenbasis action v) (v : Fin 4 → Sphere d) : ℂ :=
  (pairVolume (basis (v 0)) (basis (v 3)) * pairVolume (basis (v 1)) (basis (v 2))) /
    (pairVolume (basis (v 0)) (basis (v 2)) * pairVolume (basis (v 1)) (basis (v 3)))

abbrev Lorentz (d : ℕ) := ℝ × Euclidean d

/-- The Lorentz quadratic form with the positive time coordinate. -/
noncomputable def lorentzForm {d : ℕ} (x : Lorentz d) : ℝ :=
  x.1 ^ 2 - ‖x.2‖ ^ 2

/-- The projectivized action on future null rays represented by vectors (1,v). -/
def IsLorentzAction {d : ℕ} (f : Sphere d → Sphere d) : Prop :=
  ∃ g : Lorentz d ≃ₗ[ℝ] Lorentz d,
    LinearMap.det g.toLinearMap = 1 ∧
    (∀ x, lorentzForm (g x) = lorentzForm x) ∧
    ∀ v : Sphere d, ∃ t : ℝ, 0 < t ∧ g (1, v.val) = t • ((1 : ℝ), (f v).val)

theorem main :
    ∀ (n r : ℕ) (_ : 0 < n) (_ : 0 < r)
      (action : Euclidean (n + 1) →ₗ[ℝ] Module.End ℂ (Spinors r))
      (_ : IsSpinAction action) (basis : ∀ v, Eigenbasis action v)
      (f : Sphere (n + 1) ≃ₘ⟮𝓡 n, 𝓡 n⟯ Sphere (n + 1)),
      (∀ v : Fin 4 → Sphere (n + 1), Function.Injective v →
        crossRatio basis (fun i => f (v i)) = crossRatio basis v) ↔ IsLorentzAction f := by
  sorry

end OMA.S_mo_511619
