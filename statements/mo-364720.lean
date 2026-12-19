import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Linarith

/-!
# An odd half-eigenspace for a self-dual fermionic covariance

Source: https://mathoverflow.net/questions/364720

On one complex line and two square-summable sequence spaces, the covariance is one half
on the line, the identity on one sequence space, and zero on the other. Particle–hole
conjugation conjugates the line and exchanges the two copies with coordinate conjugation.
The resulting simple half eigenvalue precludes the proposed paired diagonalization.
-/

namespace OMA.S_mo_364720

open WithLp
open scoped InnerProductSpace

/-- A countably infinite square-summable mode space. -/
abbrev Modes : Type := lp (fun _ : ℕ => ℂ) 2

/-- The two infinite summands with their Hilbert direct-sum norm. -/
abbrev ModePair : Type := WithLp 2 (Modes × Modes)

/-- A Hilbert line orthogonally adjoined to the pair. -/
abbrev Space : Type := WithLp 2 (ℂ × ModePair)

/-- The line singled out by the eigenvalue one half. -/
noncomputable def line (z : ℂ) : Space := toLp 2 (z, 0)

/-- The real scalar one half in the complex field. -/
noncomputable def half : ℂ := ((1 / 2 : ℝ) : ℂ)

/-- A positive self-dual contraction with a simple half eigenvalue and no paired form. -/
theorem main :
    ∃ (S : Space →ₗ[ℂ] Space) (C : Space → Space),
      (∀ x, C (C x) = x ∧ ‖C x‖ = ‖x‖) ∧
      (∀ (a b : ℂ) (x y : Space), C (a • x + b • y) = star a • C x + star b • C y) ∧
      (∀ x, C (S (C x)) = x - S x) ∧
      (∀ x y : Space, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ) ∧
      (∀ x : Space, 0 ≤ (⟪x, S x⟫_ℂ).re ∧
        (⟪x, S x⟫_ℂ).re ≤ ‖x‖ ^ 2 ∧ ‖S x‖ ≤ ‖x‖) ∧
      (∀ x : Space, S x = half • x ↔ ∃ z : ℂ, x = line z) ∧
      ¬ ∃ (B : Modes →ₗ[ℂ] Modes) (W : (Modes × Modes) ≃ₗ[ℂ] Space),
        ∀ x : Modes × Modes, S (W x) = W (B x.1, x.2 - B x.2) := by
  sorry

end OMA.S_mo_364720
