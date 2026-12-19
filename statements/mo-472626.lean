import Mathlib

/-!
# Stability of analytic continuation from the complement of a compact set
Source: https://mathoverflow.net/questions/472626

The asker considers a Banach space `Q` of entire functions with a growth condition
`|f z| ≤ c * exp (a * |z| ^ γ)`, a compact set `K`, and the operator `R` which keeps `f` outside `K`
and sets it to `0` on `K`. He asks for results of the form `‖f - g‖ ≤ C * ‖R f - R g‖`.

Here `Q` carries the natural weighted sup norm `‖f‖ = sup_z |f z| * exp (-(a * |z| ^ γ))`
(finite exactly when `f` satisfies the growth condition).  We prove the stability inequality with the
explicit constant `C = exp (a * ρ ^ γ)`, where `K` lies in the closed disc of radius `ρ`:
`‖f - g‖ ≤ exp (a * ρ ^ γ) * ‖R f - R g‖`, for all entire `f`, `g` in `Q`.
-/

namespace OMA.S_mo_472626

/-- The weight `exp (-(a * |z| ^ γ))`. -/
noncomputable def weight (a γ : ℝ) (z : ℂ) : ℝ := Real.exp (-(a * ‖z‖ ^ γ))

/-- The weighted sup norm of a function `ℂ → ℂ`. -/
noncomputable def wnorm (a γ : ℝ) (h : ℂ → ℂ) : ℝ := ⨆ z : ℂ, ‖h z‖ * weight a γ z

/-- The restriction operator `R`: keep `f` off `K`, put `0` on `K`. -/
noncomputable def R (K : Set ℂ) (f : ℂ → ℂ) : ℂ → ℂ := Kᶜ.indicator f

theorem main : ∀ (a γ ρ : ℝ), 0 < a → 0 < γ → 0 ≤ ρ → ∀ (K : Set ℂ), IsCompact K →
    K ⊆ Metric.closedBall (0 : ℂ) ρ → ∀ f g : ℂ → ℂ, Differentiable ℂ f → Differentiable ℂ g →
    BddAbove (Set.range fun z => ‖f z‖ * weight a γ z) →
    BddAbove (Set.range fun z => ‖g z‖ * weight a γ z) →
    wnorm a γ (fun z => f z - g z) ≤
      Real.exp (a * ρ ^ γ) * wnorm a γ (fun z => R K f z - R K g z) := by
  sorry

end OMA.S_mo_472626
