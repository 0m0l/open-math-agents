import Mathlib

/-!
# Extrinsic horizontal lift of a plane path to the unit sphere
Source: https://mathoverflow.net/questions/359553

The asker wants to lift a smooth path `w : [0,1] -> R^2` to a path `gamma` in the round sphere
`S^2 = {x in R^3 : ||x|| = 1}` with the same energy, via the orthonormal frame bundle: lift `w`
to a horizontal path in the frame bundle and project down, all written extrinsically in `R^3`.

A point of the frame bundle over `gamma t` is an orthonormal basis `(e1, e2)` of the tangent plane
`gamma t ^ perp`. The path `t -> (gamma t, e1 t, e2 t)` is horizontal for the Levi-Civita connection
iff the frames are parallel, i.e. the tangential part of `e_i'` vanishes, i.e. `e_i'` is a multiple of
`gamma`. It projects to `w` (development, rolling without slipping) iff
`gamma' = w'_1 e1 + w'_2 e2`.

The theorem: for every `C^1` path `w` and every initial point and initial frame there is exactly one
such horizontal lift, and the projected path has the same energy: `||gamma'|| = ||w'||` at every time.
-/

namespace OMA.S_mo_359553

/-- `(gamma, e1, e2)` is a horizontal lift of the path `w` on `[0,1]` to the orthonormal frame
bundle of the unit sphere in `R^3`. -/
def IsHorizontalLift (w : ℝ → EuclideanSpace ℝ (Fin 2))
    (γ e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ = 1 ∧ ‖e₁ t‖ = 1 ∧ ‖e₂ t‖ = 1 ∧
      inner ℝ (γ t) (e₁ t) = 0 ∧ inner ℝ (γ t) (e₂ t) = 0 ∧ inner ℝ (e₁ t) (e₂ t) = 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt γ
        (derivWithin w (Set.Icc 0 1) t 0 • e₁ t + derivWithin w (Set.Icc 0 1) t 1 • e₂ t)
        (Set.Icc 0 1) t) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c₁ c₂ : ℝ,
      HasDerivWithinAt e₁ (c₁ • γ t) (Set.Icc 0 1) t ∧
      HasDerivWithinAt e₂ (c₂ • γ t) (Set.Icc 0 1) t)

theorem main : ∀ (w : ℝ → EuclideanSpace ℝ (Fin 2)), ContDiffOn ℝ 1 w (Set.Icc 0 1) →
    ∀ (p a₁ a₂ : EuclideanSpace ℝ (Fin 3)), ‖p‖ = 1 → ‖a₁‖ = 1 → ‖a₂‖ = 1 →
      inner ℝ p a₁ = 0 → inner ℝ p a₂ = 0 → inner ℝ a₁ a₂ = 0 →
    ∃ γ e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 3),
      (γ 0 = p ∧ e₁ 0 = a₁ ∧ e₂ 0 = a₂) ∧ IsHorizontalLift w γ e₁ e₂ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖derivWithin γ (Set.Icc 0 1) t‖ = ‖derivWithin w (Set.Icc 0 1) t‖) ∧
      ∀ γ' e₁' e₂' : ℝ → EuclideanSpace ℝ (Fin 3),
        γ' 0 = p → e₁' 0 = a₁ → e₂' 0 = a₂ → IsHorizontalLift w γ' e₁' e₂' →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ' t = γ t ∧ e₁' t = e₁ t ∧ e₂' t = e₂ t := by
  sorry

end OMA.S_mo_359553
