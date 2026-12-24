import Mathlib

/-!
Source: https://mathoverflow.net/questions/111564
Credit: @Kay0k1

Unramified spherical component only, up to normalization. For the three
positive roots of split A2, analyze the reciprocal squared Macdonald
c-function in unitary Satake coordinates. Prove it descends through
common unit scaling (the projective dual torus for SL3), vanishes exactly
on the root walls and is positive elsewhere. This does not derive the
Plancherel formula or treat nonspherical representations.
-/

namespace OMA.S_mo_111564

noncomputable def factor (p : ℕ) (x y : ℂ) : ℝ :=
  ‖x - y‖ ^ 2 / ‖x - (p : ℂ)⁻¹ * y‖ ^ 2

noncomputable def density (p : ℕ) (x y z : ℂ) : ℝ :=
  factor p x y * factor p x z * factor p y z

theorem main :
    ∀ (p : ℕ), p.Prime → ∀ x y z : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 →
      (∀ u : ℂ, ‖u‖ = 1 → density p (u*x) (u*y) (u*z) = density p x y z) ∧
      (density p x y z = 0 ↔ x = y ∨ x = z ∨ y = z) ∧
      (0 < density p x y z ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z) := by
  sorry

end OMA.S_mo_111564
