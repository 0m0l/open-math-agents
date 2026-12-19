import Mathlib

/-! Directional Distortion of a Surface: interpolation of inner and outer radial surfaces according to alignment with a unit loading direction. https://mathoverflow.net/questions/73453 -/
namespace OMA.S_mo_73453
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Dir := {u : V // ‖u‖ = 1}
noncomputable def radius (a b : Dir → ℝ) (d u : Dir) : ℝ :=
  let c := inner ℝ (d : V) (u : V)
  (a u + b u) / 2 + c * ((b u - a u) / 2)
noncomputable def surface (a b : Dir → ℝ) (d u : Dir) : V := radius a b d u • (u : V)
theorem main : ∀ (a b : Dir → ℝ), Continuous a → Continuous b →
  (∀ u, 0 < a u ∧ a u < b u) → ∀ d : Dir,
  Continuous (surface a b d) ∧ ∀ u : Dir,
  a u ≤ ‖surface a b d u‖ ∧ ‖surface a b d u‖ ≤ b u ∧
  (0 < inner ℝ (d : V) (u : V) → (a u + b u)/2 < ‖surface a b d u‖) ∧
  (inner ℝ (d : V) (u : V) < 0 → ‖surface a b d u‖ < (a u + b u)/2) ∧
  (u.val = d.val → ‖surface a b d u‖ = b u) ∧
  (u.val = -d.val → ‖surface a b d u‖ = a u) := by sorry
end OMA.S_mo_73453
