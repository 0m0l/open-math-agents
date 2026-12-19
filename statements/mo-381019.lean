import Mathlib
/-! # Harmonic analysis on reductive groups over ℝ
https://mathoverflow.net/questions/381019

The split-case comparison of real points already fails for SL₂ → PGL₂.
In the real matrix model of PGL₂, representatives agree up to nonzero scalar.
-/
namespace OMA.S_mo_381019
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
theorem main : ¬ (∀ g : Mat, g.det ≠ 0 → ∃ s : Mat, s.det = 1 ∧
    ∃ c : ℝ, c ≠ 0 ∧ g = c • s) := by sorry
end OMA.S_mo_381019
