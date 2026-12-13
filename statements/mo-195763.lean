import Mathlib
/-! # Neveu-Schwarz and Ramond sector in the free fermion CFT
https://mathoverflow.net/questions/195763
-/
namespace OMA.S_mo_195763
/-- Logarithmic coordinate on the universal cover, with imaginary period normalized to one. -/
abbrev Sections (s : ℂ) := {f : ℂ → ℂ // Differentiable ℂ f ∧ ∀ z, f (z + Complex.I) = s * f z}
/-- Holomorphic change of frame between the periodic and sign-twisted line. -/
def Gauge (g : ℂ → ℂ) : Prop := Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧ ∀ z, g (z + Complex.I) = -g z
theorem main : (∃ g : ℂ → ℂ, Gauge g ∧ ∃ e : Sections 1 ≃ Sections (-1), ∀ f z, (e f).val z = g z * f.val z) ∧ ¬ ∃ g : ℂ → ℂ, Gauge g ∧ ∀ z, deriv g z = 0 := by sorry
end OMA.S_mo_195763
