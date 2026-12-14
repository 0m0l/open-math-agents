import Mathlib
/-! # Extension of function that minimizes function of Fourier transform
https://mathoverflow.net/questions/258704 -/
namespace OMA.S_mo_258704
open MeasureTheory
open scoped FourierTransform SchwartzMap
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def Ext {n : ℕ} (B : Set (E n)) (f : E n → ℝ) (g : 𝓢(E n, ℂ)) : Prop :=
  (∀ z, (g z).im = 0) ∧ ∀ z ∈ B, g z = (f z : ℂ)
noncomputable def moment {n : ℕ} (g : 𝓢(E n, ℂ)) : ℝ := ∫ w, ‖w‖ * ‖(𝓕 g) w‖
theorem main : ∀ {n : ℕ} (B : Set (E n)) (f : E n → ℝ), (∃ g, Ext B f g) → ∀ x ∈ B, ∀ y ∈ B, x ≠ y → |f x - f y| / (2 * Real.pi * ‖x-y‖) ≤ sInf {r | ∃ g, Ext B f g ∧ moment g = r} := by sorry
end OMA.S_mo_258704
