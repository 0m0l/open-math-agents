import Mathlib

/-!
# Failure of the planar endpoint Caccioppoli estimate

Source: https://mathoverflow.net/questions/411925
Credit: @kent234535

It suffices to take the identity coefficient matrix and zero divergence
forcing, with concentric balls of radii 1 and 2 in the plane. For a radial
function u(x)=U(|x|²), put t=|x|². The planar area integral of a radial
quantity on the ball of radius R is π times its t-integral on [0,R²].
The gradient energy density is 4t(U')² and the source is −4(t U')'.
These radial formulas give the planar problem in one coordinate.
-/

open MeasureTheory

namespace OMA.S_mo_411925

noncomputable def profile (a t : ℝ) : ℝ := -Real.log (t + a) / 2
noncomputable def slope (a t : ℝ) : ℝ := -1 / (2 * (t + a))
noncomputable def source (a t : ℝ) : ℝ := 2 * a / (t + a)^2

theorem main : ∀ M : ℝ, 0 ≤ M →
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 4,
        HasDerivAt (profile a) (slope a t) t ∧
        HasDerivAt (fun s => -4 * (s * slope a s)) (source a t) t ∧ 0 ≤ source a t) ∧
      (∫ t in (0 : ℝ)..4, (profile a t)^2) ≤ 100 ∧
      (∫ t in (0 : ℝ)..4, |source a t|) ≤ 2 ∧
      M < ∫ t in (0 : ℝ)..1, 4 * t * (slope a t)^2 := by
  sorry

end OMA.S_mo_411925
