import Mathlib

/-!
# Extending a Cauchy series with dense exterior poles

Source: https://mathoverflow.net/questions/72590
Credit: @mjkang-estrella

The question asks whether positive rapidly decreasing residues at an enumeration
of all Gaussian rational points outside the closed unit disk can give a series
that extends holomorphically across the circle, and how the exterior sum relates
to the extension. The summability bounds for every k give uniform absolute
convergence on the closed disk for the series and each of its derivatives.
The example has the zero entire extension and a nonzero convergent exterior
value, at a point different from every pole. There is no posted MathOverflow
answer.
-/

namespace OMA.S_mo_72590

open Set

def rationalPoint (z : ℂ) : Prop := ∃ x y : ℚ, z = (x:ℂ)+(y:ℂ)*Complex.I
abbrev poles := {z : ℂ // rationalPoint z ∧ 1 < ‖z‖}

theorem main : ∃ (a : ℕ ≃ poles) (c : ℕ → ℝ),
    (∀ n, 0 < c n) ∧ Antitone c ∧ Summable c ∧
    (∀ k : ℕ, Summable (fun n => c n / (‖(a n : ℂ)‖-1)^(k+1))) ∧
    (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => (c n:ℂ)/(z-(a n:ℂ))) 0) ∧
    ∃ z w : ℂ, 1 < ‖z‖ ∧ ¬ rationalPoint z ∧ w ≠ 0 ∧
      HasSum (fun n => (c n:ℂ)/(z-(a n:ℂ))) w := by
  sorry

end OMA.S_mo_72590
