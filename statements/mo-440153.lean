import Mathlib

/-!
Source: https://mathoverflow.net/questions/440153
Credit: @Kay0k1

Pole-end winding control: the phase of zeta on the vertical line, rotated by i t and normalized, tends to one from both sides. This confines the phase to a semicircle on each sufficiently short punctured half-interval; no large-height claim.
-/

namespace OMA.S_mo_440153

theorem main :
  Filter.Tendsto (fun t : ℝ =>
      let w := (t : ℂ) * Complex.I * riemannZeta (1 + (t : ℂ) * Complex.I)
      w / (‖w‖ : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  sorry

end OMA.S_mo_440153
