import Mathlib

/-!
Source: https://mathoverflow.net/questions/352685
Credit: @Kay0k1

Four-sample alternating signal: normalized DFT (order one of fractional Fourier) has zero Shannon entropy, strictly below orthonormal Haar. Energies are normalized by total signal energy; no universal dominance.
-/

namespace OMA.S_mo_352685

theorem main :
  ∀ a : ℝ, a ≠ 0 →
    let x := a; let y := -a; let z := a; let w := -a
    let E := x^2+y^2+z^2+w^2
    let H := fun p : ℝ => -p * Real.log p
    H ((x+y+z+w)^2/(4*E)) + 2*H (((x-z)^2+(y-w)^2)/(4*E)) + H ((x-y+z-w)^2/(4*E)) <
    H ((x+y+z+w)^2/(4*E)) + H ((x+y-z-w)^2/(4*E)) + H ((x-y)^2/(2*E)) + H ((z-w)^2/(2*E)) := by
  sorry

end OMA.S_mo_352685
