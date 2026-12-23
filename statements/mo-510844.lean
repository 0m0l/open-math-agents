import Mathlib

/-!
# Irrationality of the log-sine integral associated with π ζ(3)

Pierre-Aubry Simon asks whether the integral below is irrational. The source
identifies it with (3/16) π ζ(3), so its irrationality is equivalent to the
irrationality of the product in the question's title.

Source: https://mathoverflow.net/questions/510844
Credit: @rautej1
-/

namespace OMA.S_mo_510844

/-- The log-sine integral on the real interval from 0 to π/2 is irrational. -/
theorem main :
    Irrational (∫ θ : ℝ in 0..(Real.pi / 2), θ ^ 2 * Real.log (2 * Real.sin θ)) := by
  sorry

end OMA.S_mo_510844
