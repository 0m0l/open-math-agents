import Mathlib

/-!
# The sawtooth wave is periodic and bounded by one half

Source: https://mathoverflow.net/questions/107779
Credit: @vince-gonzalez

The post asks what other oscillating series represent the greatest integer function, and in
particular whether it can be written as a Fourier-Bessel series.

Formalized here are the two properties of the sawtooth `p x = x - ⌊x⌋ - 1/2` that any such
representation has to reproduce: it is periodic with period one, and it is bounded in absolute
value by one half. Every series the post discusses, the known sine series and the Fourier-Bessel
series it asks for, is a series for this function, so these are the constraints the target places
on one.

NOT captured: the Fourier sine series itself, Bessel functions, Fourier-Bessel expansions, the
convergence of any such series off the integers, and the series acceleration the post is after.
-/

namespace OMA.S_mo_107779

theorem main : Function.Periodic (fun x : ℝ => Int.fract x - 1 / 2) 1 ∧
    ∀ x : ℝ, |Int.fract x - 1 / 2| ≤ 1 / 2 := by
  sorry

end OMA.S_mo_107779
