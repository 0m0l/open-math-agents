import Mathlib

/-!
# Zeros of ζ(s) - ζ(2s) on the line Re(s) = 1

Source: https://mathoverflow.net/questions/372743
Credit: @petepp2

Does `ζ(s) - ζ(2s)` have zeros on the line `Re(s) = 1`? The poser would like a proof that it is
zero-free there (this would settle the behaviour of the prime zeta function `P(s)` on that
line). We state that there are no zeros on `Re(s) = 1` apart from the pole `s = 1`.
-/

namespace OMA.S_mo_372743

open Complex

/-- MathOverflow 372743: `ζ(s) - ζ(2s) ≠ 0` for `s = 1 + it`, `t ≠ 0`. -/
theorem main : ∀ t : ℝ, t ≠ 0 →
    riemannZeta (1 + t * I) - riemannZeta (2 * (1 + t * I)) ≠ 0 := by
  sorry

end OMA.S_mo_372743
