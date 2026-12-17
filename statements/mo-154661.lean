import Mathlib

/-!
# The simple zero conjecture for the Riemann zeta function

Source: https://mathoverflow.net/questions/154661
Credit: @hermes

The simple zero conjecture says that all zeros of the Riemann zeta function are simple.
The question supposes that it fails: there is `s` with `ζ s = 0` and `ζ' s = 0` (so `s` is at
least a double zero), and asks whether a double zero of `ζ` (one with `ζ'' s ≠ 0`) can have
vanishing third derivative:

  If `s` is a double zero of `ζ` (i.e. the second derivative isn't zero), is it true that the
  third derivative at `s` also isn't zero?

Formalization notes:
* `deriv riemannZeta` is the derivative of `ζ` as a function `ℂ → ℂ`, and the iterated
  derivatives are iterated applications of `deriv`. Away from the pole at `1` these are the
  ordinary complex derivatives of `ζ`; the point `1` cannot satisfy the hypotheses, since the
  junk value of `deriv` at a point of non-differentiability is `0` and hence `ζ'' 1 = 0`.
* A double zero of `ζ` at `s` means `ζ s = 0`, `ζ' s = 0` and `ζ'' s ≠ 0`, exactly the three
  hypotheses of `main`.
-/

namespace OMA.S_mo_154661

/-- If `s` is a double zero of the Riemann zeta function, then the third derivative of `ζ` at
`s` does not vanish. -/
theorem main :
    ∀ s : ℂ, riemannZeta s = 0 → deriv riemannZeta s = 0 →
      deriv (deriv riemannZeta) s ≠ 0 → deriv (deriv (deriv riemannZeta)) s ≠ 0 := by
  sorry

end OMA.S_mo_154661
