import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Escape criterion for degree-d Multibrot maps z ↦ z^d + t

Source: https://mathoverflow.net/questions/12272 (question body).

The question discusses McMullen's universality of the degree-`d` Mandelbrot (Multibrot) sets
`M_d` (`d ≥ 2`), defined via the family of maps `f_t(z) = z ^ d + t` on `ℂ`.
We formalize the standard escape criterion for `f_t`:
1. If `max 2 ‖t‖ < ‖z‖`, then `‖f_t^[n] z‖ → ∞` (`Filter.atTop`) as `n → ∞`.
2. In particular, if `2 < ‖t‖`, then the orbit of `0` escapes (`‖f_t^[n] 0‖ → ∞`), so every
   parameter `t` with bounded critical orbit lies in the closed disk `‖t‖ ≤ 2`.

Conventions: `f_t^[n]` is `Function.iterate (fun w : ℂ => w ^ d + t) n`, and divergence to
infinity is `Filter.Tendsto ... Filter.atTop Filter.atTop`.

Credit: @yhay81

Not stated here: Julia set connectedness, the bifurcation locus `∂ M_d`, quasi-conformal copies,
and the category of bifurcations.
-/

namespace OMA.S_mo_12272

theorem main :
    ∀ (d : ℕ), 2 ≤ d → ∀ (t : ℂ),
      (∀ z : ℂ, max 2 ‖t‖ < ‖z‖ →
        Filter.Tendsto (fun n : ℕ => ‖(fun w : ℂ => w ^ d + t)^[n] z‖)
          Filter.atTop Filter.atTop) ∧
      (2 < ‖t‖ →
        Filter.Tendsto (fun n : ℕ => ‖(fun w : ℂ => w ^ d + t)^[n] 0‖)
          Filter.atTop Filter.atTop) := by
  sorry

end OMA.S_mo_12272
