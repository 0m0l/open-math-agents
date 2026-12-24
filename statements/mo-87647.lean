import Mathlib

/-!
# Connections of results in Harmonic analysis in the theory of Transcendental Numbers

Source: https://mathoverflow.net/questions/87647
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source states Pólya's result: an entire
  function of exponential type strictly less
  than `log 2` (i.e. `|f(z)| ≤ c e^{k|z|}` for
  some constants `c, k` with `k < log 2`)
  taking integer values at the nonnegative
  integers `ℤ₊` must be a polynomial. The main
  statement below is that result, with the
  existential type bound unfolded universally
  over all such `c, k`.
* Encoding: everything is genuine Mathlib
  data — `Differentiable ℂ f` for entirety, the
  norm bound with `Real.exp`, integer values as
  `f n = (m : ℂ)` for some `m : ℤ`, and the
  conclusion as an actual polynomial agreeing
  with `f` everywhere. There are no
  intended-reading fields. Degenerate check:
  `f = 0` satisfies the hypotheses and the
  conclusion with `P = 0`. Mathlib has entire
  functions and polynomials but no
  Carlson/Pólya theorem (grep-verified), so
  this is recorded as a statement only.
-/

namespace OMA.S_mo_87647

/-- Pólya's theorem: an entire function of
exponential type `< log 2` with integer values
at the nonnegative integers is a polynomial. -/
theorem main :
    ∀ (f : ℂ → ℂ) (c k : ℝ),
      Differentiable ℂ f →
      0 ≤ c →
      (∀ z : ℂ, ‖f z‖ ≤ c * Real.exp (k * ‖z‖)) →
      k < Real.log 2 →
      (∀ n : ℕ, ∃ m : ℤ, f (n : ℂ) = (m : ℂ)) →
      ∃ P : Polynomial ℂ, ∀ z : ℂ, P.eval z = f z := by
  sorry

end OMA.S_mo_87647
