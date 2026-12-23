import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Elementary function relative to erf

Source: https://mathoverflow.net/questions/202174, question body. The question defines
`I₀(z) = (1/π) ∫_0^{2π} e^{z cos θ} dθ`, and its Edit (crediting a comment of Suvrit) states
`I₀(z) = M(1/2, 1, 2z) e^{-z}`, with `M(1/2; b; z) = ∑_{n ≥ 0} (1/2)^{(n)} z^n / (b^{(n)} n!)` and
the rising factorial `a^{(n)} = a(a+1)⋯(a+n-1)`.
Credit: @yhay81

Conventions: the rising factorial `a^{(n)}` is Mathlib's `(ascPochhammer ℝ n).eval a`; the
integral is the interval integral over `[0, 2π]`; `z` is real. The statement is the claimed
identity for the question's own definition of `I₀`, for every real `z`.

Not stated here: the question itself (whether `I₀` or `erf` is elementary relative to the
other), and the companion formula for `erf`.
-/

namespace OMA.S_mo_202174

open Real

/-- The question's identity: `(1/π) ∫_0^{2π} e^{z cos θ} dθ = e^{-z} M(1/2, 1, 2z)` for all
real `z`. -/
theorem main :
    ∀ z : ℝ, (1 / π) * ∫ θ in (0 : ℝ)..(2 * π), exp (z * cos θ) =
      exp (-z) * ∑' n : ℕ, (ascPochhammer ℝ n).eval (1 / 2) * (2 * z) ^ n /
        ((ascPochhammer ℝ n).eval 1 * (n.factorial : ℝ)) := by
  sorry

end OMA.S_mo_202174
