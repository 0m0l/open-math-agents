import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# `log x / x` has no rational iterated derivative

Source: https://mathoverflow.net/questions/268468, comment on the question by Qiaochu Yuan:
"neither `log x / x` nor `x / log x` have the property", the property of the question being:
there is a non-negative integer `n` such that the `n`-th derivative of `f` is a rational function.

Conventions: functions of a real variable on `(0, ∞)`; the `n`-th derivative is Mathlib's
`iteratedDeriv n`; "rational function" means a quotient `P(x)/Q(x)` of real polynomials with
`Q ≠ 0`, required to agree with the derivative at every `x > 0`.

Stated here: the `log x / x` half of the comment: there are no `n : ℕ` and real polynomials
`P, Q` with `Q ≠ 0` such that `iteratedDeriv n (fun x => log x / x) x = P(x)/Q(x)` for all `x > 0`.

Credit: @yhay81

Not stated here: the `x / log x` half of the comment, and the question's requests (a name and
references for the class of such functions).
-/

namespace OMA.S_mo_268468

theorem main : ¬ ∃ (n : ℕ) (P Q : Polynomial ℝ), Q ≠ 0 ∧
    ∀ x : ℝ, 0 < x →
      iteratedDeriv n (fun x => Real.log x / x) x = P.eval x / Q.eval x := by
  sorry

end OMA.S_mo_268468
