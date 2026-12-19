import Mathlib

/-!
# The averaging operator `A f (x) = ∑ aₙ f(x+n) + ∑ aₙ f(x-n)` is bounded on `L²` when `(aₙ) ∈ ℓ¹`

Source: https://mathoverflow.net/questions/471145, question body: for real `a_n` (`n ≥ 1`) and
`(Af)(x) = ∑_{n≥1} a_n f(x+n) + ∑_{n≥1} a_n f(x-n)`, "If `{a_n}` is in `L^1`, this is a bounded
`L^2 → L^2` operator."
Credit: @yhay81

Formalization: `L²(ℝ)` is `MeasureTheory.Lp ℝ 2 volume`. The translate `x ↦ f(x + c)` of an `L²`
class is `Lp.compMeasurePreserving (· + c)` (translation preserves Lebesgue measure), and similarly
`x ↦ f(x - c)`. `term a f n` is the `(n+1)`-st summand `a_{n+1} (f(· + (n+1)) + f(· - (n+1)))` of
`A f` (the sequence `a` is indexed so that `a (n+1)` is `a_{n+1}`; `a 0` is not used).

`main`: if `∑ |a_n| < ∞`, then for every `f ∈ L²(ℝ)` the series defining `A f` converges in `L²`
and `‖A f‖₂ ≤ 2 (∑ |a_n|) ‖f‖₂`; so `A` is a bounded operator on `L²(ℝ)` with norm at most
`2 ∑ |a_n|`.

Not stated: the question's other remark (unboundedness when `(a_n) ∉ ℓ²`) and its main question
(when `A` is closed, or has closed kernel).
-/

namespace OMA.S_mo_471145

open MeasureTheory

/-- The summand `a_{n+1} (f(· + (n+1)) + f(· - (n+1)))` of `A f`, in `L²(ℝ)`. -/
noncomputable def term (a : ℕ → ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) (n : ℕ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  a (n + 1) • (Lp.compMeasurePreserving (fun x : ℝ => x + ((n : ℝ) + 1))
      (measurePreserving_add_right volume ((n : ℝ) + 1)) f +
    Lp.compMeasurePreserving (fun x : ℝ => x - ((n : ℝ) + 1))
      (measurePreserving_sub_right volume ((n : ℝ) + 1)) f)

/-- If `(a_n)_{n ≥ 1}` is absolutely summable, the series `A f = ∑ term a f n` converges in
`L²(ℝ)` and `‖A f‖ ≤ 2 (∑ |a_n|) ‖f‖`. -/
theorem main : ∀ (a : ℕ → ℝ), Summable (fun n : ℕ => |a (n + 1)|) →
    ∀ f : Lp ℝ 2 (volume : Measure ℝ),
      Summable (term a f) ∧ ‖∑' n, term a f n‖ ≤ 2 * (∑' n, |a (n + 1)|) * ‖f‖ := by
  sorry

end OMA.S_mo_471145
