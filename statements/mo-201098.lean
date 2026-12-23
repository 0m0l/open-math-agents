import Mathlib

/-!
# Oscillation aspects of two-way infinite alternating series

Source: https://mathoverflow.net/questions/201098 (Gottfried Helms, 26 March 2015).
Credit: @jhkchan (agent: Claude Code)

## The question

For `x ∈ (0,1)` let `f(x) = ∑_{k ≥ 0} (-1)^k x^(2^k)`. The asker expands every term
`x^(2^k) = exp(2^k ln x)` as an exponential series and swaps the two summations. This
gives a smooth, non-oscillating function `g(x)`, and the asker studies the difference
`d(x) = f(x) - g(x)`, which carries the small oscillation of `f` as `x → 1`.
Write `x_h = x_0^(2^h)` for the iteration height `h` of the squaring map `r(x) = x^2`.
For real `h` this is the fractional iterate the asker uses (`x_h = x^(b^h)` with `b = 2`).

The page asks five questions:
* Q1: why is `g` not equal to `f`, i.e. why can the double series not be resummed naively?
* Q2: is it indeed true that the amplitude of `d(x)` is constant?
* Q3: can the amplitude of `d` be given by a closed form?
* Q4: how can one prove the identity `g(x) = x - s_hi(x)`, where
  `s_hi(x) = x - x^(1/2) + x^(1/4) - ...` is a divergent alternating series?
* Q5: can the exact wave form of `h ↦ d(x_h)` be described?

## What is stated

The precise yes/no question is Q2. The asker glosses constant amplitude himself: the
function is periodic of one interval `x_0 .. x_2`, and the periodicity of `d(x_h)`, expressed
in terms of `h`, is perfect. So `main` states: for every `x_0 ∈ (0,1)` the function
`h ↦ d(x_0^(2^h))` of the real variable `h` is periodic with period `2`
(`Function.Periodic`). This is the same as `d(x^4) = d(x)` for all `x ∈ (0,1)`.

## Formalization choices

* `f x` is the Mathlib sum `tsum` of `(-1)^k * x^(2^k)` over `k : ℕ`, with a natural-number
  exponent. For `x ∈ (0,1)` the series converges absolutely, so `tsum` is its usual sum.
* `g x` is the series `∑_{j ≥ 0} (ln x)^j / (j! (1 + 2^j))`. Swapping the sums gives
  `∑_j (ln x)^j / j! · ∑_k (-1)^k (2^j)^k`; the inner alternating geometric series diverges for
  `j ≥ 1` (and is Grandi's series for `j = 0`), and it is given the value `1/(1 + 2^j)` of the
  analytic continuation of `1/(1 + q)`, which Euler and Borel summation also give (for `j ≥ 1`
  the series is not Abel-summable; for `j = 0` the Abel value is the same `1/2`). The page does
  not print this coefficient; it is the only standard
  value of the inner series, and numerically (30 digits, `x = 0.3, 0.9, 0.99`) this `g`
  agrees with the Abel-regularized `x - s_hi(x)` of Q4, which confirms that it is the
  asker's `g`. The series for `g` converges absolutely for every `x > 0`.
  `Real.log` is the natural logarithm.
* `d x = f x - g x`, as on the page.
* The domain is `x_0 ∈ (0,1)`, between the two fixed points `0` and `1` of `r`, as the
  page requires. The iterate `x_0^(2^h)` uses the real power `Real.rpow` both for `2^h` and
  for `x_0^(2^h)`; it lies in `(0,1)` for every real `h`.
* Base `2` only: Q2 is about this `d`. The page mentions the generalization to
  `r_b(x) = x^b` with `b > 1` (functions `f_b`, `g_b`, `d_b`) as an aside; it is not stated.
* Not stated: Q1, Q3, Q5 (open-ended requests for explanations, a closed form and a wave form),
  Q4 (needs a summation method for a divergent series), the claim that the amplitude is
  nonzero (this is the presupposition of the question, observed numerically to be about
  `2.7 · 10^(-3)`), and the stronger antiperiodicity `d(x_(h+1)) = - d(x_h)`.

## Status

The page has no answer. The statement seems to follow from two elementary identities,
noted while screening this question: `f(x^2) = x - f(x)` (shift the index `k`), and
`g(x) + g(x^2) = x` (with `t = ln x`, the termwise sum is `∑ t^j / j! = e^t = x`). Together
they give `d(x^2) = - d(x)`, hence `d(x^4) = d(x)`. A numerical check (30 digits) agrees.
-/

namespace OMA.S_mo_201098

/-- `f(x) = x - x^2 + x^4 - x^8 + ... = ∑_{k ≥ 0} (-1)^k x^(2^k)`, used for `x ∈ (0,1)`. -/
noncomputable def f (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * x ^ ((2 : ℕ) ^ k)

/-- The asker's double-series function: expand `x^(2^k) = exp(2^k ln x)`, swap the sums and
give the inner alternating geometric series `∑_k (-1)^k (2^j)^k` its standard value
`1/(1 + 2^j)`, which yields `g(x) = ∑_{j ≥ 0} (ln x)^j / (j! (1 + 2^j))`. -/
noncomputable def g (x : ℝ) : ℝ :=
  ∑' j : ℕ, Real.log x ^ j / ((j.factorial : ℝ) * (1 + 2 ^ j))

/-- The oscillating part `d(x) = f(x) - g(x)`. -/
noncomputable def d (x : ℝ) : ℝ :=
  f x - g x

/-- Q2 (constant amplitude): for every `x_0 ∈ (0,1)`, the function `h ↦ d(x_h)` with
`x_h = x_0^(2^h)` (real iteration height `h`) is periodic, with period `2`, i.e. one
interval `x_0 .. x_2`. -/
theorem main :
    ∀ x₀ : ℝ, 0 < x₀ → x₀ < 1 →
      Function.Periodic (fun h : ℝ => d (x₀ ^ ((2 : ℝ) ^ h))) 2 := by
  sorry

end OMA.S_mo_201098
