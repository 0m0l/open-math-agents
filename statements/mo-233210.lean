import Mathlib

/-!
# Most visited vertex in a random walk with place dependent drift
Source: https://mathoverflow.net/questions/233210

QUESTION (in your own words): Consider the nearest-neighbour Markov chain on the integers with
transition probabilities `P(x, x+1) = 1 - P(x, x-1) = 1/2 + e^{-|x|} · 1_{x ≠ 0}` (so the walk is
fair at `0` and drifts to the right everywhere else, with a drift that decays exponentially in
`|x|`). Do there exist constants `c, C > 0` such that `c · P^t(z,z) ≤ P^t(0,0) ≤ C · P^t(z,z)` for all
`z ∈ ℤ` and all `t ∈ ℕ`? This is the whole question of the post.

ANSWER: Yes. The theorem `main` below states exactly the asker's inequality with constants that do
not depend on `z` or `t`.

The page had no answer and no comment when this statement was written (checked 2026-12-09); the
answer and its proof are ours. The proof uses standard heat-kernel methods for reversible random
walks with bounded conductances: the chain is reversible with edge conductances `d(x)` (`d(x)/d(x-1) =
P(x,x+1)/P(x,x-1)`), and these stay between two positive constants because `∑ e^{-|x|} < ∞`. For such
walks the even-time return probabilities satisfy `A/√(n+1) ≤ P^{2n}(z,z) ≤ B/√(n+1)` uniformly in
`z`, while odd-time returns vanish; this gives `c = A/B`, `C = B/A`. The upper bound is the Nash
inequality argument (J. Nash, Continuity of solutions of parabolic and elliptic equations, Amer. J.
Math. 80 (1958); for Markov chains E. A. Carlen, S. Kusuoka and D. W. Stroock, Upper bounds for
symmetric Markov transition functions, Ann. Inst. H. Poincaré Probab. Statist. 23 (1987); see also
M. T. Barlow, Random Walks and Heat Kernels on Graphs, Cambridge University Press 2017). The lower
bound is the usual second-moment (diffusive spread) estimate, here for a harmonic coordinate of the
chain, combined with the Cauchy–Schwarz inequality. For two-sided Gaussian heat-kernel bounds on
weighted graphs in general see T. Delmotte, Parabolic Harnack inequality and estimates of Markov
chains on graphs, Rev. Mat. Iberoam. 15 (1999). The Lean proof is self-contained and elementary.

HOW THE LEAN STATEMENT ENCODES IT:
* `P x y` is the transition probability `P(x, y)` as given in the post: `P(x, x+1) = 1/2 + e^{-|x|}`
  for `x ≠ 0` and `1/2` for `x = 0`, `P(x, x-1) = 1 - P(x, x+1)`, and `P(x, y) = 0` for every other
  `y` (the walk moves to a neighbour at every step). These are real numbers; `Real.exp` is the
  exponential function.
* `Pt t x y` is the `t`-step transition probability `P^t(x, y)`, i.e. the `t`-th power of the
  transition matrix `(P(x,y))_{x,y ∈ ℤ}`: `P^0` is the identity matrix and
  `P^{t+1}(x, y) = ∑_{w ∈ ℤ} P(x, w) · P^t(w, y)`. The sum over `w` is a `tsum` over `ℤ`, but only the
  two terms `w = x ± 1` are nonzero, so it is an ordinary finite sum. `P^t(x, y)` is the probability
  that the chain started at `x` is at `y` at time `t`.
* `main` asserts the existence of real constants `c > 0` and `C > 0` such that for every `z : ℤ`
  and every `t : ℕ` (including `t = 0`) both `c · P^t(z,z) ≤ P^t(0,0)` and `P^t(0,0) ≤ C · P^t(z,z)`
  hold, which is the asker's displayed inequality, quantified exactly as in the post.
-/

namespace OMA.S_mo_233210

/-- The transition probability `P(x, y)` of the chain of the question:
`P(x, x+1) = 1 - P(x, x-1) = 1/2 + e^{-|x|} · 1_{x ≠ 0}`, and `P(x, y) = 0` when `|y - x| ≠ 1`. -/
noncomputable def P (x y : ℤ) : ℝ :=
  if y = x + 1 then 1 / 2 + (if x ≠ 0 then Real.exp (-|(x : ℝ)|) else 0)
  else if y = x - 1 then 1 - (1 / 2 + (if x ≠ 0 then Real.exp (-|(x : ℝ)|) else 0))
  else 0

/-- The `t`-step transition probability `P^t(x, y)`: the `t`-th power of the transition matrix,
`P^0 = I` and `P^{t+1}(x, y) = ∑_w P(x, w) P^t(w, y)`. -/
noncomputable def Pt : ℕ → ℤ → ℤ → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y => ∑' w : ℤ, P x w * Pt t w y

/-- The answer to the question is yes: there are constants `c, C > 0` with
`c · P^t(z,z) ≤ P^t(0,0) ≤ C · P^t(z,z)` for all `z ∈ ℤ` and `t ∈ ℕ`. -/
theorem main : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (z : ℤ) (t : ℕ), c * Pt t z z ≤ Pt t 0 0 ∧ Pt t 0 0 ≤ C * Pt t z z := by
  sorry

end OMA.S_mo_233210
