import Mathlib

/-!
# A pattern of hitting times for a simple random walk

Source: https://mathoverflow.net/questions/319132
Credit: @xor2k

The question (MathOverflow 319132) reads:
  Let $\omega_1, \omega_2, \ldots$ be uniform iid on $\{-1,1\}$, and let
  $X_n = \sum_{i=0}^n \omega_i$ be the corresponding simple random walk. Fix some integer $N$,
  and let $h^+_N$ be the first time $X_n$ hits $N$, $h^-_N$ the hitting time of $-N$, $c^-_N$
  the hitting time of $-(N-1)$, and finally let $e^+_N$ be the hitting time of $N+1$. Let $Q$
  be the event that $h^+_N < h^-_N$ and $c^-_N < e^+_N$.
  What is $\mathbb{P}(Q)$? I don't necessarily need an exact formula, just to know how it
  behaves as $N$ grows big.

What is stated: for every integer `N >= 1`, `P(Q) = 1/(2N)`.

Reading choices:
* The walk starts at `X_0 = 0` and `X_n = ω_1 + ... + ω_n` (the post writes the sum from
  `i = 0`, but the steps are indexed from 1; the empty sum at time 0 is read as `X_0 = 0`).
  Hitting times are first times `n >= 0`, and an unvisited level has hitting time infinity,
  so `h < h'` means that the first level is visited and visited strictly earlier.
* `N` ranges over the integers `N >= 1`. For `N <= 0` the levels degenerate (for `N = 0`
  the event is empty); these cases are not what the question is about. For `N = 1` the
  level `-(N-1) = 0` is hit at time 0; the formula still holds there.
* Probability model, finite-horizon form: the steps are encoded by Booleans (`true` is `+1`),
  and `P(Q)` is taken as the limit as `T -> infinity` of the uniform probability on
  `{-1,1}^T` of the event `Q_T` that `Q` is already witnessed by the first `T` steps (both
  levels `N` and `-(N-1)` are visited within time `T`, the first before `-N`, the second
  before `N+1`). Since `Q` is the increasing union of the `Q_T` (each `Q_T` depends only on
  the first `T` steps), this limit is `P(Q)` by continuity of the product measure from below.
* `h^+_N < h^-_N` is written as: some time `a` has `X_a = N` and `X_m <> -N` for all
  `m <= a`; this is equivalent to the comparison of first hitting times. Likewise for
  `c^-_N < e^+_N`.
* The question asks for the value or the growth; the exact value `1/(2N)` is stated.

Numeric check: an exact dynamic program for `P(Q_T)` with `T = 4000` agrees with `1/(2N)` to
within `1e-9` for `N = 1, ..., 6`; the program was cross-checked against brute force over
all `w` of this definition for `N = 1, 2, 3` and `T <= 12`.

Disclosure: the (unaccepted) answer 319144 on the page derives `P(Q) = 1/(2N)` by the strong
Markov property and gambler's ruin. The dump of the page ends April 2024; later answers were
not available.
-/

namespace OMA.S_mo_319132

open Filter Topology

/-- The step encoded by a Boolean: `true` is `+1`, `false` is `-1`. -/
def stp (b : Bool) : ℤ := if b then 1 else -1

/-- The walk after `n` of the steps `w 0, w 1, ...` (steps beyond the horizon are not used). -/
def X {T : ℕ} (w : Fin T → Bool) (n : ℕ) : ℤ :=
  ∑ i : Fin T, if (i : ℕ) < n then stp (w i) else 0

/-- The event `Q`, witnessed within the horizon `T`: `N` is hit (at a time `a <= T`) before
`-N`, and `-(N-1)` is hit (at a time `c <= T`) before `N+1`. -/
def Q (N : ℤ) {T : ℕ} (w : Fin T → Bool) : Prop :=
  (∃ a ≤ T, X w a = N ∧ ∀ m ≤ a, X w m ≠ -N) ∧
    (∃ c ≤ T, X w c = -(N - 1) ∧ ∀ m ≤ c, X w m ≠ N + 1)

open Classical in
/-- Uniform probability of `Q` on `{-1,1}^T`. -/
noncomputable def prob (N : ℤ) (T : ℕ) : ℝ :=
  ((Finset.univ.filter (fun w : Fin T → Bool => Q N w)).card : ℝ) / 2 ^ T

theorem main : ∀ N : ℤ, 1 ≤ N → Tendsto (fun T => prob N T) atTop (𝓝 (1 / (2 * N))) := by
  sorry

end OMA.S_mo_319132
