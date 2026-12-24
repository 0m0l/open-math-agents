import Mathlib

/-!
# The witness-descent conjecture for ±1 walks (Recamán's sequence)

Source: https://arxiv.org/abs/2612.03291 (C. Chardine, Recamán's sequence at high altitude, v1:
Conjecture 7.3, Witness–descent, with Definition 3.1 and the opening paragraph of Section 7;
Problem 9.1 asks to prove or refute it)

A walk is a function `u : ℤ≥0 → ℤ` with `u_{t+1} = u_t ± 1`; step `t` goes from `u_t` to `u_{t+1}`.
A word is a finite string of signs `+` and `-`, identified with the walk from `0` that it describes.
In a walk `u`, a time `s < t` witnesses step `t` if `u_t = u_s + 1` and
`∑_{s ≤ i < t} (u_i - u_s) = -1` (Definition 3.1). Let `u` be any walk. Among its first `N` steps,
let `W` be the number of up-steps that have a witness, and `D` the number of down-steps (Section 7).

Conjecture 7.3 (Witness–descent). For every walk and every `N`, `W ≤ D`. In every word, the
witnessed up-steps are at most as many as the down-steps.

For context, the paper proves `W ≤ 2D` (Proposition 7.2), reports (measured) that the conjecture
holds for all words of length at most 30, and shows that it would give `a(N) = o(N^2)` for
Recamán's sequence A005132 (Corollary 7.4).

Conventions:
- Times are natural numbers (`ℕ` includes `0`, matching `ℤ≥0`). A walk is any `u : ℕ → ℤ` with
  `u (t + 1) = u t + 1 ∨ u (t + 1) = u t - 1` for every `t` (`IsWalk`); its start `u 0` is an
  arbitrary integer, as in the source's definition of a walk. The second sentence of the
  conjecture (words, that is walks from `0`) is the case `u 0 = 0`; the witness condition only
  involves height differences, so the two sentences are equivalent.
- Step `t` goes from `u t` to `u (t + 1)`: an up-step if `u (t + 1) = u t + 1`, a down-step if
  `u (t + 1) = u t - 1`. The first `N` steps are the steps `t ∈ Finset.range N`, that is
  `t = 0, …, N - 1`; every `N : ℕ` is allowed (for `N = 0` both counts are `0`).
- A witness of step `t` is a time `s : ℕ` with `s < t` (any earlier time, back to time `0`),
  `u t = u s + 1` and `∑ i ∈ Finset.Ico s t, (u i - u s) = -1`, where `Finset.Ico s t` is the set
  of `i` with `s ≤ i < t`. Heights and sums are integers, so no truncated subtraction occurs.
- `W u N` and `D u N` are the cardinalities of the corresponding filters of `Finset.range N`, and
  the inequality is the non-strict `≤` of the source. These match the author's own Lean
  definitions `Wit`, `W` and `D` (files `lean/Recaman/Game.lean` and `lean/Recaman/Dial.lean` of
  https://github.com/eyusd/recaman-growth, cited in Appendix A), where the conjecture is `Dial 1`.
- Polarity: the source conjectures `W ≤ D` and Problem 9.1 asks to prove or refute it; `main`
  states the conjecture itself (a refutation would be a single finite word with `W > D`).

Not stated here: the consequences for Recamán's sequence (Corollary 7.4) and the other problems
of Section 9.

Credit: @cenyejinxi
-/

namespace OMA.S_recaman_witness_descent

/-- A walk: `u (t + 1) = u t + 1` or `u (t + 1) = u t - 1` at every time `t`. -/
def IsWalk (u : ℕ → ℤ) : Prop :=
  ∀ t : ℕ, u (t + 1) = u t + 1 ∨ u (t + 1) = u t - 1

/-- The condition of Definition 3.1 on times `s` and `t`: `u t = u s + 1` and
`∑_{s ≤ i < t} (u i - u s) = -1`. A time `s < t` satisfying it witnesses step `t`. -/
abbrev WitnessCond (u : ℕ → ℤ) (s t : ℕ) : Prop :=
  u t = u s + 1 ∧ ∑ i ∈ Finset.Ico s t, (u i - u s) = -1

/-- Step `t` (from `u t` to `u (t + 1)`) has a witness: some time `s < t` witnesses it. -/
abbrev HasWitness (u : ℕ → ℤ) (t : ℕ) : Prop :=
  ∃ s < t, WitnessCond u s t

/-- `W u N`: the number of up-steps among the first `N` steps (`t < N`) that have a witness. -/
def W (u : ℕ → ℤ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun t => u (t + 1) = u t + 1 ∧ HasWitness u t).card

/-- `D u N`: the number of down-steps among the first `N` steps (`t < N`). -/
def D (u : ℕ → ℤ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun t => u (t + 1) = u t - 1).card

/-- Conjecture 7.3 (Witness–descent): for every walk `u` and every `N`, `W ≤ D`. -/
theorem main : ∀ u : ℕ → ℤ, IsWalk u → ∀ N : ℕ, W u N ≤ D u N := by
  sorry

end OMA.S_recaman_witness_descent
