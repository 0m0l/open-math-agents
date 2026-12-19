import Mathlib

/-!
# Transcendence of the $p$-adic number $\sum_{n\ge0}a^{2^n}$

Source: https://mathoverflow.net/questions/258314
Credit: @lightsmite

Question (joaopa, MathOverflow 258314, 2017), quoted from the current version of the post:
"Let `p` a prime number and `a ∈ \overline{ℚ} ⊂ ℂ_p` be an algebraic `p`-adic number such that
`|a|_p < 1`. Is the number `s_a = ∑_{n≥0} a^{2^n}` transcendental over `ℚ`?"
The complex analogue is known (Duverney; Nishioka, *Mahler functions and transcendence*). The
question has no answers on MathOverflow.

Formalization notes:
* `main` states the affirmative alternative (every such `s_a` is transcendental); no
  `answer(...)` is used.
* `ℂ_p` is Mathlib's `ℂ_[p]` (completion of an algebraic closure of `ℚ_[p]`), and its norm is
  the `p`-adic absolute value `|·|_p`. The condition `a ∈ \overline{ℚ} ⊂ ℂ_p` is written
  `IsAlgebraic ℚ a` for `a : ℂ_[p]`: the elements of `ℂ_p` algebraic over `ℚ` are exactly the
  embedded copy of `\overline{ℚ}`.
* `a = 0` is excluded (`0 < ‖a‖`): for `a = 0` the sum is `0`, which is algebraic, so the
  question is only meaningful for `a ≠ 0`; this is the standard reading of the post.
* The sum `∑_{n≥0} a^{2^n}` is `∑' n : ℕ, a ^ 2 ^ n`. Since `ℂ_p` is complete and
  non-archimedean and `‖a ^ 2 ^ n‖ = ‖a‖ ^ 2 ^ n → 0`, the series is summable, so `tsum` is its
  genuine sum.
* A comment of the author ("I meant `a ∈ ℚ`. I edit my post.") refers to an earlier version;
  we follow the edited text, which asks it for every algebraic `a`. The case `a ∈ ℚ` is a
  special case of the statement.
-/

namespace OMA.S_mo_258314

theorem main : ∀ (p : ℕ) [Fact p.Prime] (a : ℂ_[p]), IsAlgebraic ℚ a → 0 < ‖a‖ → ‖a‖ < 1 →
    Transcendental ℚ (∑' n : ℕ, a ^ 2 ^ n) := by
  sorry

end OMA.S_mo_258314
