import Mathlib

/-!
# OEIS A338451: the least missing positive number is unbounded

Source: https://oeis.org/A338451
Underlying sequence: https://oeis.org/A338338
Credit: @ThomasMWWalker

Internal indices start at zero: `a 0` is A338338(1). The first `n` terms
therefore have indices strictly below `n`. Values are positive integers.
The source defines A338338 by lexicographic minimality among infinite
injective sequences whose maximal prime-multiple runs all have length three.
We use that infinite-sequence definition, including both boundaries of a run.

`LeastMissing a n m` characterizes A338451(n) without a default value.
The statement includes existence of the underlying sequence, so it cannot
hold merely because no sequence satisfies the defining conditions. The
parenthetical permutation claim in the source is included explicitly.
-/

namespace OMA.S_oeis_a338451

/-- Every prime divisor occurs in a maximal run of exactly three terms. -/
def Valid (a : ℕ → ℕ+) : Prop :=
  Function.Injective a ∧
  ∀ p : ℕ, p.Prime → ∀ i : ℕ, p ∣ (a i : ℕ) →
    ∃ j : ℕ, j ≤ i ∧ i < j + 3 ∧
      (∀ k : ℕ, k < 3 → p ∣ (a (j + k) : ℕ)) ∧
      (j = 0 ∨ ¬ p ∣ (a (j - 1) : ℕ)) ∧
      ¬ p ∣ (a (j + 3) : ℕ)

/-- The lexicographically earliest infinite sequence satisfying the rule. -/
def IsA338338 (a : ℕ → ℕ+) : Prop :=
  Valid a ∧ ∀ b : ℕ → ℕ+, Valid b →
    a = b ∨ Pi.Lex (· < ·) (· < ·) a b

/-- `m` is the least positive integer absent from the first `n` terms. -/
def LeastMissing (a : ℕ → ℕ+) (n m : ℕ) : Prop :=
  IsLeast {k : ℕ | 0 < k ∧ ∀ i : ℕ, i < n → (a i : ℕ) ≠ k} m

theorem main :
    (∃ a : ℕ → ℕ+, IsA338338 a) ∧
    ∀ a : ℕ → ℕ+, IsA338338 a →
      (∀ B : ℕ, ∃ n m : ℕ, 1 ≤ n ∧ LeastMissing a n m ∧ B < m) ∧
      Function.Surjective a := by
  sorry

end OMA.S_oeis_a338451

