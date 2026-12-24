import Mathlib

/-!
# How little repetition is possible in a palindrome-rich word on five letters?

Source: https://arxiv.org/abs/2611.13676
Credit: @nlhoahiep

Question, as the problem states it: "An infinite word is rich if each of its finite blocks of length
n contains n different nonempty palindromes, the largest possible number. The exponent of a block
is its length divided by its smallest period. Consider infinite rich words on five letters and the
supremum of the exponents of their blocks. Is the smallest possible value (infimum) equal to
1 + 1/(3 - x) = 2.0592854..., where x is the root between 2 and 3 of x⁵ - 2x⁴ - 1?"

Conventions:
* An infinite word on five letters is `x : ℕ → Fin 5`; `block x i m` is its block of length `m` at
  position `i`. A block `w` of length `m` is rich when its distinct nonempty palindromic factors
  (factors `u ≠ []` with `u.reverse = u`, factors being the prefixes of suffixes) number `m`.
* The exponent `L / p_min` of a block is the largest `L / p` over its periods `p ≥ 1`, so the
  supremum of the exponents of the blocks of `x` is `critExp x`, the supremum of `L / p` over
  blocks and periods, taken in `EReal` (it may be infinite). The infimum over rich words is also
  taken in `EReal`.
* `x⁵ − 2x⁴ − 1` has exactly one root in `(2, 3)` (it is increasing there, negative at `2`,
  positive at `3`); `main` is stated for that root.

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_rich_words_threshold_five

/-- `p` is a period of the factor of length `L` of `x` at position `i`. -/
def HasPeriod {α : Type*} (x : ℕ → α) (i L p : ℕ) : Prop :=
  1 ≤ p ∧ ∀ j, j + p < L → x (i + j) = x (i + j + p)

/-- The block of length `m` of `x` at position `i`. -/
def block (x : ℕ → Fin 5) (i m : ℕ) : List (Fin 5) := List.ofFn fun k : Fin m => x (i + k)

/-- The number of distinct nonempty palindromic factors of `w`. -/
def palCount (w : List (Fin 5)) : ℕ :=
  ((w.tails.flatMap List.inits).filter fun u => u ≠ [] ∧ u.reverse = u).toFinset.card

/-- `x` is rich: every block of length `m` has `m` distinct nonempty palindromic factors. -/
def IsRich (x : ℕ → Fin 5) : Prop :=
  ∀ i m, palCount (block x i m) = m

/-- The supremum of the exponents of the blocks of `x`. -/
noncomputable def critExp (x : ℕ → Fin 5) : EReal :=
  ⨆ (i : ℕ) (L : ℕ) (p : ℕ) (_ : 1 ≤ L ∧ HasPeriod x i L p), (((L : ℝ) / p : ℝ) : EReal)

/-- The least possible critical exponent of a rich word on five letters is `1 + 1/(3 − r)`. -/
theorem main : ∀ r : ℝ, 2 < r → r < 3 → r ^ 5 - 2 * r ^ 4 - 1 = 0 →
    (⨅ (x : ℕ → Fin 5) (_ : IsRich x), critExp x) = ((1 + 1 / (3 - r) : ℝ) : EReal) := by
  sorry

end OMA.S_rich_words_threshold_five
