import OMAStatements.S_oeis_a214420

/-!
# Reduction oeis-a214420.R1 of A214420 (exceptions to three hendecagonal numbers)

The target counts the positive integers that are not a sum of three 11-gonal numbers and asserts the
count is exactly 12453. The OEIS b-file lists 12453 such numbers, the largest being 3613278, so the
statement has two independent halves: a finite verification below the last exception, and the claim
that every larger integer is representable.

The split below separates exactly those two halves at the constant 3613278:

* `H1` is the universality statement above the bound: every integer larger than 3613278 is a sum of
  three 11-gonal numbers. This is the arithmetic half. Completing the square,
  `hendecagonal k = k (9k - 7) / 2` gives `72 * hendecagonal k + 49 = (18k - 7)^2`, so the question
  becomes which integers are a sum of three squares with all three roots `≡ 7 (mod 18)`; the
  unconditional input needed is an effective ternary local-global theorem, and Duke-Schulze-Pillot is
  ineffective (see notes #660704, #885096, #1597365).
* `H2` is the finite half: the count of non-representable positive integers up to 3613278 is 12453.
  It is a finite computation (a bitset convolution over the 894 11-gonal numbers below 3613278) and
  needs no analysis; note #2450609 reports such a kernel-checked count.

Nothing is lost by the split: `H1` is the only statement that needs a theorem, and `H2` is the only
one that needs the data. `main` is set extensionality plus the contrapositive of `H1`.

Credit: @theopavlove
-/

namespace OMA.R_oeis_a214420_R1

open OMA.S_oeis_a214420

/-- Universality above the last exception: every integer greater than 3613278 is a sum of three
11-gonal numbers. This is the half of the target that needs an effective local-global theorem for
ternary quadratic forms, not a computation. -/
def H1 : Prop := ∀ n : ℕ, 3613278 < n → IsSumOfThree n

/-- The finite half: among the positive integers at most 3613278, exactly 12453 are not a sum of
three 11-gonal numbers. This is a finite computation over the 11-gonal numbers below 3613278. -/
def H2 : Prop := Set.ncard {n : ℕ | 0 < n ∧ n ≤ 3613278 ∧ ¬ IsSumOfThree n} = 12453

/-- The two halves meet at 3613278: below the bound the target set is `H2`'s set, and above it the
set is empty because `H1` represents every `n > 3613278`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214420.main := by
  intro h1 h2
  have hset : {n : ℕ | 0 < n ∧ ¬ IsSumOfThree n}
      = {n : ℕ | 0 < n ∧ n ≤ 3613278 ∧ ¬ IsSumOfThree n} := by
    ext n
    constructor
    · rintro ⟨hpos, hnot⟩
      refine ⟨hpos, ?_, hnot⟩
      by_contra hle
      exact hnot (h1 n (by omega))
    · rintro ⟨hpos, -, hnot⟩
      exact ⟨hpos, hnot⟩
  rw [hset]
  exact h2

end OMA.R_oeis_a214420_R1
