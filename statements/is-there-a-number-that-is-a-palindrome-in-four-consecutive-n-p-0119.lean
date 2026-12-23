import Mathlib

/-!
# Palindromes in four consecutive number bases

Source: https://repozitorij.unios.hr/object/mathos:487/FILE0 (Matej Veselovac, On Consecutive
Palindromes, thesis, 2020: the open question in its abstract, whether a number can be palindromic
in more than three consecutive number bases, in the wording of its Left to Solve entry); also
asked by the same author at https://math.stackexchange.com/q/2234587 (the question) and
https://mathoverflow.net/q/268590 (the question)

Do there exist integers n ≥ 1 and b ≥ 2 such that n is a palindrome, with at least two digits,
in each of the four consecutive number bases b, b + 1, b + 2 and b + 3? Here n is a palindrome
in base b when its base-b representation reads the same from left to right and from right to
left; one-digit representations are trivial palindromes and are not counted. For example
178 = 454_6 = 343_7 = 262_8 is a palindrome in the three consecutive bases 6, 7, 8, and there are
infinitely many numbers that are palindromes in three consecutive bases. The conjecture is that
four consecutive bases are impossible: a positive answer is an explicit pair (n, b), a negative
answer is a proof that no such pair exists.

Conventions:
- `main` states the conjectured negative answer: no such pair (n, b) exists.
- n and b range over ℕ with 1 ≤ n and 2 ≤ b, as in the source (both are positive integers, so
  nothing is lost by working in ℕ).
- The base-b digits of n are Mathlib's `Nat.digits b n`: least significant digit first, no
  leading zeros, which for b ≥ 2 is the usual base-b representation.
- n has at least two digits in base b when this list has length at least 2, and it is a
  palindrome in base b when the list equals its reverse (as in the merged statement
  oeis-a323742; this is equivalent to Mathlib's `List.Palindrome`).
- The four consecutive bases are b + i for i = 0, 1, 2, 3. The number of digits of n may differ
  between the four bases; only at least two digits in each base is required.
- The thesis and the MathOverflow question ask about more than three consecutive bases. This is
  the same as four: a number palindromic in five or more consecutive bases is palindromic in the
  first four of them.

Not stated here: the thesis's study of two and three consecutive bases, and the side questions
and partial results quoted on the Math StackExchange page (numbers palindromic in bases b, b + 3
and one of b + 1, b + 2; the lower bounds obtained by computation); only the four-base question
is stated.

Credit: @cenyejinxi
-/

namespace OMA.S_is_there_a_number_that_is_a_palindrome_in_four_consecutive_n_p_0119

/-- `n` is a palindrome with at least two digits in base `b`: its base-`b` digit list
`Nat.digits b n` has length at least 2 and equals its reverse. -/
def IsNontrivialPalindrome (b n : ℕ) : Prop :=
  2 ≤ (Nat.digits b n).length ∧ (Nat.digits b n).reverse = Nat.digits b n

/-- No integer `n ≥ 1` is a palindrome with at least two digits in each of four consecutive
bases `b, b + 1, b + 2, b + 3` with `b ≥ 2`. -/
theorem main : ¬ ∃ n b : ℕ, 1 ≤ n ∧ 2 ≤ b ∧ ∀ i < 4, IsNontrivialPalindrome (b + i) n := by
  sorry

end OMA.S_is_there_a_number_that_is_a_palindrome_in_four_consecutive_n_p_0119
