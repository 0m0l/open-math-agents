import Mathlib

/-!
# A277338: Reverse and Add! sequence starting with 295.

Source: https://oeis.org/A277338
Credit: @moopmopper

Comment in the entry: 295 is conjectured to be the second smallest initial term which does not
lead to a palindrome. Also, 196 is possibly the smallest initial term which does not lead to a
palindrome.

Conventions:
* Reverse and Add! step (base 10): n -> n + reverse(n), where reverse(n) reads the decimal digits
  of n backwards (`Nat.ofDigits 10 (Nat.digits 10 n).reverse`). A palindrome is a number whose
  decimal digit list equals its reverse.
* An initial term n >= 1 leads to a palindrome if some iterate step^[k](n) with k >= 1 is a
  palindrome (at least one step is applied, as in A023108, so an initial palindrome does not
  count by itself). `NoPal n` says n >= 1 does not lead to a palindrome.
* The second smallest initial term which does not lead to a palindrome is `Nat.nth NoPal 1`
  (0-indexed); `Nat.nth NoPal 1 = 295` says 295 does not lead to a palindrome and exactly one
  smaller positive integer does not. (A direct computation shows that every n < 295 other than
  196 reaches a palindrome, so this is the claim that both 196 and 295 never do, matching the
  second sentence of the comment.)
-/

namespace OMA.S_oeis_a277338

/-- Reversal of the decimal digits of `n`. -/
def rev (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- One Reverse and Add! step: `n + rev n`. -/
def step (n : ℕ) : ℕ := n + rev n

/-- `n` is a decimal palindrome. -/
def IsPal (n : ℕ) : Prop := (Nat.digits 10 n).reverse = Nat.digits 10 n

/-- `n ≥ 1` does not lead to a palindrome: no iterate `step^[k] n` with `k ≥ 1` is a
palindrome. -/
def NoPal (n : ℕ) : Prop := 0 < n ∧ ∀ k : ℕ, 1 ≤ k → ¬ IsPal (step^[k] n)

theorem main : Nat.nth NoPal 1 = 295 := by
  sorry

end OMA.S_oeis_a277338
