import Mathlib

/-!
# A284516: Lexicographically earliest sequence of unique numbers such that for each digit d the gap to the nearest other digit d is equal to d

Source: https://oeis.org/A284516

OEIS name (digit quotes dropped): Lexicographically earliest sequence of unique numbers such that
for each digit d the gap to the nearest other digit d is equal to d.

OEIS comment (the conjecture): It can be conjectured that any number which is not an intrinsically
impossible term will eventually appear.

Related OEIS comment (M. F. Hasler): The rule excludes substrings with two digits d not separated
by d other digits and also isolated 0s. Numbers having such substrings within their digits can never
occur.

Reading.
* Terms are positive integers, pairwise different. The index `n` here is the OEIS index minus one.
* The terms are written in base 10, one after another, giving an infinite digit string. Every
  occurrence of a digit `d` has another occurrence of `d` with exactly `d` digits in between
  (positions differ by `d + 1`), and no other occurrence of `d` is closer than that.
* `a` is the lexicographically smallest such sequence.
* A number is taken to be intrinsically impossible when no sequence obeying the rules contains it.
  So the claim is: every term of any admissible sequence is also a term of `a`. The substrings
  in the comment by Hasler are sufficient for impossibility but not necessary. For example 1432 has none
  of them, yet its digits 1, 4, 3, 2 cannot all receive partners, so it can never occur. Reading
  impossible as merely containing one of those substrings would therefore make the claim false
  for a reason the source does not intend.
* The statement also asserts that the lexicographically earliest sequence exists, as the source
  takes for granted. This keeps the claim from being vacuous.

Credit: @drdedge
-/

namespace OMA.S_oeis_a284516

/-- The decimal digits of the first `k` terms, written one after another, leading digit first. -/
def written (a : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (List.range k).flatMap fun i => (Nat.digits 10 (a i)).reverse

/-- The digit at position `p` (counted from 0) of the infinite digit string. When all terms are
positive, the first `p + 1` terms already give more than `p` digits. -/
def digitAt (a : ℕ → ℕ) (p : ℕ) : Option ℕ :=
  (written a (p + 1))[p]?

/-- The rules: positive, pairwise different terms, and for each digit `d` in the digit string the
nearest other digit `d` has exactly `d` digits in between. -/
def Admissible (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < a n) ∧ Function.Injective a ∧
    ∀ p d, digitAt a p = some d →
      (∃ q, digitAt a q = some d ∧ Nat.dist p q = d + 1) ∧
        ∀ q, q ≠ p → digitAt a q = some d → d + 1 ≤ Nat.dist p q

/-- `a` is admissible and lexicographically no larger than any admissible sequence. -/
def IsEarliest (a : ℕ → ℕ) : Prop :=
  Admissible a ∧ ∀ b, Admissible b → b ≠ a → ∃ n, (∀ i < n, a i = b i) ∧ a n < b n

/-- `m` is not intrinsically impossible: it is a term of at least one admissible sequence. -/
def Possible (m : ℕ) : Prop :=
  ∃ b, Admissible b ∧ ∃ n, b n = m

theorem main : ∃ a : ℕ → ℕ, IsEarliest a ∧ ∀ m, Possible m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a284516
