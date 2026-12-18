import Mathlib

/-!
# A145819: Union of A145812 and A145818 with double repetition of 1, so that a(1)=1, a(2)=1.

Source: https://oeis.org/A145819
Credit: @theopavlove

A145812 lists the odd positive integers whose binary expansion has a zero in every position
`k = 3, 5, 7, ...` counted from the end, and A145818 the odd positive integers whose binary
expansion has a zero in every position `k = 2, 4, 6, ...` counted from the end (both
characterisations are the theorems stated in those two entries). A145819 is their union, term
`1` repeated so that `a(1) = a(2) = 1`.

The entry states that every even integer is a sum of two terms and that the counting function
`A(x)` of the terms at most `x` satisfies `A(x) = O(sqrt x)` and `A(x) = Omega(sqrt x)`, and
conjectures that the sequence is minimal in the following sense: if a sequence has counting
function `B(x) <= A(x)` for all `x >= 1` and `B(x) < A(x)` for all `x >= x_0`, then some even
integer is not a sum of two of its terms.

A sequence is represented below by its set of terms. Repetitions change neither which integers
are sums of two terms nor the counting function in the direction that matters (the counting
function of a sequence dominates that of its set of terms), so the two readings of the
conjecture are equivalent.
-/

namespace OMA.S_oeis_a145819

/-- Membership in A145812: odd, and the binary digit in position `k = 3, 5, 7, ...` counted
from the end (that is, position `2 * k + 2` in zero-based counting) is zero. -/
def InA145812 (n : ℕ) : Prop :=
  n % 2 = 1 ∧ ∀ k : ℕ, (n / 2 ^ (2 * k + 2)) % 2 = 0

/-- Membership in A145818: odd, and the binary digit in position `k = 2, 4, 6, ...` counted
from the end (that is, position `2 * k + 1` in zero-based counting) is zero. -/
def InA145818 (n : ℕ) : Prop :=
  n % 2 = 1 ∧ ∀ k : ℕ, (n / 2 ^ (2 * k + 1)) % 2 = 0

/-- Membership in A145819: the union of A145812 and A145818. -/
def InA145819 (n : ℕ) : Prop := InA145812 n ∨ InA145818 n

/-- The counting function of A145819: the number of its terms at most `x`, with the initial
`1` counted twice because it is repeated in the sequence. -/
noncomputable def countA145819 (x : ℕ) : ℕ := {n : ℕ | InA145819 n ∧ n ≤ x}.ncard + 1

/-- Conjecture of the entry (V. Shevelev): A145819 is minimal among the sequences of positive
integers every even number of which is a sum of two terms. Any sequence whose counting
function is at most `A` everywhere and strictly smaller from some point on leaves some even
integer out of its set of pairwise sums. -/
theorem main :
    ∀ S : Set ℕ,
      (∀ s ∈ S, 0 < s) →
      (∀ x : ℕ, 1 ≤ x → (S ∩ Set.Iic x).ncard ≤ countA145819 x) →
      (∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → (S ∩ Set.Iic x).ncard < countA145819 x) →
      ∃ N : ℕ, Even N ∧ ¬ ∃ s ∈ S, ∃ t ∈ S, s + t = N := by
  sorry

end OMA.S_oeis_a145819
