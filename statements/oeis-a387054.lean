import Mathlib

/-!
# A387054 is a proper subset of the union of A120944 and A332785
Source: https://oeis.org/A387054

This settles the proper-subset conjecture at the end of the entry.
Every term is composite and fails to be squareful, so squarefree terms
lie in A120944 and the remaining terms lie in A332785. The squarefree
composite 6 witnesses strictness. Bertrand's postulate excludes every
prime from a bad interval. The separate asymptotic conjecture is outside
the scope of this statement.

The sequences are represented by their sets of values. A388654 consists
of members of positive integer intervals whose product is divisible by
the square of its greatest prime divisor. A070003 uses the same
divisibility test on the individual integer. A387054 is their difference.
-/

namespace OMA.S_oeis_a387054

open Finset

def greatestPrimeDivisor (p n : ℕ) : Prop :=
  p.Prime ∧ p ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p

def intervalProduct (a b : ℕ) : ℕ := ∏ k ∈ Icc a b, k

def badInterval (a b : ℕ) : Prop :=
  0 < a ∧ ∃ p, greatestPrimeDivisor p (intervalProduct a b) ∧
    p^2 ∣ intervalProduct a b

def a388654 : Set ℕ := {n | ∃ a b, a ≤ n ∧ n ≤ b ∧ badInterval a b}

def a070003 : Set ℕ := {n | ∃ p, greatestPrimeDivisor p n ∧ p^2 ∣ n}

def a387054 : Set ℕ := a388654 \ a070003

def squareful (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n

def a120944 : Set ℕ := {n | 1 < n ∧ ¬n.Prime ∧ Squarefree n}

def a332785 : Set ℕ := {n | ¬Squarefree n ∧ ¬squareful n}

theorem main : a387054 ⊂ a120944 ∪ a332785 := by
  sorry

end OMA.S_oeis_a387054
