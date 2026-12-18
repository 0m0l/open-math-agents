import OMAStatements.S_oeis_a355476

/-!
# Reduction of OEIS A355476

The target gives three independent structural facts about the sequence:

1. `(∀ m ≥ 2, Set.Infinite {n | 1 ≤ n ∧ a n = m})` — every `m ≥ 2` occurs **infinitely often**.
2. `(∀ p q j, p.Prime → q.Prime → p < q → 1 ≤ j → a j = q → ∃ i < j, a i = p)` — **smaller primes appear before larger
   ones**: if a prime value `q` occurs, every smaller prime `p` has already occurred earlier.
3. `(∀ p n, p.Prime → p ≠ 2 → 1 ≤ n → a n = p → (∀ i < n, a i ≠ p) → a (n - 1) = 2^(p-1))` — at the **first occurrence**
   of an odd prime `p`, the preceding value is exactly `2^(p-1)`.

These are independent: (1) is a density statement, (2) is an ordering property of prime values, and (3) pins down the
predecessor of a first occurrence. None implies another — density says nothing about ordering, ordering gives no
predecessor formula, and the predecessor formula presupposes but does not produce either. Splitting gives three separately
attackable claims; `main` regroups them.
-/

namespace OMA.R_oeis_a355476_R1

open OMA.S_oeis_a355476

/-- Every `m ≥ 2` occurs infinitely often. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = m}

/-- Smaller primes occur before larger ones. -/
def H2 : Prop :=
  ∀ p q j : ℕ, p.Prime → q.Prime → p < q → 1 ≤ j → a j = q →
    ∃ i, 1 ≤ i ∧ i < j ∧ a i = p

/-- The predecessor of a first occurrence of an odd prime is `2^(p-1)`. -/
def H3 : Prop :=
  ∀ p n : ℕ, p.Prime → p ≠ 2 → 1 ≤ n → a n = p → (∀ i, 1 ≤ i → i < n → a i ≠ p) →
    a (n - 1) = 2 ^ (p - 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a355476.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a355476_R1
