import Mathlib

/-!
# OEIS A167154: gaps at parity changes in the complement of A167152

Sources: https://oeis.org/A167154, https://oeis.org/A167153, https://oeis.org/A167152
Credit: Eric Angelini and M. F. Hasler

A167152 is the lexicographically first injective positive sequence `a` such that
`a(n)` equals the decimal digit sum of `a(a(n))`. The increasing complement of
its range among the positive integers is A167153. The conjecture states that
any consecutive pair in the complement whose parities differ has gap three.
For example, the first two such gaps are from 28 to 31 and from 47 to 50.
-/

namespace OMA.S_oeis_a167154

/-- Positive and injective from index one, with the self-referential digit-sum equation. -/
def Valid (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < n → 0 < a n) ∧ Set.InjOn a {n | 0 < n} ∧
    ∀ n, 0 < n → a n = (Nat.digits 10 (a (a n))).sum

/-- Every other valid sequence agreeing with `a` up to an index has at least its next value. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b : ℕ → ℕ, Valid b → ∀ n, 0 < n →
    (∀ i, 0 < i → i < n → b i = a i) → a n ≤ b n

/-- Positive integers omitted by the sequence. -/
def Omitted (a : ℕ → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∀ i : ℕ, 0 < i → a i ≠ x

/-- The increasing complement changes parity only at a gap of exactly three. -/
theorem main : ∃ a : ℕ → ℕ, IsLexEarliest a ∧
    ∀ x y : ℕ, x < y → Omitted a x → Omitted a y →
      (∀ z : ℕ, x < z → z < y → ¬ Omitted a z) → x % 2 ≠ y % 2 → y = x + 3 := by
  sorry

end OMA.S_oeis_a167154
