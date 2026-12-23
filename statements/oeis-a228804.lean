import Mathlib

/-!
# A228804: Numbers which are not a denominator of a rational number having a continued fraction consisting entirely of 1s and 2s; complement of A228803.

Source: https://oeis.org/A228804
Credit: @1111-sys

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Conventions (following the source entry, its comment and its Mathematica program):
* A rational number `q` has a continued fraction consisting entirely of 1s and 2s when
  `q = [a_1, …, a_k]` for some nonempty finite list with every `a_i` equal to 1 or 2;
  as in the OEIS program, a trailing 1 is allowed.
* `d` is such a denominator when `q.den = d` for some such `q`, where `q.den` is the
  denominator of `q` written in lowest terms.
* The sequence A228804 lists, in increasing order, the positive integers `d` that are not
  such a denominator; equivalently, it is the complement of A228803 in the positive
  integers. Its first terms (6, 9, 14, 16, …) show that the literal reading of Zaremba's
  conjecture with alphabet {1,2} fails for small values, so the claim associated with the
  entry, following the OEIS comment by Charles R Greathouse IV (Sep 12 2013) that the
  sequence is related to Zaremba's conjecture, is the eventual one: the complement is
  finite, i.e. every sufficiently large positive integer is the denominator of a rational
  number having a continued fraction consisting entirely of 1s and 2s.
-/

namespace OMA.S_oeis_a228804

/-- The value of the finite continued fraction `[a_1, …, a_k]` for a nonempty list,
`a_1 + 1/(a_2 + 1/(… + 1/a_k))`; `0` for the empty list. -/
def cfValue : List ℕ → ℚ
  | [] => 0
  | [a] => (a : ℚ)
  | a :: b :: as => (a : ℚ) + (cfValue (b :: as))⁻¹

/-- `L` is a nonempty finite continued fraction consisting entirely of 1s and 2s. -/
def IsOneTwo (L : List ℕ) : Prop :=
  L ≠ [] ∧ ∀ a ∈ L, a = 1 ∨ a = 2

/-- `d` is a denominator of a rational number having a continued fraction consisting
entirely of 1s and 2s. -/
def IsDenominator (d : ℕ) : Prop :=
  ∃ L : List ℕ, IsOneTwo L ∧ (cfValue L).den = d

/-- Membership in A228804: the positive integers that are not such a denominator,
i.e. the complement of A228803 in the positive integers. -/
def InA228804 (n : ℕ) : Prop :=
  0 < n ∧ ¬ IsDenominator n

/-- The statement associated with A228804, related to Zaremba's conjecture: the
complement is finite, so every sufficiently large positive integer is a denominator
of a rational number having a continued fraction consisting entirely of 1s and 2s. -/
theorem main : ∃ N : ℕ, ∀ d : ℕ, N ≤ d → IsDenominator d := by
  sorry

end OMA.S_oeis_a228804
