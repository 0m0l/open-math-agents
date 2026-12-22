import Mathlib

/-!
# OEIS A264901: Sorted powers that are sums of two powers, with multiplicity

Source: https://oeis.org/A264901 (Anatoly E. Voevudko)
Credit: @rantech-za

Each occurrence records the three base-exponent pairs, with the two summand pairs
identified under interchange. The result pair also contributes to multiplicity:
for example, the value 64 occurs twice, from `2^5 + 2^5 = 2^6 = 4^3`.

We retain positive bases as in the entry's title. A result of base 1 is impossible,
as is the sum of two unit powers. A single unit summand would require consecutive
nonunit powers with both exponents greater than 2, ruled out by Mihăilescu's theorem.
-/

namespace OMA.S_oeis_a264901

/-- The three base-exponent pairs in a representation `C^z = A^x + B^y`. -/
structure Representation where
  A : ℕ
  x : ℕ
  B : ℕ
  y : ℕ
  C : ℕ
  z : ℕ

/-- Order the two summand pairs first by exponent, then by base, so that only the
interchange of the summands is removed. In particular, equal summand pairs are allowed. -/
def representations (m : ℕ) : Set Representation :=
  {r | 0 < r.A ∧ 0 < r.B ∧ 0 < r.C ∧
    2 < r.x ∧ 2 < r.y ∧ 2 < r.z ∧
    (r.x < r.y ∨ (r.x = r.y ∧ r.A ≤ r.B)) ∧
    r.C ^ r.z = m ∧ r.A ^ r.x + r.B ^ r.y = m}

/-- A264901 is indexed from 1. Its nondecreasing list has one occurrence of each
value for each representation counted above. -/
theorem main :
    ∃ a : ℕ+ → ℕ, Monotone a ∧
      ∀ m : ℕ, ({n | a n = m} : Set ℕ+).encard = (representations m).encard := by
  sorry

end OMA.S_oeis_a264901
