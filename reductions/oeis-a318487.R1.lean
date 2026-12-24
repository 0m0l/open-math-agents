import OMAStatements.S_oeis_a318487
import Mathlib

/-!
# A318487: finite verification plus large-case coverage

The platform statement says that every positive even number which is not a sum
of two lucky-indexed lucky numbers is at most 199254, and that exactly 1714 such
numbers exist. Both facts are massive computations over the lucky sieve, so the
assertion is split into two independent obligations.

* `H1` is the finite half. It postulates a concrete finite list `E` of 1714
  positive even numbers, all at most 199254, which are exactly the exceptions
  among the integers up to 199254. The list is checkable by a sieve on a
  computer: running the lucky sieve to 400000, taking the lucky numbers whose
  one-based position is itself lucky (`IsLuckyIndexed`), and recording the even
  numbers that are not a sum of two of them, produces 1714 values, the largest
  being 199254, which is the data of OEIS A318487.
* `H2` is the unbounded half: every even number above 199254 is a sum of two
  lucky-indexed lucky numbers. This is the content of the OEIS conjecture.

Neither half is proved here; together they give the platform statement. The two
halves are logically independent: `H1` is a finite computation, `H2` is an
unbounded additive statement about the lucky sieve.
-/

namespace OMA.R_oeis_a318487_R1

open OMA.S_oeis_a318487

/-- Finite half: there is a finite list of 1714 positive even numbers, all at
most 199254, matching the exceptions up to 199254. -/
def H1 : Prop :=
  ∃ E : Finset ℕ,
    (∀ n : ℕ, n ≤ 199254 → (n ∈ exceptions ↔ n ∈ E)) ∧
      E.card = 1714 ∧ (∀ n ∈ E, n ≤ 199254)

/-- Unbounded half: every even number above 199254 is a sum of two
lucky-indexed lucky numbers. -/
def H2 : Prop :=
  ∀ n : ℕ, 199254 < n → Even n →
    ∃ x y : ℕ, IsLuckyIndexed x ∧ IsLuckyIndexed y ∧ x + y = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a318487.main := by
  rintro ⟨E, hiff, hcard, hmax⟩ hbig
  have hbound : ∀ n ∈ exceptions, n ≤ 199254 := by
    intro n hn
    by_contra hle
    push_neg at hle
    obtain ⟨x, y, hx, hy, hxy⟩ := hbig n hle hn.2.1
    exact hn.2.2 ⟨x, y, hx, hy, hxy⟩
  refine ⟨hbound, ?_⟩
  have hset : exceptions = (E : Set ℕ) := by
    refine Set.ext fun n => ⟨?_, ?_⟩
    · intro hn
      exact (hiff n (hbound n hn)).mp hn
    · intro hn
      exact (hiff n (hmax n hn)).mpr hn
  rw [hset]
  simpa using hcard

end OMA.R_oeis_a318487_R1
