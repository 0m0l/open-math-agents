import OMAStatements.S_oeis_a351327
import Mathlib

/-!
# Reduction oeis-a351327.R1

A351327: numbers whose orbit under `f k = (product of the nonzero decimal digits of k)^2`
reaches `1`; the entry conjectures that every such number reaches `1` in at most three steps.

Why a split at `25` is natural. Every iterate `f x` is a perfect square of a `7`-smooth number,
so the backward tree of `1` inside the image of `f` is very thin.  The small values have to be
checked by hand; only `f^[3] k = 1` (equivalently: every digit of `f^[2] k` is `0` or `1`) can
happen there.  What remains is the unbounded range.
-/

namespace OMA.R_oeis_a351327_R1

open OMA.S_oeis_a351327

/-- Small range: every term `k` with `k <= 25` reaches `1` within three iterations. -/
def H1 : Prop := ∀ k : ℕ, k ≤ 25 → IsTerm k → f^[3] k = 1

/-- Unbounded range: every term `k` with `25 < k` reaches `1` within three iterations. -/
def H2 : Prop := ∀ k : ℕ, 25 < k → IsTerm k → f^[3] k = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351327.main := by
  intro h1 h2 k hk
  by_cases h : k ≤ 25
  · exact h1 k h hk
  · exact h2 k (by omega) hk

end OMA.R_oeis_a351327_R1
