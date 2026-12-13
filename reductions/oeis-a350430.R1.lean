import OMAStatements.S_oeis_a350430
import Mathlib

open OMA.S_oeis_a350430

/-!
# A350430: splitting off the small bases from the conjectural range

`reps N` counts the `6`-element subsets `s` of `{1, ..., N}` (equivalently, the unordered
representations by distinct positive integers) with `∑ x ∈ s, x ^ 6 = N ^ 6`.  The statement is
that no `N` admits exactly six such representations, which is Jon E. Schoenfield's conjecture
`a(6) = -1`.

The reduction separates the range of `N`:

* `H1`: for `N ≤ 6` there are no representations at all, because `{1, ..., N}` has at most six
  elements and the full set `{1, ..., 6}` sums to `1 + 64 + 729 + 4096 + 15625 + 46656 = 67171`,
  which is not `6 ^ 6 = 46656`.  This part is proved completely below (`h1_proof`).
* `H2`: for `6 < N` no `N ^ 6` has exactly six representations.  This is the genuine content of
  the conjecture; exhaustive search confirms that in fact `reps N = 0` for all `7 ≤ N ≤ 25`.

`main` assembles the statement from `H1` and `H2` by a case split on `N ≤ 6`.
-/

namespace OMA.R_oeis_a350430_R1

/-- Small bases: no `N ^ 6` with `N ≤ 6` is a sum of six distinct positive sixth powers. -/
def H1 : Prop :=
  ∀ N : ℕ, N ≤ 6 → reps N = 0

/-- Conjectural range: no `N ^ 6` with `6 < N` has exactly six representations. -/
def H2 : Prop :=
  ∀ N : ℕ, 6 < N → reps N ≠ 6

/-- If `{1, ..., N}` has fewer than six elements, it carries no six-element subset at all. -/
theorem reps_eq_zero_of_lt (N : ℕ) (hN : N < 6) : reps N = 0 := by
  have hcard : (Finset.Icc 1 N).card < 6 := by
    rw [Nat.card_Icc]
    omega
  have hempty : (Finset.Icc 1 N).powersetCard 6 = ∅ :=
    Finset.powersetCard_eq_empty.mpr hcard
  simp [reps, hempty]

/-- The unique six-element subset of `{1, ..., 6}` does not sum to `6 ^ 6`. -/
theorem reps_six : reps 6 = 0 := by
  decide

theorem h1_proof : H1 := by
  intro N hN
  by_cases h : N < 6
  · exact reps_eq_zero_of_lt N h
  · have h6 : N = 6 := by omega
    rw [h6]
    exact reps_six

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350430.main := by
  intro h1 h2 N
  by_cases hN : N ≤ 6
  · rw [h1 N hN]
    simp
  · exact h2 N (by omega)

end OMA.R_oeis_a350430_R1
