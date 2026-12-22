import Mathlib

/-!
# Perfect rulers with segments not exceeding 8 (A104310)

Source: https://oeis.org/A104310
Credit: @astrosumit-051

`a(n)` is the maximum length of a perfect ruler that can be made from segments not exceeding
`n`. Known values start `2, 7, 18, 25, 32, 59, 71`. The entry says: "We conjecture the
extension a(8)=81." (H. Pfoertner, 2005). F. Schwartau, Y. Schröder, L. Wolf and J. Schoebel
confirmed it by exhaustive search (IEEE Open J. Antennas Propag. 2 (2021), 79–85).
`main` states `a(8) = 81`.

Definitions, from P. Luschny, "Perfect and Optimal Rulers" (cited in the entry):
* A ruler is a strictly increasing finite sequence of nonnegative integer marks whose first
  mark is `0`; its length `L` is its last mark. Here a ruler of length `L` is a `Finset ℕ`
  that contains `0` and `L` and has all its marks at most `L`.
* A segment is the space between two adjacent marks.
* A ruler is complete if every distance `d` with `1 ≤ d ≤ L` is the difference of two marks.
* A ruler is perfect if it is complete and no complete ruler of the same length has fewer
  marks.
-/

namespace OMA.S_oeis_a104310

/-- `R` is a ruler of length `L`: its marks contain `0` and `L` and are all at most `L`. -/
def IsRuler (R : Finset ℕ) (L : ℕ) : Prop :=
  0 ∈ R ∧ L ∈ R ∧ ∀ x ∈ R, x ≤ L

/-- `R` is a complete ruler of length `L`: every distance `1 ≤ d ≤ L` is measured by two
marks. -/
def IsCompleteRuler (R : Finset ℕ) (L : ℕ) : Prop :=
  IsRuler R L ∧ ∀ d : ℕ, 1 ≤ d → d ≤ L → ∃ x ∈ R, ∃ y ∈ R, x + d = y

/-- `R` is a perfect ruler of length `L`: it is complete and no complete ruler of length `L`
has fewer marks. -/
def IsPerfectRuler (R : Finset ℕ) (L : ℕ) : Prop :=
  IsCompleteRuler R L ∧ ∀ R' : Finset ℕ, IsCompleteRuler R' L → R.card ≤ R'.card

/-- Every segment of the ruler `R` of length `L` is at most `n`: after each mark `x < L`, the
next mark is at most `x + n`. -/
def SegmentsAtMost (n : ℕ) (R : Finset ℕ) (L : ℕ) : Prop :=
  ∀ x ∈ R, x < L → ∃ y ∈ R, x < y ∧ y ≤ x + n

/-- `a(8) = 81`: the longest perfect ruler whose segments are all at most `8` has length
`81`. -/
theorem main :
    IsGreatest {L : ℕ | ∃ R : Finset ℕ, IsPerfectRuler R L ∧ SegmentsAtMost 8 R L} 81 := by
  sorry

end OMA.S_oeis_a104310
