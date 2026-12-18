import Mathlib

namespace OMA.S_oeis_a349978

/-- A finite set `R` of natural numbers is a complete sparse ruler of length `L`
if all its marks lie in `{0, ..., L}` and every integer distance `d ≤ L` can be
measured as the difference of two marks in `R`. -/
def IsSparseRuler (R : Finset ℕ) (L : ℕ) : Prop :=
  (∀ x ∈ R, x ≤ L) ∧ ∀ d ≤ L, ∃ a ∈ R, ∃ b ∈ R, a + d = b

/-- `L` is the optimal sparse ruler length for `m` segments (`m + 1` marks),
corresponding to OEIS A004137, if there exists a complete sparse ruler of length `L`
with `m + 1` marks and no complete sparse ruler with `m + 1` marks has larger length. -/
def IsOptimalRulerLength (m L : ℕ) : Prop :=
  (∃ R : Finset ℕ, R.card = m + 1 ∧ IsSparseRuler R L) ∧
  ∀ (R : Finset ℕ) (L' : ℕ), R.card = m + 1 → IsSparseRuler R L' → L' ≤ L

/-- The consecutive gap sequence of the Wichmann ruler `W(r, s)`:
`1^r, (r + 1), (2r + 1)^r, (4r + 3)^s, (2r + 2)^(r + 1), 1^r`. -/
def wichmannGaps (r s : ℕ) : List ℕ :=
  List.replicate r 1 ++
  [r + 1] ++
  List.replicate r (2 * r + 1) ++
  List.replicate s (4 * r + 3) ++
  List.replicate (r + 1) (2 * r + 2) ++
  List.replicate r 1

/-- The set of marks of the Wichmann ruler `W(r, s)`, obtained as the prefix sums
of `wichmannGaps r s` starting at `0`. -/
def wichmannRuler (r s : ℕ) : Finset ℕ :=
  ((wichmannGaps r s).scanl (· + ·) 0).toFinset

/-- OEIS A349978 (Optimal Ruler Conjecture of Peter Luschny):
58 is the last length of an optimal sparse ruler that is not realized by a Wichmann ruler.
Equivalently, for every optimal sparse ruler length `L > 58` (with `m` segments),
there exists a Wichmann ruler `W(r, s)` with `m + 1` marks that is a complete sparse
ruler of length `L`. -/
theorem main :
    ∀ m L : ℕ, 58 < L → IsOptimalRulerLength m L →
      ∃ r s : ℕ, (wichmannRuler r s).card = m + 1 ∧ IsSparseRuler (wichmannRuler r s) L := by
  sorry

end OMA.S_oeis_a349978
