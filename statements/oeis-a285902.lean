import Mathlib

/-!
# A285902: Consecutive partitions and equidistant subparts
Source: https://oeis.org/A285902

The conjecture equates the cumulative count of partitions into an even number
of positive consecutive parts with the cumulative count of mirrored pairs of
noncentral subparts of the symmetric representations of sigma. The counts agree.
At each even position, a layer ends precisely when half the position divides the
represented integer and the position itself does not. This is precisely the
condition for an even-length consecutive-parts partition at that position.

We use the width profile of the symmetric representation from A249223. Its width
at k counts divisors in (k/2,k], and the left-half positions are the positive k
whose triangular number is at most the represented integer. As described in
A279387, a subpart is a contiguous run in a width-one layer. Each mirrored pair
has one run ending before the diagonal on the left half. We count it by that
run's layer and the first position at which the layer is absent. This is the
cumulative equality asked for. The width formula and the layer interpretation
are taken from the notes by Hartmut F. W. Hoft in the cited OEIS entries.
-/

namespace OMA.S_oeis_a285902

def triangular (k : ℕ) : ℕ := k * (k + 1) / 2

def halfPositions (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun k => triangular k ≤ n)

def divisorPrefix (n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => j + 1 ∣ n)).card

def width (n k : ℕ) : ℕ :=
  divisorPrefix n k - divisorPrefix n (k / 2)

def subpartPairs (n : ℕ) : ℕ :=
  ∑ k ∈ halfPositions n, (Finset.Ioc (width n k) (width n (k - 1))).card

noncomputable def consecutivePartitions (n : ℕ) : ℕ := by
  classical
  exact ((halfPositions n).filter
    (fun k => Even k ∧ ∃ a : ℕ, n = triangular k + k * a)).card

theorem main : ∀ N : ℕ, 0 < N →
    (∑ n ∈ Finset.Icc 1 N, consecutivePartitions n) =
      ∑ n ∈ Finset.Icc 1 N, subpartPairs n := by
  sorry

end OMA.S_oeis_a285902
