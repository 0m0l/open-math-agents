import Mathlib

/-!
# Improving the exponential growth bound for A343017

Source: https://oeis.org/A343017 (Matthew R. Maas, 2021).
Credit: @hulkholden

The source's theorem and its linked proof already establish O(x^n), with
x = (1 + sqrt(3 + 2*sqrt(5)))/2. The open assertion is the following sentence
conjecturing a tighter bound. We use the growth-rate reading: there is a fixed
smaller exponential base r with a(n) = O(r^n). This reading is explicit because
an additive improvement of the preceding recurrence alone need not lower x.
The already-proved estimate is background, not an assumption or the target.

The sequence is one based. A finite prefix determines its next term as the
(length+1)-st missing subset sum strictly greater than its last term. Nat.nth
is zero based, so its index is the prefix length. Every integer greater than
the sum of the prefix is a missing subset sum; hence there are infinitely
many eligible candidates and Nat.nth never uses its insufficient-elements
fallback. Starting with the empty prefix produces a(1)=1. We set a(0)=0.
-/

namespace OMA.S_oeis_a343017

-- Each preceding term can be used at most once; coincident sums are deduplicated.
def subsetSums : List ℕ → Finset ℕ
  | [] => {0}
  | x :: xs => let s := subsetSums xs; s ∪ s.image (x + ·)

def eligible (previous : List ℕ) (m : ℕ) : Prop :=
  previous.getLastD 0 < m ∧ m ∉ subsetSums previous

noncomputable def nextTerm (previous : List ℕ) : ℕ :=
  Nat.nth (eligible previous) previous.length

noncomputable def initialSegment : ℕ → List ℕ
  | 0 => []
  | n + 1 => let previous := initialSegment n; previous ++ [nextTerm previous]

noncomputable def a (n : ℕ) : ℕ := (initialSegment n).getLastD 0

noncomputable def establishedBase : ℝ :=
  (1 + Real.sqrt (3 + 2 * Real.sqrt 5)) / 2

theorem main : ∃ r : ℝ, 1 < r ∧ r < establishedBase ∧
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => r ^ n) := by
  sorry

end OMA.S_oeis_a343017
