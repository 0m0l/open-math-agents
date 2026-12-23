import Mathlib

/-!
# A354793, the number of available bit positions in the binary two-up sequence

Source: https://oeis.org/A354793 (Michel Dekking's July 23, 2022 formulation).
Credit: @billylubanski

The displayed run list in the earlier comment skips the two runs of length seven.
We use the precise 12-term assertion with the exceptional set A354789.
-/

namespace OMA.S_oeis_a354793

/-- Last floor(n/2) entries of a chronological prefix of length n. -/
def recent (xs : List ℕ) : List ℕ :=
  xs.drop ((xs.length + 1) / 2)

/-- All numbers below 2^width that avoid every set bit of the forbidden mask. -/
def available (mask width : ℕ) : List ℕ :=
  (List.range width).foldl (fun choices j =>
    if mask.testBit j then choices else choices ++ choices.map (· + 2 ^ j)) [0]

/-- A354169 takes the least unused number disjoint from the recent entries.
The fresh bit immediately above the largest previous entry is always eligible.
All smaller eligible numbers occur in the finite search. -/
def nextTerm (xs : List ℕ) : ℕ :=
  let width := (xs.foldl max 0).size
  let mask := (recent xs).foldl (· ||| ·) 0
  (available mask width).foldl
    (fun best m => if m ∈ xs then best else min best m) (2 ^ width)

def firstTerms : ℕ → List ℕ
  | 0 => []
  | n + 1 => let xs := firstTerms n; xs ++ [nextTerm xs]

/-- A354757 is the sum of the recent terms. A354783 complements its binary
digits below its leading one. The same formula assigns zero to the empty mask. -/
def weight (n : ℕ) : ℕ :=
  let mask := (recent (firstTerms n)).sum
  let complement := 2 ^ mask.size - 1 - mask
  (Nat.digits 2 complement).count 1

/-- A354789 has even-indexed terms 9*2^k-7 and odd-indexed terms 3*2^(k+2)-7. -/
def exceptional (n : ℕ) : Prop :=
  ∃ k : ℕ, n + 7 = 9 * 2 ^ k ∨ n + 7 = 3 * 2 ^ (k + 2)

theorem main : ∀ n : ℕ, 28 < n → n % 12 = 5 →
    (¬ exceptional n →
      (List.range 12).map (fun j => weight (n + j)) =
        [3, 1, 2, 0, 1, 1, 3, 1, 2, 0, 2, 2]) ∧
    (exceptional n →
      (List.range 12).map (fun j => weight (n + j)) =
        [3, 1, 3, 1, 2, 0, 1, 1, 2, 0, 2, 2]) := by
  sorry

end OMA.S_oeis_a354793
