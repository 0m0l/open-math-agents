import Mathlib

namespace OMA.S_oeis_a340493

def partitionCount (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

def columnCount (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, partitionCount k

def cumulative (n : ℕ) : ℕ := partitionCount n * columnCount n

def sequence (n : ℕ) : ℕ := cumulative n - cumulative (n - 1)

/-- The rows are indexed by partitions of `n`, and the columns by the entries
of the first `n` rows of A336811. Empty cells count toward the area. -/
def table (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (partitionCount n)).product (Finset.range (columnCount n))

def sectionCells (n : ℕ) : Finset (ℕ × ℕ) := table n \ table (n - 1)

theorem main :
    ∀ n : ℕ, 1 ≤ n → sequence n = (sectionCells n).card := by
  sorry

end OMA.S_oeis_a340493
