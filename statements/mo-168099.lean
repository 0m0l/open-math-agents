import Mathlib

namespace OMA.S_mo_168099

/-- Vertices of a complete binary tree of depth d, including the root. -/
abbrev TreeVertex (d : ℕ) := {word : List Bool // word.length ≤ d}

/-- Cube vertices are identified with the sets of their coordinates equal to
one. Each child must strictly contain its parent's set of coordinates. -/
def AdmitsMonotoneEmbedding (d n : ℕ) : Prop :=
  ∃ f : TreeVertex d ↪ Finset (Fin n),
    ∀ (v : TreeVertex d) (b : Bool) (hv : v.val.length < d),
      f v ⊂ f ⟨v.val ++ [b], by simpa using Nat.succ_le_of_lt hv⟩

/-- Each of the 2^d leaves must map to a distinct vertex of weight at least d. -/
def SatisfiesLeafCount (d n : ℕ) : Prop :=
  2 ^ d ≤ ∑ i ∈ Finset.Icc d n, n.choose i

/-- MathOverflow 168099. The least cube dimension passing the leaf count
test, plus one, suffices for a monotone embedding. -/
theorem main :
    ∀ d : ℕ, ∃ n : ℕ, IsLeast {m | SatisfiesLeafCount d m} n ∧
      AdmitsMonotoneEmbedding d (n + 1) := by
  sorry

end OMA.S_mo_168099
