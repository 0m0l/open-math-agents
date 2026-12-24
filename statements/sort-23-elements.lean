import Mathlib

/-!
# Can 23 numbers be sorted with 75 comparisons?

Source: https://arxiv.org/abs/2206.05597
Credit: @isturiz

Problem (as stated on the problem page). Any method that sorts 23 different numbers by comparing
pairs needs at least 75 comparisons in the worst case, and merge insertion needs 76. Is 75
possible? An answer is a proof that a comparison tree of depth 75 sorting 23 numbers exists, or
that none exists.

`main` asserts that such a tree exists; a proof of its negation (every comparison tree that sorts
23 numbers has depth at least 76) answers the question as well.

Conventions.
* A comparison tree on `n` keys is either a leaf, which outputs an ordering of the keys (a
  permutation `σ` of `Fin n`: `σ 0` is announced as the smallest key, `σ 1` the next one, ...), or
  a node that compares key `i` with key `j` and continues in its first subtree if key `i` is
  smaller than key `j`, in its second subtree otherwise. Every sorting method that only compares
  pairs of keys is such a tree, and its worst-case number of comparisons is the depth of the tree
  (the largest number of nodes on a path from the root to a leaf).
* The tree sorts if, for every assignment of pairwise different numbers to the keys, the leaf
  that is reached lists the keys in increasing order. Only the relative order of the numbers
  matters, so natural numbers are as general as real numbers here.
-/

namespace OMA.S_sort_23_elements

/-- A comparison tree on `n` keys. `node i j t₁ t₂` compares key `i` with key `j` and continues
in `t₁` if key `i` is smaller, in `t₂` otherwise; `leaf σ` announces the order `σ 0 < σ 1 < …`. -/
inductive CompTree (n : ℕ) : Type
  | leaf : Equiv.Perm (Fin n) → CompTree n
  | node : Fin n → Fin n → CompTree n → CompTree n → CompTree n

namespace CompTree

variable {n : ℕ}

/-- The depth: the largest number of comparisons made on a path from the root to a leaf. -/
def depth : CompTree n → ℕ
  | leaf _ => 0
  | node _ _ t₁ t₂ => max t₁.depth t₂.depth + 1

/-- The ordering announced by the tree when key `i` has the value `v i`. -/
def run (v : Fin n → ℕ) : CompTree n → Equiv.Perm (Fin n)
  | leaf σ => σ
  | node i j t₁ t₂ => if v i < v j then t₁.run v else t₂.run v

/-- The tree sorts: for pairwise different values `v`, the announced ordering `σ` satisfies
`v (σ 0) < v (σ 1) < ⋯`. -/
def Sorts (t : CompTree n) : Prop :=
  ∀ v : Fin n → ℕ, Function.Injective v → StrictMono (v ∘ t.run v)

end CompTree

/-- Some comparison tree of depth at most `75` sorts `23` numbers. -/
theorem main : ∃ t : CompTree 23, t.depth ≤ 75 ∧ t.Sorts := by
  sorry

end OMA.S_sort_23_elements
