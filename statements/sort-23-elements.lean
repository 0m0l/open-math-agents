import Mathlib.Logic.Equiv.Defs

/-!
# Can 23 distinct keys be sorted in at most 75 comparisons?

Source: https://lefttosolve.com/cs/p/sort-23-elements
Florian Stober and Armin Weiß, Lower Bounds for Sorting 16, 17, and 18 Elements,
https://arxiv.org/pdf/2206.05597v2 (conclusion and the row for n = 23 on page 16).

Replacing each key by its zero-based rank preserves all comparison outcomes.
Conversely every permutation of ranks is realized by taking the ranks as keys.
If the rank vector is [2, 0, 1], the required list of positions is [1, 2, 0].

A bounded adaptive algorithm unfolds into a tree by branching on each comparison.
Impossible histories can end at arbitrary leaves. Conversely, following a tree
uses at most its depth in comparisons, with no other access to the keys.
-/

namespace OMA.S_sort_23_elements

/-- A leaf lists the original positions in output order. At a comparison node
the left subtree is used exactly when the first key is smaller. -/
inductive Tree (n : Nat) where
  | leaf (order : Equiv.Perm (Fin n))
  | cmp (i j : Fin n) (yes no : Tree n)

variable {n : Nat}

/-- Maximum number of comparisons on a root-to-leaf path. -/
def Tree.depth : Tree n → Nat
  | .leaf _ => 0
  | .cmp _ _ yes no => max yes.depth no.depth + 1

/-- The input maps each original position to the rank of its key. -/
def Tree.run (rank : Equiv.Perm (Fin n)) : Tree n → Equiv.Perm (Fin n)
  | .leaf order => order
  | .cmp i j yes no => if rank i < rank j then yes.run rank else no.run rank

/-- Output position k must contain the original position of the key of rank k. -/
def Tree.Sorts (t : Tree n) : Prop :=
  ∀ rank : Equiv.Perm (Fin n), t.run rank = rank.symm

/-- Does one strategy sort all input orders within the counting bound for 23 keys? -/
theorem main : ∃ t : Tree 23, t.depth ≤ 75 ∧ t.Sorts := by
  sorry

end OMA.S_sort_23_elements
