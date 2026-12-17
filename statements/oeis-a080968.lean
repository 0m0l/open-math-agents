import Mathlib

/-!
# OEIS A080968: Periods of branch-reduced trees under Donaghey's map M

Source: https://oeis.org/A080968 (Antti Karttunen)
Credit: @rantech-za

The conditional assertion in the entry is that, if the symmetry conjecture in
A080070 holds, then 2 occurs exactly six times in A080968. The entry also asks
separate questions about other orbit sizes and primes, without proposing answers.

We use unlabeled binary trees, with `nil` denoting an absent subtree. The
A014486 encoding is the Dyck word given by the empty word on `nil` and
`1 word(l) 0 word(r)` on a node. A080981 lists exactly the encodings of the
branch-reduced trees, once each. As the claim counts occurrences regardless of
position, we count those trees directly, including the empty tree.
-/

namespace OMA.S_oeis_a080968

abbrev BT := BinaryTree Unit

/-- Concatenate the ordered forests represented by two binary trees. -/
def forestAppend : BT → BT → BT
  | .nil, s => s
  | .node _ l r, s => .node () l (forestAppend r s)

/-- Reflection of the underlying binary tree (A057163). -/
def binaryReflect : BT → BT
  | .nil => .nil
  | .node _ l r => .node () (binaryReflect r) (binaryReflect l)

/-- Reflection as a plane tree (A057164), reversing the child order at every vertex. -/
def planeReflect : BT → BT
  | .nil => .nil
  | .node _ l r => forestAppend (planeReflect r) (.node () (planeReflect l) .nil)

/-- Donaghey's M, the composition A057164 ∘ A057163 given in A057505. -/
def mapM (t : BT) : BT :=
  planeReflect (binaryReflect t)

/-- A080068, the tree sequence whose Dyck words are listed in A080070.
Each step reflects as a plane tree, plants a new root stem, and reflects as a binary tree. -/
def symmetryTree : ℕ → BT
  | 0 => .nil
  | n + 1 => binaryReflect (.node () (planeReflect (symmetryTree n)) .nil)

inductive Direction
  | left
  | right

/-- Test for a branch-reduced interior zigzag tree (A080979, A080981 and A005554).
The argument records the slope of the incoming edge, if any. A non-root vertex
with exactly one child may not have its incoming and outgoing edges of the same slope. -/
def branchReducedFrom : Option Direction → BT → Bool
  | _, .nil => true
  | incoming, .node _ l r =>
    (match incoming with
     | none => true
     | some .left => decide (l = .nil ∨ r ≠ .nil)
     | some .right => decide (r = .nil ∨ l ≠ .nil)) &&
    branchReducedFrom (some .left) l && branchReducedFrom (some .right) r

/-- A tree contributes a 2 to A080968 precisely when it is branch-reduced and
its first return under M is at step two (so fixed points do not count). -/
def contributesTwo (t : BT) : Prop :=
  branchReducedFrom none t = true ∧ mapM t ≠ t ∧ mapM (mapM t) = t

theorem main :
    (∀ n : ℕ, planeReflect (symmetryTree n) = symmetryTree n →
      n ∈ ({0, 1, 2, 4} : Finset ℕ)) →
    Set.ncard {t : BT | contributesTwo t} = 6 := by
  sorry

end OMA.S_oeis_a080968
