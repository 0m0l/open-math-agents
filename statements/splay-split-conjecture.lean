import Mathlib.Data.Nat.Notation

/-!
# Can a splay tree be cut completely apart in linear time?

Source: https://arxiv.org/abs/2607.18498
Problem: https://lefttosolve.com/cs/p/splay-split-conjecture
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_splay_split_conjecture

inductive Tree | nil | node (l : Tree) (k : Nat) (r : Tree)
open Tree
def Tree.keys : Tree → List Nat | nil => [] | node l k r => l.keys ++ k :: r.keys
def Tree.preorder : Tree → List Nat | nil => [] | node l k r => k :: (l.preorder ++ r.preorder)
/-- One step of a search path: `L k s` = we went left at key `k` (right sibling `s`), `R s k` = we went right. -/
inductive Fr | L (k : Nat) (s : Tree) | R (s : Tree) (k : Nat)
open Fr
/-- Subtrees of the node holding `x`, and the path from it up to the root. -/
def Tree.find (x : Nat) : Tree → List Fr → Option (Tree × Tree × List Fr)
  | nil, _ => none
  | node l k r, p => if x = k then some (l, r, p) else if x < k then l.find x (L k r :: p) else r.find x (R l k :: p)
/-- Bottom-up splaying of `x` along its path; the second component counts rotations. -/
def up (x : Nat) : Tree → Tree → List Fr → Nat → Tree × Nat
  | l, r, [], c => (node l x r, c)
  | l, r, [L k s], c => (node l x (node r k s), c + 1)
  | l, r, [R s k], c => (node (node s k l) x r, c + 1)
  | l, r, L k s :: L k' s' :: p, c => up x l (node r k (node s k' s')) p (c + 2)
  | l, r, R s k :: R s' k' :: p, c => up x (node (node s' k' s) k l) r p (c + 2)
  | l, r, L k s :: R s' k' :: p, c => up x (node s' k' l) (node r k s) p (c + 2)
  | l, r, R s k :: L k' s' :: p, c => up x (node s k l) (node r k' s') p (c + 2)
def splay (x : Nat) (t : Tree) : Tree × Nat :=
  match t.find x [] with | none => (t, 0) | some (l, r, p) => up x l r p 0
/-- Total number of rotations when the keys of the list are accessed one after the other. -/
def rot : List Nat → Tree → Nat
  | [], _ => 0
  | x :: xs, t => (splay x t).2 + rot xs (splay x t).1
/-- Splitting: the forest starts as one tree; splitting at x splays x to the root of its tree and removes it,
which leaves the two subtrees as separate trees. The result is the total number of rotations. -/
def splitAll : List Nat → List Tree → Nat
  | [], _ => 0
  | x :: xs, F => match F.find? fun t => t.keys.contains x with
    | none => splitAll xs F
    | some t => match splay x t with
      | (node l _ r, c) => c + splitAll xs (l :: r :: F.filter fun u => !u.keys.contains x)
      | (nil, _) => 0

theorem main : ∃ C : Nat, ∀ (n : Nat) (t : Tree) (l : List Nat), t.keys = List.range n → l.Perm (List.range n) →
    splitAll l [t] ≤ C * n := by
  sorry

end OMA.S_splay_split_conjecture
