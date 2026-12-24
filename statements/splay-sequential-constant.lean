import Mathlib.Data.List.Basic

/-!
# A strict improvement of the upper bound for sequential access in splay trees

Source: https://arxiv.org/abs/2609.19746
Problem: https://lefttosolve.com/cs/p/splay-sequential-constant (upper bound alternative)
Credit: @thatoneguy006

Use the working note's search paths and bottom-up rotations. Keys are numbered from zero.
The cost counts rotations only, with no artificial root.
-/

namespace OMA.S_splay_sequential_constant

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
/-- Known: rot ≤ 5.5 n. Is some smaller constant enough? -/
theorem main : ∃ p q C : Nat, 2 * p < 11 * q ∧
    ∀ (n : Nat) (t : Tree), t.keys = List.range n → q * rot (List.range n) t ≤ p * n + C := by
  sorry

end OMA.S_splay_sequential_constant
