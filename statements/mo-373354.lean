import Mathlib.Logic.Equiv.Defs

/-!
# Factoring the permutahedron-to-associahedron projection through multiplihedra

Source: https://mathoverflow.net/questions/373354

The Saneblidze-Umble / Tonks projection `p_n : P_n → K_{n+1}` maps leveled
planar binary trees with `n + 1` leaves (vertices of the permutahedron `P_n`)
to planar binary trees with `n + 1` leaves (vertices of the associahedron
`K_{n+1}`) by disregarding levels. This projection factors through the
multiplihedron `J_n`, whose vertices are Forcey's painted planar binary trees
with `n` leaves.

We formalize planar binary trees (`K_{n+1}`), leveled planar binary trees
(`P_n`), and Forcey's painted planar binary trees (`J_n`), and state that for
every `n ≥ 1` the level-forgetting projection `P_n → K_{n+1}` factors as
surjections `P_n ↠ J_n ↠ K_{n+1}`, with `P_3 → J_3` bijective, `J_3 → K_4`
non-injective, and `P_4 → J_4` non-injective.
-/

namespace OMA.S_mo_373354

/-- Planar binary trees; those with `n + 1` leaves index vertices of `K_{n+1}`. -/
inductive BinTree : Type where
  | leaf : BinTree
  | node : BinTree → BinTree → BinTree
  deriving DecidableEq

/-- Number of leaves of a planar binary tree. -/
def BinTree.leaves : BinTree → Nat
  | BinTree.leaf => 1
  | BinTree.node l r => l.leaves + r.leaves

/-- Leveled planar binary trees (internal nodes carry natural-number levels). -/
inductive LTree : Type where
  | leaf : LTree
  | node : Nat → LTree → LTree → LTree
  deriving DecidableEq

/-- Number of leaves of a leveled planar binary tree. -/
def LTree.leaves : LTree → Nat
  | LTree.leaf => 1
  | LTree.node _ l r => l.leaves + r.leaves

/-- Disregard levels to obtain the underlying planar binary tree (Tonks projection). -/
def LTree.forget : LTree → BinTree
  | LTree.leaf => BinTree.leaf
  | LTree.node _ l r => BinTree.node l.forget r.forget

/-- Inorder list of internal-node levels of a leveled planar binary tree. -/
def LTree.labels : LTree → List Nat
  | LTree.leaf => []
  | LTree.node k l r => l.labels ++ k :: r.labels

/-- A leveled tree is decreasing if every internal node has level strictly
greater than all levels in its left and right subtrees. -/
def LTree.IsDecreasing : LTree → Prop
  | LTree.leaf => True
  | LTree.node k l r =>
      (∀ x : Nat, x ∈ l.labels → x < k) ∧
      (∀ x : Nat, x ∈ r.labels → x < k) ∧
      l.IsDecreasing ∧ r.IsDecreasing

/-- Vertices of the permutahedron `P_n`: decreasing leveled planar binary trees
with `n + 1` leaves whose `n` internal nodes are bijectively labeled by
`{0, ..., n - 1}`. -/
def LTree.IsValid (n : Nat) (t : LTree) : Prop :=
  t.leaves = n + 1 ∧ t.IsDecreasing ∧ t.labels.Nodup ∧ ∀ x : Nat, x ∈ t.labels ↔ x < n

/-- Forcey's painted planar binary trees: a planar binary tree together with a
root-closed subset of painted internal nodes. -/
inductive PaintedTree : Type where
  | unpainted : BinTree → PaintedTree
  | painted : PaintedTree → PaintedTree → PaintedTree
  deriving DecidableEq

/-- Number of leaves of a painted planar binary tree. -/
def PaintedTree.leaves : PaintedTree → Nat
  | PaintedTree.unpainted t => t.leaves
  | PaintedTree.painted l r => l.leaves + r.leaves

/-- Vertices of the permutahedron `P_n`. -/
abbrev PermVertex (n : Nat) : Type :=
  { t : LTree // t.IsValid n }

/-- Vertices of the multiplihedron `J_n` (painted planar binary trees with `n` leaves). -/
abbrev MultVertex (n : Nat) : Type :=
  { pt : PaintedTree // pt.leaves = n }

/-- Vertices of the associahedron `K_{n+1}` (planar binary trees with `n + 1` leaves). -/
abbrev AssocVertex (n : Nat) : Type :=
  { t : BinTree // t.leaves = n + 1 }

/-- The level-forgetting projection `p_n : P_n → K_{n+1}` factors as surjections
`P_n ↠ J_n ↠ K_{n+1}` for all `n ≥ 1`, with `P_3 → J_3` bijective, `J_3 → K_4`
strictly non-injective, and `P_4 → J_4` strictly non-injective. -/
theorem main :
    ∃ (θ : ∀ n : Nat, 1 ≤ n → PermVertex n → MultVertex n)
      (ψ : ∀ n : Nat, 1 ≤ n → MultVertex n → AssocVertex n),
      (∀ (n : Nat) (hn : 1 ≤ n) (t : PermVertex n),
        (ψ n hn (θ n hn t)).1 = t.1.forget) ∧
      (∀ (n : Nat) (hn : 1 ≤ n), Function.Surjective (θ n hn)) ∧
      (∀ (n : Nat) (hn : 1 ≤ n), Function.Surjective (ψ n hn)) ∧
      Function.Bijective (θ 3 (by decide)) ∧
      ¬ Function.Injective (ψ 3 (by decide)) ∧
      ¬ Function.Injective (θ 4 (by decide)) := by
  sorry

end OMA.S_mo_373354
