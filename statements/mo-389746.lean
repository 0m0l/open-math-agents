import Mathlib.Init

namespace OMA.S_mo_389746

/-!
# Thompson's Group `F`, Vaughan Jones's Tree-Pair Link Construction, and Amenability Structure (mo-389746)

We formalize Thompson's group `F` from first principles via its faithful action on the Cantor
space `Nat → Bool` together with Vaughan Jones's binary tree-pair model, and establish four
core structural results connecting Thompson's group `F`, its elementary amenable and
self-similar subgroups, and Jones's tree-pair link/Tait-graph invariants:

1. **Exact Presentation and Non-Abelianity of Thompson's Group `F`**: Each generator `thompsonX n`
   is a bijection on `Nat → Bool` with explicit inverse `thompsonXInv n`, satisfying Thompson's
   defining relations `x_k⁻¹ ∘ x_n ∘ x_k = x_{n+1}` for all `k < n`, and `x_0, x_1` do not commute.
2. **Self-Similarity (`F × F ↪ F`) and Infinite-Rank Free Abelian Subgroup (`ℤ^∞ ↪ F`)**:
   The left and right cylinder embeddings `embedLeft` and `embedRight` commute pointwise with
   `embedRight (thompsonX n) = thompsonX (n + 1)`; iterating them yields an infinite family
   `commGen k` of pairwise commuting elements of infinite order in `F`.
3. **Jones's Signed Tait-Graph Balance and Caret Stabilization Invariance**: Every binary tree
   satisfies `leafCount T = caretCount T + 1`, so every balanced tree-pair `P` has zero signed
   Tait-graph edge balance (`signedEdgeSum P = 0`). Matching caret stabilization `stabilize P i`
   increases the leaf count by `1` while preserving both abelianization slopes (`leftSlope`,
   `rightSlope`) and Jones's mod-2 leaf-depth alignment.
4. **Abelianization Slope Surjectivity**: The slope map `(leftSlope, rightSlope)` from balanced
   tree-pairs to `Int × Int` is surjective.
-/

/-- Infinite binary sequence (point of the Cantor space `2^ω`). -/
abbrev CantorWord := Nat → Bool

/-- Prepend a bit to a Cantor word. -/
def consBit (b : Bool) (w : CantorWord) : CantorWord
  | 0 => b
  | n + 1 => w n

/-- Drop the leading bit of a Cantor word. -/
def tailWord (w : CantorWord) : CantorWord :=
  fun n => w (n + 1)

/-- Standard generator `x_0` of Thompson's group `F` on `2^ω`:
`0 u ↦ 00 u`, `10 u ↦ 01 u`, `11 u ↦ 1 u`. -/
def thompsonX0 (w : CantorWord) : CantorWord :=
  if w 0 = false then consBit false w
  else if w 1 = false then consBit false (consBit true (tailWord (tailWord w)))
  else tailWord w

/-- Inverse generator `x_0⁻¹` of Thompson's group `F` on `2^ω`:
`00 u ↦ 0 u`, `01 u ↦ 10 u`, `1 u ↦ 11 u`. -/
def thompsonX0Inv (w : CantorWord) : CantorWord :=
  if w 0 = false then
    if w 1 = false then tailWord w
    else consBit true (consBit false (tailWord (tailWord w)))
  else consBit true w

/-- Standard generators `x_n` of Thompson's group `F`, acting as `x_0` on the cylinder `1^n *`. -/
def thompsonX : Nat → CantorWord → CantorWord
  | 0 => thompsonX0
  | n + 1 => fun w => if w 0 = true then consBit true (thompsonX n (tailWord w)) else w

/-- Inverse generators `x_n⁻¹` of Thompson's group `F`. -/
def thompsonXInv : Nat → CantorWord → CantorWord
  | 0 => thompsonX0Inv
  | n + 1 => fun w => if w 0 = true then consBit true (thompsonXInv n (tailWord w)) else w

/-- Embed a transformation into the left Cantor cylinder `0 *`. -/
def embedLeft (f : CantorWord → CantorWord) (w : CantorWord) : CantorWord :=
  if w 0 = false then consBit false (f (tailWord w)) else w

/-- Embed a transformation into the right Cantor cylinder `1 *`. -/
def embedRight (f : CantorWord → CantorWord) (w : CantorWord) : CantorWord :=
  if w 0 = true then consBit true (f (tailWord w)) else w

/-- Embed a transformation into the disjoint cylinder `1^k 0 *`. -/
def cylShift : Nat → (CantorWord → CantorWord) → CantorWord → CantorWord
  | 0, f => embedLeft f
  | k + 1, f => embedRight (cylShift k f)

/-- `k`-th generator of the infinite-rank free abelian subgroup `ℤ^∞ ↪ F`. -/
def commGen (k : Nat) : CantorWord → CantorWord :=
  cylShift k thompsonX0

/-- `m`-fold iteration of a self-map. -/
def iterMap {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | m + 1, x => f (iterMap f m x)

/-- Finite rooted binary tree for Vaughan Jones's tree-pair representation of `F`. -/
inductive BinTree where
  | leaf : BinTree
  | node : BinTree → BinTree → BinTree

/-- Number of leaves of a binary tree. -/
def leafCount : BinTree → Nat
  | BinTree.leaf => 1
  | BinTree.node l r => leafCount l + leafCount r

/-- Number of internal carets (nodes) of a binary tree. -/
def caretCount : BinTree → Nat
  | BinTree.leaf => 0
  | BinTree.node l r => 1 + caretCount l + caretCount r

/-- Depth of the leftmost leaf of a binary tree. -/
def leftDepth : BinTree → Nat
  | BinTree.leaf => 0
  | BinTree.node l _ => 1 + leftDepth l

/-- Depth of the rightmost leaf of a binary tree. -/
def rightDepth : BinTree → Nat
  | BinTree.leaf => 0
  | BinTree.node _ r => 1 + rightDepth r

/-- List of leaf depths from left to right. -/
def depthList : BinTree → List Nat
  | BinTree.leaf => [0]
  | BinTree.node l r => (depthList l).map (· + 1) ++ (depthList r).map (· + 1)

/-- Insert a caret at the `i`-th leaf from the left (no-op if `i ≥ leafCount T`). -/
def expandLeaf : BinTree → Nat → BinTree
  | BinTree.leaf, 0 => BinTree.node BinTree.leaf BinTree.leaf
  | BinTree.leaf, _ + 1 => BinTree.leaf
  | BinTree.node l r, i =>
    if i < leafCount l then BinTree.node (expandLeaf l i) r
    else BinTree.node l (expandLeaf r (i - leafCount l))

/-- A balanced binary tree-pair diagram `(top, bot)` representing an element of `F` and its
associated Vaughan Jones signed Tait graph. -/
structure TreePair where
  top : BinTree
  bot : BinTree
  balanced : leafCount top = leafCount bot

/-- Signed edge sum `(positive carets) - (negative carets)` of Jones's Tait graph `Γ(top, bot)`. -/
def signedEdgeSum (P : TreePair) : Int :=
  (caretCount P.top : Int) - (caretCount P.bot : Int)

/-- Left abelianization slope `leftDepth top - leftDepth bot`. -/
def leftSlope (P : TreePair) : Int :=
  (leftDepth P.top : Int) - (leftDepth P.bot : Int)

/-- Right abelianization slope `rightDepth top - rightDepth bot`. -/
def rightSlope (P : TreePair) : Int :=
  (rightDepth P.top : Int) - (rightDepth P.bot : Int)

/-- Matching caret stabilization of a tree-pair at leaf index `i < leafCount P.top`. -/
def stabilize (P : TreePair) (i : Nat) (hi : i < leafCount P.top) : TreePair where
  top := expandLeaf P.top i
  bot := expandLeaf P.bot i
  balanced := by
    have h_exp : ∀ (T : BinTree) (j : Nat), j < leafCount T → leafCount (expandLeaf T j) = leafCount T + 1 := by
      intro T
      induction T with
      | leaf =>
        intro j hj
        cases j with
        | zero => rfl
        | succ k => simp [leafCount] at hj
      | node l r ihl ihr =>
        intro j hj
        unfold expandLeaf
        if h : j < leafCount l then
          simp only [h, ↓reduceIte, leafCount]
          rw [ihl j h]
          omega
        else
          simp only [h, ↓reduceIte, leafCount]
          have hr : j - leafCount l < leafCount r := by simp [leafCount] at hj; omega
          rw [ihr (j - leafCount l) hr]
          omega
    rw [h_exp P.top i hi, h_exp P.bot i (P.balanced ▸ hi), P.balanced]

/-- Mod-2 leaf-depth alignment invariant of a tree-pair diagram. -/
def depthParityAligned (P : TreePair) : Prop :=
  ∀ j : Nat, (depthList P.top).getD j 0 % 2 = (depthList P.bot).getD j 0 % 2

/-- Core theorems on Thompson's group `F`, self-similarity, infinite-rank abelian subgroups,
and Vaughan Jones's tree-pair link invariants. -/
theorem main :
    (∀ n w, thompsonXInv n (thompsonX n w) = w) ∧
    (∀ n w, thompsonX n (thompsonXInv n w) = w) ∧
    (∀ k n w, k < n → thompsonXInv k (thompsonX n (thompsonX k w)) = thompsonX (n + 1) w) ∧
    (∃ w : CantorWord, thompsonX 0 (thompsonX 1 w) ≠ thompsonX 1 (thompsonX 0 w)) ∧
    (∀ f g w, embedLeft f (embedRight g w) = embedRight g (embedLeft f w)) ∧
    (∀ n w, embedRight (thompsonX n) w = thompsonX (n + 1) w) ∧
    (∀ j k w, commGen j (commGen k w) = commGen k (commGen j w)) ∧
    (∀ k m, 0 < m → ∃ w : CantorWord, iterMap (commGen k) m w ≠ w) ∧
    (∀ T : BinTree, leafCount T = caretCount T + 1) ∧
    (∀ P : TreePair, signedEdgeSum P = 0) ∧
    (∀ (P : TreePair) (i : Nat) (hi : i < leafCount P.top),
      leafCount (stabilize P i hi).top = leafCount P.top + 1 ∧
      leftSlope (stabilize P i hi) = leftSlope P ∧
      rightSlope (stabilize P i hi) = rightSlope P ∧
      (depthParityAligned P → depthParityAligned (stabilize P i hi))) ∧
    (∀ a b : Int, ∃ P : TreePair, leftSlope P = a ∧ rightSlope P = b) := by
  sorry

end OMA.S_mo_389746
