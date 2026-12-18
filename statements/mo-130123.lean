import Mathlib

/-!
# A Thompson group reformulation of dynamic optimality for splay trees

Source: https://mathoverflow.net/questions/130123/splay-trees-and-thompsons-group-f

Scope: the main question asks for a reformulation of the dynamic optimality
conjecture in terms of Thompson's group F. This statement concerns successful
searches in a fixed set of keys. The left side is the pointer-model conjecture
for bottom-up splaying. The right side compares the same costs for states in
F, using the concrete realization by prefix substitutions of binary streams.

An addressed generator replaces the prefixes 00, 01, 1 by 0, 10, 11 within its
specified cylinder. A fixed input tree is the common source of tree pairs. A
request is marked by the corresponding leaf boundary; the group element sends
this marked stream to the position of that key in the current tree. Parent and
child navigation are changes in the address of the mark. The offline comparator
charges pointer moves, rotations incident to the pointer, and reads, and starts
each request at the root. Splay charges the usual search depth, the same number
of rotations, and one read. These cost conventions allow the standard uniform
additive initialization allowance proportional to the number of keys.
-/

namespace OMA.S_mo_130123

abbrev Stream := ℕ → Bool

abbrev Shape := BinaryTree Unit

def consBit (b : Bool) (s : Stream) : Stream
  | 0 => b
  | n + 1 => s n

def tail (s : Stream) : Stream := fun n => s (n + 1)

def splitBit : Stream ≃ Stream ⊕ Stream where
  toFun s := if s 0 = false then .inl (tail s) else .inr (tail s)
  invFun := Sum.elim (consBit false) (consBit true)
  left_inv s := by
    have hstream : consBit (s 0) (tail s) = s := by
      funext n
      cases n <;> rfl
    cases h : s 0 <;> simpa [h] using hstream
  right_inv s := by
    rcases s with s | s <;> rfl

abbrev node (l r : Shape) : Shape := .node () l r

/-- A stream is the index of its containing leaf cylinder, together with its tail. -/
def codec : (t : Shape) → Stream ≃ Fin t.numLeaves × Stream
  | .nil =>
    { toFun := fun s => (⟨0, Nat.zero_lt_one⟩, s)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun (i, s) => Prod.ext (Fin.ext (by have := i.isLt; simp_all)) rfl }
  | .node _ l r =>
    splitBit.trans ((Equiv.sumCongr (codec l) (codec r)).trans
      ((Equiv.sumProdDistrib (Fin l.numLeaves) (Fin r.numLeaves) Stream).symm.trans
        (Equiv.prodCongr finSumFinEquiv (Equiv.refl Stream))))

/-- Replace a leaf prefix by the leaf of the same order in the output tree. -/
def treePair (T U : Shape) (h : T.numLeaves = U.numLeaves) : Equiv.Perm Stream :=
  (codec T).trans ((Equiv.prodCongr (finCongr h) (Equiv.refl Stream)).trans (codec U).symm)

def rootAssociator : Equiv.Perm Stream :=
  treePair (node (node .nil .nil) .nil) (node .nil (node .nil .nil)) (by decide)

/-- Apply a prefix permutation only inside the half selected by `b`. -/
def focus (b : Bool) (g : Equiv.Perm Stream) : Equiv.Perm Stream :=
  splitBit.trans ((if b then Equiv.sumCongr (Equiv.refl Stream) g
    else Equiv.sumCongr g (Equiv.refl Stream)).trans splitBit.symm)

def atAddress : List Bool → Equiv.Perm Stream
  | [] => rootAssociator
  | b :: rest => focus b (atAddress rest)

/-- Orientation `((L,M),R) → (L,(M,R))`, at the indicated binary address. -/
inductive RightRotation : List Bool → Shape → Shape → Prop
  | top (L M R : Shape) : RightRotation [] (node (node L M) R) (node L (node M R))
  | left {p : List Bool} {L L' : Shape} (R : Shape) : RightRotation p L L' →
      RightRotation (false :: p) (node L R) (node L' R)
  | right {p : List Bool} {R R' : Shape} (L : Shape) : RightRotation p R R' →
      RightRotation (true :: p) (node L R) (node L R')

def allZeros : Stream := fun _ => false

def keyPoint (T : Shape) (j : Fin T.numLeaves) : Stream :=
  (codec T).symm (j, allZeros)

/-- The nonterminating binary address of the splitting boundary at a node. -/
def boundary : List Bool → Stream
  | [] => consBit true allZeros
  | b :: p => consBit b (boundary p)

/-- Addresses of internal nodes in the complete or empty binary shape. -/
def internalAddresses : Shape → Set (List Bool)
  | .nil => ∅
  | .node _ L R => insert [] ((List.cons false) '' internalAddresses L ∪
      (List.cons true) '' internalAddresses R)

/-- Thompson's prefix-permutation generators, with their actual action on streams. -/
def thompsonF : Subgroup (Equiv.Perm Stream) := Subgroup.closure (Set.range atAddress)

abbrev FixedShape (R : Shape) := {T : Shape // R.numLeaves = T.numLeaves}

def shapeElement (R : Shape) (T : FixedShape R) : Equiv.Perm Stream :=
  treePair R T.val T.property

abbrev GroupShape (R : Shape) := {f : thompsonF // f.val ∈ Set.range (shapeElement R)}

abbrev Key (R : Shape) := {i : Fin R.numLeaves // i.val ≠ 0}

def treeAddress (R : Shape) (T : FixedShape R) (j : Key R) (a : List Bool) : Prop :=
  a ∈ internalAddresses T.val ∧ boundary a = keyPoint T.val (finCongr T.property j.val)

def groupAddress (R : Shape) (f : GroupShape R) (j : Key R) (a : List Bool) : Prop :=
  boundary a = f.val.val (keyPoint R j.val)

def groupHasNode (R : Shape) (f : GroupShape R) (a : List Bool) : Prop :=
  ∃ j : Key R, groupAddress R f j a

def groupRightRotation (R : Shape) (a : List Bool) (f g : GroupShape R) : Prop :=
  groupHasNode R f a ∧ groupHasNode R f (a ++ [false]) ∧
    g.val.val = f.val.val.trans (atAddress a)

def groupLeftRotation (R : Shape) (a : List Bool) (f g : GroupShape R) : Prop :=
  groupHasNode R f a ∧ groupHasNode R f (a ++ [true]) ∧
    g.val.val = f.val.val.trans (atAddress a).symm

/-- The two inputs to the cost semantics are the native tree operations and the
concrete operations on the fixed-size set of elements of Thompson's group. -/
structure Machine (R : Shape) where
  State : Type
  address : State → Key R → List Bool → Prop
  rotate : State → State → List Bool → Bool → Prop

abbrev treeMachine (R : Shape) : Machine R where
  State := FixedShape R
  address := treeAddress R
  rotate T U a b := if b then RightRotation a U.val T.val else RightRotation a T.val U.val

abbrev thompsonMachine (R : Shape) : Machine R where
  State := GroupShape R
  address := groupAddress R
  rotate T U a b := if b then groupLeftRotation R a T U else groupRightRotation R a T U

def adjacentAddresses (p q : List Bool) : Prop := ∃ b : Bool, p ++ [b] = q ∨ q ++ [b] = p

def chargedStep {R : Shape} (W : Machine R) (x y : W.State × Key R) : Prop :=
  (x.1 = y.1 ∧ ∃ p q : List Bool,
    W.address x.1 x.2 p ∧ W.address y.1 y.2 q ∧ adjacentAddresses p q) ∨
  (x.2 = y.2 ∧ ∃ (p : List Bool) (b : Bool),
    (W.address x.1 x.2 p ∨ W.address x.1 x.2 (p ++ [b])) ∧
    W.rotate x.1 y.1 p b)

def Execution {R : Shape} (W : Machine R) :
    ℕ → (W.State × Key R) → (W.State × Key R) → Prop
  | 0, x, y => x = y
  | n + 1, x, z => ∃ y, chargedStep W x y ∧ Execution W n y z

/-- Every request begins with a free reset to the root and ends in one charged read. -/
def Serves {R : Shape} (W : Machine R) : List (Key R) → W.State → W.State → ℕ → Prop
  | [], x, y, cost => x = y ∧ cost = 0
  | j :: js, x, z, cost => ∃ (k : Key R) (y : W.State) (n m : ℕ),
      W.address x k [] ∧ Execution W n (x, k) (y, j) ∧
      Serves W js y z m ∧ cost = 1 + n + m

/-- One zig-zig round when the directions agree, or zig-zag when they differ. -/
def splayDouble {R : Shape} (W : Machine R) (j : Key R) (x z : W.State) : Prop :=
  ∃ (p : List Bool) (a b : Bool) (y : W.State), W.address x j (p ++ [a, b]) ∧
    (if a = b then W.rotate x y p a else W.rotate x y (p ++ [a]) b) ∧ W.rotate y z p a

/-- Rotation count of the standard bottom-up splaying rule. -/
inductive SplayAccess {R : Shape} (W : Machine R) (j : Key R) : W.State → W.State → ℕ → Prop
  | atRoot {x} : W.address x j [] → SplayAccess W j x x 0
  | zig {x y} {b : Bool} : W.address x j [b] → W.rotate x y [] b → SplayAccess W j x y 1
  | double {x y z} {n : ℕ} : splayDouble W j x y → SplayAccess W j y z n →
      SplayAccess W j x z (n + 2)

/-- For bottom-up splaying the search depth equals the rotation count, so a
request has one read, as many edge traversals as rotations, and the rotations. -/
def SplayRun {R : Shape} (W : Machine R) : List (Key R) → W.State → W.State → ℕ → Prop
  | [], x, y, cost => x = y ∧ cost = 0
  | j :: js, x, z, cost => ∃ (y : W.State) (n m : ℕ),
      SplayAccess W j x y n ∧ SplayRun W js y z m ∧ cost = 1 + 2 * n + m

def DynamicOptimality {R : Shape} (W : Machine R) (a b : ℕ) : Prop :=
  ∀ (requests : List (Key R)) (initial splayFinal offlineFinal : W.State) (splayCost offlineCost : ℕ),
    SplayRun W requests initial splayFinal splayCost →
    Serves W requests initial offlineFinal offlineCost →
    splayCost ≤ a * offlineCost + b * R.numNodes

theorem main :
    (∃ C K : ℕ, ∀ R : Shape, DynamicOptimality (treeMachine R) C K) ↔
    (∃ C K : ℕ, ∀ R : Shape, DynamicOptimality (thompsonMachine R) C K) := by
  sorry

end OMA.S_mo_130123
