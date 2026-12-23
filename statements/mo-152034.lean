import Mathlib.Init

/-!
# MathOverflow 152034: Minimal Set of 2-2 Pachner Move Null Sequences on (Nonplanar) Trivalent Graphs

We formalize 2-2 Pachner moves (local associativity flips) and leg-crossing moves
on rooted labeled trivalent trees (`BTree α`), together with null sequences (closed
move sequences) and their decomposition into elementary null sequences:
1. **Planar completeness (Mac Lane Pentagon / Biedenharn–Elliott)**: Every null
   sequence of planar 2-2 Pachner moves decomposes into involutions (orthogonality
   of 6j symbols), disjoint commutativity/naturality, and the 5-step pentagon walk.
2. **Planar minimality**: The pentagon walk is not derivable from involutions and
   commutativity/naturality alone.
3. **Nonplanar completeness (Biedenharn–Elliott + Racah backcoupling)**: On any
   trivalent tree with distinct labeled boundary legs, every null sequence of
   2-2 Pachner moves and leg-crossings decomposes into Pachner involutions,
   leg-crossing involutions, commutativity/naturality, the pentagon walk, and the
   6-step hexagon walk (Racah backcoupling rule).
4. **Nonplanar minimality**: The hexagon walk (Racah backcoupling rule) is not
   derivable from all planar relations together with leg-crossing involution and
   naturality.
-/

namespace OMA.S_mo_152034

/-- Rooted binary trees representing trivalent trees with labeled boundary legs. -/
inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

/-- Left-to-right list of boundary leg labels of a trivalent tree. -/
def leaves {α : Type} : BTree α → List α
  | .leaf a => [a]
  | .node l r => leaves l ++ leaves r

/-- Predicate asserting that all elements in a list are pairwise distinct. -/
def AllDistinct {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → x ≠ y) ∧ AllDistinct xs

/-- A single planar 2-2 Pachner move (local associativity flip) on a trivalent tree. -/
inductive PachnerStep {α : Type} : BTree α → BTree α → Type where
  | assocR (a b c : BTree α) :
      PachnerStep (BTree.node (BTree.node a b) c) (BTree.node a (BTree.node b c))
  | assocL (a b c : BTree α) :
      PachnerStep (BTree.node a (BTree.node b c)) (BTree.node (BTree.node a b) c)
  | left {a a' : BTree α} (b : BTree α) :
      PachnerStep a a' → PachnerStep (BTree.node a b) (BTree.node a' b)
  | right (a : BTree α) {b b' : BTree α} :
      PachnerStep b b' → PachnerStep (BTree.node a b) (BTree.node a b')

/-- A single nonplanar move: either a 2-2 Pachner move or a leg-crossing (`swap`). -/
inductive SymPachnerStep {α : Type} : BTree α → BTree α → Type where
  | assocR (a b c : BTree α) :
      SymPachnerStep (BTree.node (BTree.node a b) c) (BTree.node a (BTree.node b c))
  | assocL (a b c : BTree α) :
      SymPachnerStep (BTree.node a (BTree.node b c)) (BTree.node (BTree.node a b) c)
  | swap (a b : BTree α) :
      SymPachnerStep (BTree.node a b) (BTree.node b a)
  | left {a a' : BTree α} (b : BTree α) :
      SymPachnerStep a a' → SymPachnerStep (BTree.node a b) (BTree.node a' b)
  | right (a : BTree α) {b b' : BTree α} :
      SymPachnerStep b b' → SymPachnerStep (BTree.node a b) (BTree.node a b')

/-- Sequences of elementary moves between trivalent trees. -/
inductive MoveSeq {T : Type} (Step : T → T → Type) : T → T → Type where
  | nil (t : T) : MoveSeq Step t t
  | cons {t1 t2 t3 : T} : Step t1 t2 → MoveSeq Step t2 t3 → MoveSeq Step t1 t3

/-- A one-step move sequence. -/
def singleMove {T : Type} {Step : T → T → Type} {t1 t2 : T} (s : Step t1 t2) :
    MoveSeq Step t1 t2 :=
  .cons s (.nil t2)

/-- Concatenation of move sequences. -/
def seqAppend {T : Type} {Step : T → T → Type} {t1 t2 t3 : T} :
    MoveSeq Step t1 t2 → MoveSeq Step t2 t3 → MoveSeq Step t1 t3
  | .nil _, q => q
  | .cons s p, q => .cons s (seqAppend p q)

/-- Lift a planar move sequence into the left subtree of a node. -/
def mapLeftP {α : Type} {a a' : BTree α} (b : BTree α) :
    MoveSeq PachnerStep a a' → MoveSeq PachnerStep (BTree.node a b) (BTree.node a' b)
  | .nil _ => .nil _
  | .cons s p => .cons (.left b s) (mapLeftP b p)

/-- Lift a planar move sequence into the right subtree of a node. -/
def mapRightP {α : Type} (a : BTree α) {b b' : BTree α} :
    MoveSeq PachnerStep b b' → MoveSeq PachnerStep (BTree.node a b) (BTree.node a b')
  | .nil _ => .nil _
  | .cons s p => .cons (.right a s) (mapRightP a p)

/-- Lift a nonplanar move sequence into the left subtree of a node. -/
def mapLeftS {α : Type} {a a' : BTree α} (b : BTree α) :
    MoveSeq SymPachnerStep a a' → MoveSeq SymPachnerStep (BTree.node a b) (BTree.node a' b)
  | .nil _ => .nil _
  | .cons s p => .cons (.left b s) (mapLeftS b p)

/-- Lift a nonplanar move sequence into the right subtree of a node. -/
def mapRightS {α : Type} (a : BTree α) {b b' : BTree α} :
    MoveSeq SymPachnerStep b b' → MoveSeq SymPachnerStep (BTree.node a b) (BTree.node a b')
  | .nil _ => .nil _
  | .cons s p => .cons (.right a s) (mapRightS a p)

/-- Equivalence of planar 2-2 Pachner move sequences generated by involutions,
disjoint commutativity/naturality, and (when `usePent = true`) the pentagon walk. -/
inductive PlanarEquiv {α : Type} (usePent : Bool) :
    {t1 t2 : BTree α} → MoveSeq PachnerStep t1 t2 → MoveSeq PachnerStep t1 t2 → Prop where
  | refl {t1 t2 : BTree α} (p : MoveSeq PachnerStep t1 t2) :
      PlanarEquiv usePent p p
  | symm {t1 t2 : BTree α} {p q : MoveSeq PachnerStep t1 t2} :
      PlanarEquiv usePent p q → PlanarEquiv usePent q p
  | trans {t1 t2 : BTree α} {p q r : MoveSeq PachnerStep t1 t2} :
      PlanarEquiv usePent p q → PlanarEquiv usePent q r → PlanarEquiv usePent p r
  | congAppend {t1 t2 t3 : BTree α}
      {p1 p2 : MoveSeq PachnerStep t1 t2} {q1 q2 : MoveSeq PachnerStep t2 t3} :
      PlanarEquiv usePent p1 p2 → PlanarEquiv usePent q1 q2 →
      PlanarEquiv usePent (seqAppend p1 q1) (seqAppend p2 q2)
  | congLeft {a a' : BTree α} (b : BTree α)
      {p q : MoveSeq PachnerStep a a'} :
      PlanarEquiv usePent p q → PlanarEquiv usePent (mapLeftP b p) (mapLeftP b q)
  | congRight (a : BTree α) {b b' : BTree α}
      {p q : MoveSeq PachnerStep b b'} :
      PlanarEquiv usePent p q → PlanarEquiv usePent (mapRightP a p) (mapRightP a q)
  | invRL (a b c : BTree α) :
      PlanarEquiv usePent
        (.cons (.assocR a b c) (singleMove (.assocL a b c)))
        (.nil (BTree.node (BTree.node a b) c))
  | invLR (a b c : BTree α) :
      PlanarEquiv usePent
        (.cons (.assocL a b c) (singleMove (.assocR a b c)))
        (.nil (BTree.node a (BTree.node b c)))
  | comm {a a' b b' : BTree α} (s1 : PachnerStep a a') (s2 : PachnerStep b b') :
      PlanarEquiv usePent
        (.cons (.left b s1) (singleMove (.right a' s2)))
        (.cons (.right a s2) (singleMove (.left b' s1)))
  | nat1 {a a' : BTree α} (s : PachnerStep a a') (b c : BTree α) :
      PlanarEquiv usePent
        (.cons (.left c (.left b s)) (singleMove (.assocR a' b c)))
        (.cons (.assocR a b c) (singleMove (.left (BTree.node b c) s)))
  | nat2 (a : BTree α) {b b' : BTree α} (s : PachnerStep b b') (c : BTree α) :
      PlanarEquiv usePent
        (.cons (.left c (.right a s)) (singleMove (.assocR a b' c)))
        (.cons (.assocR a b c) (singleMove (.right a (.left c s))))
  | nat3 (a b : BTree α) {c c' : BTree α} (s : PachnerStep c c') :
      PlanarEquiv usePent
        (.cons (.right (BTree.node a b) s) (singleMove (.assocR a b c')))
        (.cons (.assocR a b c) (singleMove (.right a (.right b s))))
  | pent (h : usePent = true) (a b c d : BTree α) :
      PlanarEquiv usePent
        (.cons (.assocR (BTree.node a b) c d) (singleMove (.assocR a b (BTree.node c d))))
        (.cons (.left d (.assocR a b c))
          (.cons (.assocR a (BTree.node b c) d) (singleMove (.right a (.assocR b c d)))))

/-- Equivalence of nonplanar move sequences generated by Pachner involutions,
leg-crossing involutions, commutativity/naturality, the pentagon walk, and
(when `useHex = true`) the 6-step hexagon walk (Racah backcoupling rule). -/
inductive SymEquiv {α : Type} (useHex : Bool) :
    {t1 t2 : BTree α} → MoveSeq SymPachnerStep t1 t2 → MoveSeq SymPachnerStep t1 t2 → Prop where
  | refl {t1 t2 : BTree α} (p : MoveSeq SymPachnerStep t1 t2) :
      SymEquiv useHex p p
  | symm {t1 t2 : BTree α} {p q : MoveSeq SymPachnerStep t1 t2} :
      SymEquiv useHex p q → SymEquiv useHex q p
  | trans {t1 t2 : BTree α} {p q r : MoveSeq SymPachnerStep t1 t2} :
      SymEquiv useHex p q → SymEquiv useHex q r → SymEquiv useHex p r
  | congAppend {t1 t2 t3 : BTree α}
      {p1 p2 : MoveSeq SymPachnerStep t1 t2} {q1 q2 : MoveSeq SymPachnerStep t2 t3} :
      SymEquiv useHex p1 p2 → SymEquiv useHex q1 q2 →
      SymEquiv useHex (seqAppend p1 q1) (seqAppend p2 q2)
  | congLeft {a a' : BTree α} (b : BTree α)
      {p q : MoveSeq SymPachnerStep a a'} :
      SymEquiv useHex p q → SymEquiv useHex (mapLeftS b p) (mapLeftS b q)
  | congRight (a : BTree α) {b b' : BTree α}
      {p q : MoveSeq SymPachnerStep b b'} :
      SymEquiv useHex p q → SymEquiv useHex (mapRightS a p) (mapRightS a q)
  | invRL (a b c : BTree α) :
      SymEquiv useHex
        (.cons (.assocR a b c) (singleMove (.assocL a b c)))
        (.nil (BTree.node (BTree.node a b) c))
  | invLR (a b c : BTree α) :
      SymEquiv useHex
        (.cons (.assocL a b c) (singleMove (.assocR a b c)))
        (.nil (BTree.node a (BTree.node b c)))
  | swapInv (a b : BTree α) :
      SymEquiv useHex
        (.cons (.swap a b) (singleMove (.swap b a)))
        (.nil (BTree.node a b))
  | comm {a a' b b' : BTree α} (s1 : SymPachnerStep a a') (s2 : SymPachnerStep b b') :
      SymEquiv useHex
        (.cons (.left b s1) (singleMove (.right a' s2)))
        (.cons (.right a s2) (singleMove (.left b' s1)))
  | nat1 {a a' : BTree α} (s : SymPachnerStep a a') (b c : BTree α) :
      SymEquiv useHex
        (.cons (.left c (.left b s)) (singleMove (.assocR a' b c)))
        (.cons (.assocR a b c) (singleMove (.left (BTree.node b c) s)))
  | nat2 (a : BTree α) {b b' : BTree α} (s : SymPachnerStep b b') (c : BTree α) :
      SymEquiv useHex
        (.cons (.left c (.right a s)) (singleMove (.assocR a b' c)))
        (.cons (.assocR a b c) (singleMove (.right a (.left c s))))
  | nat3 (a b : BTree α) {c c' : BTree α} (s : SymPachnerStep c c') :
      SymEquiv useHex
        (.cons (.right (BTree.node a b) s) (singleMove (.assocR a b c')))
        (.cons (.assocR a b c) (singleMove (.right a (.right b s))))
  | swapNatL {a a' : BTree α} (s : SymPachnerStep a a') (b : BTree α) :
      SymEquiv useHex
        (.cons (.left b s) (singleMove (.swap a' b)))
        (.cons (.swap a b) (singleMove (.right b s)))
  | swapNatR (a : BTree α) {b b' : BTree α} (s : SymPachnerStep b b') :
      SymEquiv useHex
        (.cons (.right a s) (singleMove (.swap a b')))
        (.cons (.swap a b) (singleMove (.left a s)))
  | pent (a b c d : BTree α) :
      SymEquiv useHex
        (.cons (.assocR (BTree.node a b) c d) (singleMove (.assocR a b (BTree.node c d))))
        (.cons (.left d (.assocR a b c))
          (.cons (.assocR a (BTree.node b c) d) (singleMove (.right a (.assocR b c d)))))
  | hex (h : useHex = true) (a b c : BTree α) :
      SymEquiv useHex
        (.cons (.assocR a b c) (.cons (.swap a (BTree.node b c)) (singleMove (.assocR b c a))))
        (.cons (.left c (.swap a b))
          (.cons (.assocR b a c) (singleMove (.right b (.swap a c)))))

theorem main :
    (∀ (t : BTree Nat) (p : MoveSeq PachnerStep t t),
      PlanarEquiv true p (.nil t)) ∧
    (∃ (t : BTree Nat) (p : MoveSeq PachnerStep t t),
      AllDistinct (leaves t) ∧ ¬ PlanarEquiv false p (.nil t)) ∧
    (∀ (t : BTree Nat) (p : MoveSeq SymPachnerStep t t),
      AllDistinct (leaves t) → SymEquiv true p (.nil t)) ∧
    (∃ (t : BTree Nat) (p : MoveSeq SymPachnerStep t t),
      AllDistinct (leaves t) ∧ ¬ SymEquiv false p (.nil t)) := by
  sorry

end OMA.S_mo_152034
