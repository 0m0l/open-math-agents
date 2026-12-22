import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.UnitInterval

/-!
# The braid index of the exceptional Type 3 pretzel links

Diao, Ernst and Hetyei, Part II, Definition 1.1 and Conjecture 7.2.
Source: https://arxiv.org/pdf/2407.00238v1
The standard diagram and Type 3 are defined in Part I, Definitions 1.1–1.2,
https://arxiv.org/pdf/2403.14094.
Credit: @samuelmichelich

We use oriented tame links and polygonal diagrams. The braid index is the
minimum number of oriented Seifert circles over diagrams, by Yamada's
theorem (Part II, reference [15]). Every order of the prescribed strips is
allowed. The horizontal exterior strands determine the Type 3 condition.
-/

namespace OMA.S_arxiv_2407_00238

abbrev Space := Fin 3 → ℝ

/-- Every orbit of the successor permutation is an oriented component. -/
structure PolygonalLink (n : ℕ) where
  vertex : Fin n → Space
  next : Equiv.Perm (Fin n)

def PolygonalLink.point {n : ℕ} (L : PolygonalLink n) (i : Fin n) (t : ℝ) : Space :=
  (1 - t) • L.vertex i + t • L.vertex (L.next i)

abbrev Position (n : ℕ) := Fin n × Set.Ico (0 : ℝ) 1

/-- Half-open edges count every vertex exactly once. -/
def PolygonalLink.atPosition {n : ℕ} (L : PolygonalLink n) (p : Position n) : Space :=
  L.point p.1 p.2

def PolygonalLink.embedded {n : ℕ} (L : PolygonalLink n) : Prop :=
  0 < n ∧ Function.Injective L.atPosition

def PolygonalLink.carrier {n : ℕ} (L : PolygonalLink n) : Set Space :=
  Set.range L.atPosition

def projectsTogether (p q : Space) : Prop := p 0 = q 0 ∧ p 1 = q 1

def PolygonalLink.edgeVector {n : ℕ} (L : PolygonalLink n) (i : Fin n) : Space :=
  L.vertex (L.next i) - L.vertex i

def planarDet (a b : Space) : ℝ := a 0 * b 1 - a 1 * b 0

/-- The listed crossings are all and only the double points of the projection.
Each lies strictly inside two transverse edges. The true branch passes over the false branch. -/
structure Diagram (n m : ℕ) where
  link : PolygonalLink n
  embedded : link.embedded
  branch : Fin m → Bool → Position n
  distinctBranches : Function.Injective (Function.uncurry branch)
  interiorBranch : ∀ (c : Fin m) (over : Bool), 0 < ((branch c over).2 : ℝ)
  transverse : ∀ c, planarDet (link.edgeVector (branch c true).1)
    (link.edgeVector (branch c false).1) ≠ 0
  doublePoint : ∀ c, projectsTogether (link.atPosition (branch c true))
    (link.atPosition (branch c false))
  overAbove : ∀ c, link.atPosition (branch c false) 2 < link.atPosition (branch c true) 2
  allDoublePoints : ∀ p q : Position n, p ≠ q →
    projectsTogether (link.atPosition p) (link.atPosition q) →
      ∃ (c : Fin m) (over : Bool), p = branch c over ∧ q = branch c (!over)

/-- The Seifert smoothing graph has one vertex for each polygon vertex and four ends at every crossing.
The booleans at a crossing pick the overpassing branch and the forward ray, respectively. -/
abbrev StateVertex (n m : ℕ) := Fin n ⊕ (Fin m × Bool × Bool)

/-- The lower endpoint of an interval along an edge uses its forward ray. The upper
endpoint uses its backward ray. Polygon vertices link to the two incident intervals. -/
def Diagram.isEndpoint {n m : ℕ} (D : Diagram n m)
    (i : Fin n) (lower : Bool) (t : ℝ) : StateVertex n m → Prop
  | .inl v =>
      if lower then v = i ∧ t = 0 else v = D.link.next i ∧ t = 1
  | .inr (c, over, forward) =>
      (D.branch c over).1 = i ∧ (D.branch c over).2.val = t ∧ forward = lower

def Diagram.sameInterval {n m : ℕ} (D : Diagram n m) (a b : StateVertex n m) : Prop :=
  ∃ (i : Fin n) (s t : ℝ), s < t ∧ D.isEndpoint i true s a ∧ D.isEndpoint i false t b ∧
    ∀ (c : Fin m) (over : Bool), (D.branch c over).1 = i →
      (D.branch c over).2.val ∉ Set.Ioo s t

/-- Link orientations are transported by the final ambient map. Along any
portion of a source edge mapping into one target edge, its parameter increases. -/
def OrientedIsotopic {n m : ℕ} (P : PolygonalLink n) (Q : PolygonalLink m) : Prop :=
  ∃ H : unitInterval → (Space ≃ₜ Space),
    Continuous (fun tx : unitInterval × Space => H tx.1 tx.2) ∧
    Continuous (fun tx : unitInterval × Space => (H tx.1).symm tx.2) ∧
    (∀ x, H 0 x = x) ∧ H 1 '' P.carrier = Q.carrier ∧
    ∀ (i : Fin n) (j : Fin m) (s t u v : ℝ),
      0 ≤ s → s < t → t ≤ 1 → u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      H 1 (P.point i s) = Q.point j u → H 1 (P.point i t) = Q.point j v →
      H 1 '' segment ℝ (P.point i s) (P.point i t) ⊆
        segment ℝ (Q.vertex j) (Q.vertex (Q.next j)) → u < v

/-- The oriented smoothing connects the incoming ray on one strand to the
outgoing ray on the other strand. -/
def Diagram.seifertAdj {n m : ℕ} (D : Diagram n m) (a b : StateVertex n m) : Prop :=
  D.sameInterval a b ∨ ∃ (c : Fin m) (forward : Bool),
    a = .inr (c, true, forward) ∧ b = .inr (c, false, !forward)

noncomputable def Diagram.seifertCircles {n m : ℕ} (D : Diagram n m) : ℕ :=
  Nat.card (Quot D.seifertAdj)

/-- Yamada's diagrammatic characterization of the oriented braid index. -/
noncomputable def braidIndex {n : ℕ} (P : PolygonalLink n) : ℕ :=
  sInf {b | ∃ (j k : ℕ) (D : Diagram j k), OrientedIsotopic P D.link ∧ D.seifertCircles = b}

def cart (x y z : ℝ) : Space := ![x, y, z]

def lane (strip : ℕ) (right : Bool) : ℝ :=
  4 * (strip : ℝ) + if right then 1 else 0

/-- A strip has a signed crossing count and a flag for parallel orientations. -/
abbrev Strip := Bool × ℤ

noncomputable def stripHeight (crossings level : ℕ) : ℝ :=
  1 - (level : ℝ) / (2 * (crossings : ℝ) + 1)

/-- For downward parallel strands, the right-to-left overpass is positive.
Reversing one strand reverses the oriented crossing sign. -/
def leftOver (spec : Strip) : Bool := decide (spec.1 ≠ decide (0 < spec.2))

noncomputable def stripLevel (j : ℕ) (spec : Strip) (level : ℕ) (right : Bool)
    (depth : ℝ) : Space :=
  cart (lane j right) (stripHeight spec.2.natAbs level) depth

def strandDepth (spec : Strip) (right : Bool) : ℝ :=
  if right = !leftOver spec then 1 else -1

/-- Each half twist is two crossing diagonals at different depths. The links
between the levels, including the entry and exit, stay in a single lane. -/
def stripCarrier (j : ℕ) (spec : Strip) : Set Space :=
  let r := spec.2.natAbs
  (⋃ b : Bool,
    segment ℝ (stripLevel j spec 0 b 0) (stripLevel j spec 1 b (strandDepth spec b))) ∪
  (⋃ k : Fin r, ⋃ b : Bool,
    segment ℝ (stripLevel j spec (2 * k.val + 1) b (strandDepth spec b))
      (stripLevel j spec (2 * k.val + 2) (!b) (strandDepth spec b))) ∪
  (⋃ k : Fin (r - 1), ⋃ b : Bool,
    segment ℝ (stripLevel j spec (2 * k.val + 2) b (strandDepth spec (!b)))
      (stripLevel j spec (2 * k.val + 3) b (strandDepth spec b))) ∪
  (⋃ b : Bool,
    segment ℝ (stripLevel j spec (2 * r) b (strandDepth spec (!b)))
      (stripLevel j spec (2 * r + 1) b 0))

def outsideTop (n : ℕ) (right : Bool) : Space :=
  cart (if right then lane (n - 1) true else 0) 2 0

def outsideBottom (n : ℕ) (right : Bool) : Space :=
  cart (if right then lane (n - 1) true else 0) (-1) 0

/-- The Montesinos closure joins consecutive strips at the same height.
The exterior top and bottom connections close the first and last strips. -/
def pretzelCarrier (strips : List Strip) : Set Space :=
  let n := strips.length
  (⋃ j : Fin n, stripCarrier j.val (strips.get j)) ∪
  (⋃ j : Fin (n - 1),
    segment ℝ (cart (lane j.val true) 1 0) (cart (lane (j.val + 1) false) 1 0) ∪
    segment ℝ (cart (lane j.val true) 0 0) (cart (lane (j.val + 1) false) 0 0)) ∪
  (segment ℝ (outsideTop n true) (outsideTop n false)) ∪
  (segment ℝ (outsideBottom n true) (outsideBottom n false)) ∪
  (⋃ b : Bool,
    segment ℝ (outsideTop n b) (cart (if b then lane (n - 1) true else 0) 1 0) ∪
    segment ℝ (outsideBottom n b) (cart (if b then lane (n - 1) true else 0) 0 0))

/-- The polygon traverses a nondegenerate portion of the indicated directed segment. -/
def follows {n : ℕ} (P : PolygonalLink n) (a b : Space) : Prop :=
  ∃ (i : Fin n) (s t u v : ℝ),
    0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ 0 < u ∧ u < v ∧ v < 1 ∧
    P.point i s = (1 - u) • a + u • b ∧ P.point i t = (1 - v) • a + v • b

def pointsDown {n : ℕ} (P : PolygonalLink n) (j : ℕ) (spec : Strip) (right : Bool) : Prop :=
  follows P (stripLevel j spec 0 right 0)
    (stripLevel j spec 1 right (strandDepth spec right))

/-- Type 3 means the two exterior strands belong to a single Seifert circle. -/
def IsTypeThree {v c : ℕ} (D : Diagram v c) (strips : List Strip) : Prop :=
  ∃ i j : Fin v,
    D.link.vertex i = outsideTop strips.length false ∧
    D.link.vertex j = outsideBottom strips.length false ∧
    Relation.EqvGen D.seifertAdj (.inl i) (.inl j)

/-- Every oriented standard diagram with the prescribed multiset of strips is used. -/
def IsPretzelDiagram {v c : ℕ} (D : Diagram v c) (spec : List Strip) : Prop :=
  ∃ strips : List Strip,
    strips.Perm spec ∧
    (∀ s ∈ strips, s.2 ≠ 0) ∧
    D.link.carrier = pretzelCarrier strips ∧
    follows D.link (outsideTop strips.length true) (outsideTop strips.length false) ∧
    (∀ i : Fin strips.length,
      (pointsDown D.link i.val (strips.get i) false ↔
        pointsDown D.link i.val (strips.get i) true) ↔ (strips.get i).1 = true) ∧
    IsTypeThree D strips

def AllBraidIndex (strips : List Strip) (b : ℕ) : Prop :=
  ∀ (v c : ℕ) (D : Diagram v c), IsPretzelDiagram D strips → braidIndex D.link = b

def positiveEvenStrips (a : List ℕ) : List Strip :=
  a.map fun k => (false, 2 * (k : ℤ))

def mirrorStrips (s : List Strip) : List Strip :=
  s.map fun strip => (strip.1, -strip.2)

def largerFamily (m : ℕ) (a : List ℕ) : List Strip :=
  [(true, (m : ℤ)), (true, -((m : ℤ) + 1))] ++ positiveEvenStrips a

def exceptionalFamily (a : List ℕ) : List Strip :=
  [(true, 1), (true, -3)] ++ positiveEvenStrips (a ++ [2, 1])

/-- Conjecture 7.2, including the two families with reversed crossing signs. -/
theorem main :
    (∀ (m : ℕ) (a : List ℕ), 1 < m → (∀ k ∈ a, 1 < k) → (∃ k ∈ a, k ≤ m) →
      AllBraidIndex (largerFamily m a) (2 + a.sum) ∧
      AllBraidIndex (mirrorStrips (largerFamily m a)) (2 + a.sum)) ∧
    (∀ a : List ℕ, (∀ k ∈ a, 2 ≤ k) →
      AllBraidIndex (exceptionalFamily a) (1 + (a ++ [2, 1]).sum) ∧
      AllBraidIndex (mirrorStrips (exceptionalFamily a)) (1 + (a ++ [2, 1]).sum)) := by
  sorry

end OMA.S_arxiv_2407_00238
