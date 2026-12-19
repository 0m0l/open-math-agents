import Mathlib.Data.List.Rotate

/-!
Source: https://mathoverflow.net/questions/339522

The disk starts with a triangle. Attach a digon along each of two successive
sides, then attach a triangle along the two sides introduced by the digons.
The planar gluing leaves a digon as the outer boundary. All three vertices
have valence four, and every face has a simple polygonal boundary.

Each suppressed edge of a putative diagram represents a nonempty path of
letter edges. The resulting word on each face must be a cyclic rotation of
the same relator or its inverse. In particular, all four face lengths must
agree. The two triangle perimeters together count all four sides of the two
digons and, in addition, both outer edges.
-/

namespace OMA.S_mo_339522

inductive Vertex
  | left | middle | right
  deriving DecidableEq

inductive Edge
  | leftUpper | leftLower | rightUpper | rightLower | outerUpper | outerLower
  deriving DecidableEq

def Edge.start : Edge → Vertex
  | .leftUpper | .leftLower | .outerUpper | .outerLower => .left
  | .rightUpper | .rightLower => .middle

def Edge.finish : Edge → Vertex
  | .leftUpper | .leftLower => .middle
  | .rightUpper | .rightLower | .outerUpper | .outerLower => .right

structure Dart where
  edge : Edge
  backward : Bool
  deriving DecidableEq

def Dart.start (d : Dart) : Vertex :=
  if d.backward then d.edge.finish else d.edge.start

def Dart.finish (d : Dart) : Vertex :=
  if d.backward then d.edge.start else d.edge.finish

def Dart.reverse (d : Dart) : Dart := ⟨d.edge, !d.backward⟩

def forward (e : Edge) : Dart := ⟨e, false⟩

def backward (e : Edge) : Dart := ⟨e, true⟩

/-- A cyclic walk with distinct edges and distinct vertices. -/
def SimplePolygon (b : List Dart) : Prop :=
  2 ≤ b.length ∧ (b.map Dart.edge).Nodup ∧ (b.map Dart.start).Nodup ∧
    b.map Dart.finish = (b.map Dart.start).rotate 1

/-- A polygonal disk presented by successive gluings along proper boundary arcs.
Each gluing identifies the arc in reverse order and replaces it in the boundary
by a fresh edge. Because the old boundary is simple and the arc is nonempty and
proper, this glues two closed disks along a single closed interval. The fresh
edge has no internal vertices and both its ends are on the gluing arc. Thus each
step preserves planarity, the disk topology, and embedded closed faces. -/
inductive DiskShelling : List (List Dart) → List Dart → Prop
  | single (b : List Dart) (hb : SimplePolygon b) : DiskShelling [b] b
  | attach {fs : List (List Dart)} {before arc after : List Dart} (d : Dart)
      (prior : DiskShelling fs (before ++ arc ++ after))
      (arcNonempty : arc ≠ []) (arcProper : before ++ after ≠ [])
      (fresh : ∀ f, f ∈ fs → d.edge ∉ f.map Dart.edge)
      (face : SimplePolygon (d :: arc.reverse.map Dart.reverse))
      (boundary : SimplePolygon (before ++ (d :: after))) :
      DiskShelling ((d :: arc.reverse.map Dart.reverse) :: fs) (before ++ (d :: after))

def upper : List Dart :=
  [forward .leftUpper, forward .rightUpper, backward .outerUpper]

def leftDigon : List Dart :=
  [forward .leftLower, backward .leftUpper]

def rightDigon : List Dart :=
  [forward .rightLower, backward .rightUpper]

def lower : List Dart :=
  [forward .outerLower, backward .rightLower, backward .leftLower]

def faces : List (List Dart) := [lower, rightDigon, leftDigon, upper]

def outerBoundary : List Dart := [forward .outerLower, backward .outerUpper]

def edges : List Edge :=
  [.leftUpper, .leftLower, .rightUpper, .rightLower, .outerUpper, .outerLower]

def vertexDegree (v : Vertex) : ℕ :=
  (edges.filter fun e => e.start == v || e.finish == v).length

/-- Letters in the free group alphabet, with the sign recorded by a boolean. -/
abbrev Letter (α : Type) := α × Bool

def inverseWord {α : Type} (w : List (Letter α)) : List (Letter α) :=
  w.reverse.map fun x => (x.1, !x.2)

def boundaryWord {α : Type} (words : Edge → List (Letter α)) (b : List Dart) :
    List (Letter α) :=
  b.flatMap fun d => if d.backward then inverseWord (words d.edge) else words d.edge

/-- In any subdivision that comes from a one-relator diagram, a suppressed
edge reads a nonempty word in its chosen direction. The unsubdivided sides of
each polygon read these words or their inverses in cyclic order. -/
def OneRelatorLabeling (α : Type) : Prop :=
  ∃ (words : Edge → List (Letter α)) (relator : List (Letter α)),
    (∀ e, words e ≠ []) ∧
    ∀ f ∈ faces, relator.IsRotated (boundaryWord words f) ∨
      (inverseWord relator).IsRotated (boundaryWord words f)

theorem main :
    DiskShelling faces outerBoundary ∧
    (∀ v : Vertex, vertexDegree v = 4) ∧
    (∀ α : Type, ¬ OneRelatorLabeling α) := by
  sorry

end OMA.S_mo_339522
