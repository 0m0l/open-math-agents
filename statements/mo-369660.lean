import Mathlib

/-!
# Uniform closure of a neighbourhood complex in the tritetragonal tiling

Question 1 asks whether the stated border-identification procedure can succeed
on the original 36-vertex patch. We consider both an arbitrary single-vertex
first step and the three-vertex first step shown in the post. Both directions
and every starting position on the existing border are allowed.

The virtual arc includes the pale-green positions in the second figure. A pale
square corner needs no new edge to a complemented vertex, and its two sides
are still edges of the arc that is identified with the old border. The old and
new polygons on each identified edge must be successive faces at its endpoint
in any completed map, with one triangle and one square in the cyclic vertex
figure. The theorem rules out that necessary condition before any later step.

Source https://mathoverflow.net/questions/369660
Patch https://i.sstatic.net/Bc7Ai.png
Pictured first complement https://i.sstatic.net/HQgZh.png
-/

namespace OMA.S_mo_369660

inductive Tile where
  | triangle | square
  deriving DecidableEq

abbrev Boundary := Fin 28

def advance (forward : Bool) (v : Boundary) : Boundary :=
  ⟨(v.val + (if forward then 1 else 27)) % 28, Nat.mod_lt _ (by decide)⟩

def walk (forward : Bool) (v : Boundary) : ℕ → Boundary
  | 0 => v
  | n + 1 => advance forward (walk forward v n)

def sideVertex (side offset : ℕ) : ℕ :=
  (7 * side + offset) % 28

def sideFaces (side left middle right : ℕ) : List (List ℕ) :=
  let b := sideVertex side
  [[b 0, b 1, left, sideVertex ((side + 3) % 4) 6],
   [b 1, b 2, left], [b 2, b 3, middle, left],
   [b 3, b 4, middle], [b 4, b 5, right, middle],
   [b 5, b 6, right]]

-- Boundary labels start at the upper left and increase clockwise.
-- Red vertices 28 through 35 are in row order, left to right.
def patchFaces : List (List ℕ) :=
  sideFaces 0 28 29 30 ++ sideFaces 1 30 32 35 ++
  sideFaces 2 35 34 33 ++ sideFaces 3 33 31 28 ++
  [[28, 29, 31], [29, 30, 32], [32, 35, 34], [34, 33, 31],
   [29, 32, 34, 31]]

-- Virtual vertices 36 through 48 follow the green arc from
-- the upper-left end of the pictured fan to its lower-right end.
def picturedFaces : List (List ℕ) :=
  [[7, 6, 36], [7, 36, 37, 38], [7, 38, 39], [7, 39, 40, 41], [7, 41, 8],
   [8, 41, 42, 43], [8, 43, 44], [8, 44, 45, 9],
   [9, 45, 46], [9, 46, 47, 48], [9, 48, 10]]

def usesEdge (a b : ℕ) (face : List ℕ) : Bool :=
  (face.zip (face.drop 1 ++ face.take 1)).any fun edge =>
    (edge.1 == a && edge.2 == b) || (edge.1 == b && edge.2 == a)

def tileOf (face : List ℕ) : Tile :=
  if face.length == 3 then Tile.triangle else Tile.square

def incidentTiles (faces : List (List ℕ)) (a b : ℕ) : List Tile :=
  (faces.filter (usesEdge a b)).map tileOf

def uniqueTile (faces : List (List ℕ)) (a b : ℕ) : Option Tile :=
  match incidentTiles faces a b with
  | [tile] => some tile
  | _ => none

def incidentPatchFaces (v : Boundary) : List (List ℕ) :=
  patchFaces.filter fun face => face.contains v.val

def boundaryTag (v : Boundary) : Option Tile :=
  uniqueTile patchFaces v.val (advance true v).val

def edgeTag (forward : Bool) (v : Boundary) : Option Tile :=
  boundaryTag (if forward then v else advance false v)

def oldWedge (v : Boundary) : Option (List Tile) :=
  match (incidentPatchFaces v).length with
  | 1 => do return [← boundaryTag v]
  | 2 => do return [← boundaryTag (advance false v), ← boundaryTag v]
  | _ => none

def vertexWord (triangleFirst : Bool) : List Tile :=
  if triangleFirst then [.triangle, .square, .triangle, .square, .triangle, .square]
  else [.square, .triangle, .square, .triangle, .square, .triangle]

/-- A triangle contributes one outside edge and a square contributes two.
The first and last outside edges lead to old neighbours of the chosen vertex. -/
def virtualArc (fan : List Tile) : List Tile :=
  let outside := fan.flatMap fun tile =>
    match tile with
    | .triangle => [Tile.triangle]
    | .square => [Tile.square, Tile.square]
  (outside.drop 1).take (outside.length - 2)

def singleArc (wedge : List Tile) (triangleFirst : Bool) : List Tile :=
  virtualArc ((vertexWord triangleFirst).drop wedge.length)

def picturedArc : Option (List Tile) :=
  (List.range 12).mapM fun n => uniqueTile picturedFaces (36 + n) (37 + n)

def corner (triangleFirst : Bool) (i : Fin 6) : Tile :=
  if triangleFirst == (i.val % 2 == 0) then .triangle else .square

def nextCorner (i : Fin 6) : Fin 6 :=
  ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩

/-- After the arc is identified with existing boundary edges, at each shared
edge the two attached polygon corners must occur consecutively at its first
vertex in the closed map. Such a vertex link has cyclic word (3.4)^3. -/
def FitsClosedLinks (arc : List Tile) (forward : Bool) (start : Boundary) : Prop :=
  ∀ j : Fin arc.length, ∃ triangleFirst : Bool, ∃ i : Fin 6,
    some (corner triangleFirst i) = edgeTag forward (walk forward start j.val) ∧
      corner triangleFirst (nextCorner i) = arc.get j

theorem main :
    (∀ v : Boundary, ∃ wedge : List Tile,
      oldWedge v = some wedge ∧
      (∃ triangleFirst : Bool, (vertexWord triangleFirst).take wedge.length = wedge) ∧
      ∀ triangleFirst forward : Bool, ∀ start : Boundary,
        (vertexWord triangleFirst).take wedge.length = wedge →
        ¬ FitsClosedLinks (singleArc wedge triangleFirst) forward start) ∧
    (∃ arc : List Tile, picturedArc = some arc ∧
      ∀ forward : Bool, ∀ start : Boundary, ¬ FitsClosedLinks arc forward start) := by
  sorry

end OMA.S_mo_369660
