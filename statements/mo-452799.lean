import Mathlib

/-! Source: https://mathoverflow.net/questions/452799

In case B for the 3-sphere, can the triangulation of two tetrahedra joined along all four faces
be changed into the doubled four-cycle using ordinary single-face 0–2 and 2–3 moves and their
inverses? Each intermediate tetrahedron must have four distinct vertices, and its face pairings
must join it to other tetrahedra. Parallel dual edges are allowed.

The initial configuration is the double of a tetrahedron. The target is the four-tetrahedron
configuration from cutting two of its paired faces and inserting the two-tetrahedron pillow
along that cut. The target labels below are chosen independently of the initial labels.

The moves record replacements of local balls, with the same gluing on the boundary of the
replacement. For a 2–3 move the ball is the triangular bipyramid on five distinct vertices.
For a single-face 0–2 move, two copies of the cone on the cut face are joined along their
three side faces. This gives a ball with two copies of the cut face on its boundary. Its
apex is fresh. These replacements preserve the underlying manifold of the initial double.
-/
namespace OMA.S_mo_452799

/-- A row lists the opposite vertex and adjacent tetrahedron for each face.
The vertices in the row are in increasing order. Tetrahedron identifiers distinguish copies
with the same four vertices. -/
abbrev Configuration := List (ℕ × List (ℕ × ℕ))

/-- A face is specified by its tetrahedron identifier and its ordered vertex list. -/
abbrev Face := ℕ × List ℕ

/-- A directed face pairing specifies the face and the identifier across it.
The face across it has the same vertex labels, which determine the gluing map. -/
abbrev Gluing := Face × ℕ

def gluings (s : Configuration) : List Gluing :=
  s.flatMap fun (i, row) =>
    let vertices := row.map Prod.fst
    row.map fun (v, j) => ((i, vertices.erase v), j)

def distinctIds : List ℕ → Bool
  | [] => true
  | i :: rest => !(rest.contains i) && distinctIds rest

def orderedVertices : List ℕ → Bool
  | [] => true
  | v :: rest => rest.all (fun w => v < w) && orderedVertices rest

def valid (s : Configuration) : Bool :=
  distinctIds (s.map Prod.fst) &&
  s.all (fun (_, row) =>
    (row.length == 4) && orderedVertices (row.map Prod.fst)) &&
  (gluings s).all (fun ((i, f), j) => (i != j) && (gluings s).contains ((j, f), i))

def tetrahedron (s : Configuration) (i : ℕ) (vertices : List ℕ) : Bool :=
  s.any fun (j, row) => (i == j) && (row.map Prod.fst).isPerm vertices

def joined (s : Configuration) (i : ℕ) (f : List ℕ) (j : ℕ) : Bool :=
  (gluings s).any fun ((source, vertices), dest) =>
    (source == i) && (dest == j) && vertices.isPerm f

/-- Pairings outside the replacement. For a face cut, omit the two directed pairings
at the cut. -/
def outside (s : Configuration) (patch : List ℕ) (cut : List Face := []) : List Gluing :=
  (gluings s).filter fun (face, neighbor) =>
    !(patch.contains face.1 || patch.contains neighbor ||
      cut.any (fun (i, f) => (i == face.1) && f.isPerm face.2))

/-- The boundary triangles of a patch with their exterior attaching faces.
An exterior tetrahedron has at most one face on any given triple of vertex labels. -/
def boundary (s : Configuration) (patch : List ℕ) : List (List ℕ × ℕ) :=
  ((gluings s).filter fun ((i, _), j) => patch.contains i && !(patch.contains j)).map
    fun ((_, f), j) => (f, j)

/-- Replace `abcd, abce` by `abde, acde, bcde`, keeping all six exterior attachments. -/
def twoThree (s t : Configuration) (a b c d e i j k l m : ℕ) : Bool :=
  valid s && valid t &&
  distinctIds [a, b, c, d, e] &&
  tetrahedron s i [a, b, c, d] && tetrahedron s j [a, b, c, e] &&
  joined s i [a, b, c] j &&
  tetrahedron t k [a, b, d, e] && tetrahedron t l [a, c, d, e] &&
  tetrahedron t m [b, c, d, e] &&
  joined t k [a, d, e] l && joined t k [b, d, e] m && joined t l [c, d, e] m &&
  (outside s [i, j]).isPerm (outside t [k, l, m]) &&
  (boundary s [i, j]).isPerm (boundary t [k, l, m])

/-- Cut the single face `abc` between `i` and `j`. Insert `k` and `l` with fresh vertex `x`.
Their three side faces glue to each other and their base faces glue along the cut. -/
def zeroTwo (s t : Configuration) (a b c x i j k l : ℕ) : Bool :=
  let base := [a, b, c]
  valid s && valid t &&
  !(s.any fun (_, row) => (row.map Prod.fst).contains x) &&
  joined s i base j &&
  (k != l) && !([k, l].contains i || [k, l].contains j) &&
  tetrahedron t k [a, b, c, x] && tetrahedron t l [a, b, c, x] &&
  joined t k [a, b, x] l && joined t k [a, c, x] l && joined t k [b, c, x] l &&
  joined t k base i && joined t l base j &&
  (outside s [] [(i, base), (j, base)]).isPerm (outside t [k, l])

inductive Move : Configuration → Configuration → Prop
  | flip {s t a b c d e i j k l m} (h : twoThree s t a b c d e i j k l m = true) :
      Move s t
  | unflip {s t a b c d e i j k l m} (h : twoThree s t a b c d e i j k l m = true) :
      Move t s
  | insert {s t a b c x i j k l} (h : zeroTwo s t a b c x i j k l = true) :
      Move s t
  | remove {s t a b c x i j k l} (h : zeroTwo s t a b c x i j k l = true) :
      Move t s

/-- The two tetrahedra of the initial double. -/
def initial : Configuration :=
  [(0, [(0, 1), (1, 1), (2, 1), (3, 1)]),
   (1, [(0, 0), (1, 0), (2, 0), (3, 0)])]

/-- The doubled cycle `5, 8, 13, 11, 5`, with the face pairings from the two-face cut. -/
def target : Configuration :=
  [(5, [(0, 8), (1, 11), (3, 11), (4, 8)]),
   (8, [(0, 5), (1, 13), (3, 13), (4, 5)]),
   (11, [(0, 13), (1, 5), (3, 5), (4, 13)]),
   (13, [(0, 11), (1, 8), (3, 8), (4, 11)])]

theorem main : Relation.ReflTransGen Move initial target := by
  sorry

end OMA.S_mo_452799
