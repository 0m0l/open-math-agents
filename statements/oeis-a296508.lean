import Mathlib

/-! # Ordered peak charges of the symmetric representation of sigma

Omar E. Pol, https://oeis.org/A296508 and https://oeis.org/A280850.
The outer/inner paths use A237593 and the unit-layer dissection uses A279387.
The octant-coordinate and stack definitions adapt the checked A351824
formalization, https://github.com/lefttosolve2/open-math-agents/pull/70990.
-/

namespace OMA.S_oeis_a296508

abbrev tri (j : ℕ) := j*(j+1)/2

/-- All positive consecutive partitions of length j and sum at most n, counted
by their smallest part u+1. These are the remaining lengths A235791(n,j)
of Pol's octant boundary path. -/
def side (n j : ℕ) := if j*(j+1)/2 ≤ n then 1+(n-j*(j+1)/2)/j else 0

abbrev retained (n j : ℕ) : Prop := j*(j+1)/2 ≤ n ∧ j∣n-j*(j+1)/2

/-- In the orientation of A237593 that begins vertically, each odd leg j spans diagonal indices side(n,j+1) through side(n,j)-1.
The even legs are horizontal. This sums the vertical movement from
the outside axis to the diagonal slice q units from the center. -/
def pathX (n nlegs q : ℕ) : ℤ :=
  ∑ i ∈ Finset.range nlegs, if i%2=0 then
    ((side n (i+1)-q : ℕ) : ℤ)-((side n (i+2)-q : ℕ) : ℤ) else 0

/-- Difference of the vertical coordinates of the two boundaries at the
same diagonal slice; the vertical coordinates differ by the same amount. -/
def width (n q : ℕ) : ℤ := pathX n n q - pathX (n-1) n q

/-- Diagonal columns of the consecutive unit layer born at the outside boundary
of leg j, measured towards the center within the left octant. -/
def runCells (n j : ℕ) : Finset ℕ := (Finset.range (side n j)).filter fun q =>
  ∀ z ∈ Finset.Ico q (side n j), width n (side n j)<width n z

/-- Active odd labels in the numeric pairing algorithm, nearest first. -/
def openLabels (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => if retained n (j+1) then
      if j%2=0 then (j+1)::openLabels n j else (openLabels n j).tail else openLabels n j

/-- First removal of the odd label, or n+1 when it survives. -/
noncomputable def partner (n j : ℕ) : ℕ :=
  sInf {e : ℕ | j<e ∧ (e=n+1 ∨ j∉openLabels n e)}

/-- Number of steps of the original double staircase; inactive labels have none. -/
def stairs (n j : ℕ) := if retained n j then 2*side n j-1 else 0

def labels (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter fun j => j%2=1 ∧ retained n j

end OMA.S_oeis_a296508

namespace OMA.S_oeis_a296508
def legs (n : ℕ) := Nat.findGreatest (fun j => tri j ≤ n) n
def legList (n : ℕ) := List.range' 1 (legs n)
def oddLegs (n : ℕ) := (legList n).filter (fun j => j%2=1)
def evenLegs (n : ℕ) := (legList n).filter (fun j => j%2=0)
end OMA.S_oeis_a296508

namespace OMA.S_oeis_a296508

/-- An edge in diagonal coordinates. The horizontal coordinate increases from
`-n` to `n`. The height change is positive on an upstep and negative on a
downstep. The A237593 run lengths on the first half are differences of the
remaining lengths `side n j`; the second half reflects those same edges. -/
structure BoundaryEdge where
  startCol : ℤ
  endCol : ℤ
  rise : ℤ

def leftEdge (n j : ℕ) : BoundaryEdge :=
  let a : ℤ := side n j
  let b : ℤ := side n (j+1)
  ⟨-a, -b, if j%2=1 then a-b else b-a⟩

def mirrorEdge (s : BoundaryEdge) : BoundaryEdge :=
  ⟨-s.endCol, -s.startCol, -s.rise⟩

def boundaryEdges (n : ℕ) : List BoundaryEdge :=
  let left := (legList n).map (leftEdge n)
  left ++ left.reverse.map mirrorEdge

/-- The endpoint of every upward run of the full Dyck boundary, read in walk
order. Its next run turns down at that vertex. -/
def peaks (n : ℕ) : List ℤ :=
  ((boundaryEdges n).filter (fun s => decide (0 < s.rise))).map BoundaryEdge.endCol

end OMA.S_oeis_a296508

namespace OMA.S_oeis_a296508
open Finset
/-- The left and reflected right cells of a one-cell-thick layer, indexed by
their signed diagonal column. The center is a single column numbered zero. -/
def leftWing (s : Finset ℕ) : Finset ℤ := s.image (fun q : ℕ => -(q:ℤ))
def rightWing (s : Finset ℕ) : Finset ℤ := s.image (fun q : ℕ => (q:ℤ))
def pieces (s : Finset ℕ) : List (Finset ℤ) :=
  if 0 ∈ s then [leftWing s ∪ rightWing s] else [leftWing s, rightWing s]

/-- Positions traversed by a horizontal or vertical leg where the width of the
strip increases. These give the outer ends of the new unit layers. -/
def geometricBirths (n : ℕ) : Finset ℕ := (Icc 1 n).filter fun j =>
  width n (side n j) < width n (side n j - 1)

/-- Lower-left corner of a square on signed diagonal z; t is the lesser
of its two coordinates in the square grid of A237593. -/
def gridCell (z t : ℤ) : ℤ × ℤ := (t+max (-z) 0, t+max z 0)

/-- The square immediately southwest of an up-to-down outer corner. -/
def cornerCell (n : ℕ) (z : ℤ) := gridCell z (pathX n n z.natAbs-1)

/-- Starting at the inner path, h is the one-based position on this diagonal. -/
def layerCell (n : ℕ) (z h : ℤ) := gridCell z (pathX (n-1) n z.natAbs+h-1)

def touches (n : ℕ) (h : ℤ) (s : Finset ℤ) (z : ℤ) : Prop :=
  z ∈ s ∧ layerCell n z h = cornerCell n z

/-- A subpart contributes its area at its first adjacent peak in traversal order. -/
noncomputable def contribution (n : ℕ) (ps : List ℤ) (z h : ℤ) (s : Finset ℤ) : ℕ := by
  classical
  exact if touches n h s z ∧ (∀ w ∈ ps, w < z → ¬touches n h s w) then s.card else 0

/-- Each occupied odd staircase is paired with its first removal from the
stack of still unused odd staircases. -/
noncomputable def mates (n e : ℕ) : Finset ℕ := (labels n).filter fun j => partner n j = e
def pairValue (n j e : ℕ) := (stairs n j - stairs n e)/2
noncomputable def numEntry (n i : ℕ) : ℕ := by
  classical
  exact if i%2=1 then
    if retained n i ∧ partner n i ≤ n then pairValue n i (partner n i) else stairs n i
  else if (mates n i).Nonempty then ∑ j ∈ mates n i, pairValue n j i else stairs n i
noncomputable def pieceCharge (n : ℕ) (ps : List ℤ) (z : ℤ) (j : ℕ) : ℕ :=
  ((pieces (runCells n j)).map (contribution n ps z (width n (side n j-1)))).sum
noncomputable def charge (n : ℕ) (ps : List ℤ) (z : ℤ) : ℕ :=
  ∑ j ∈ geometricBirths n, pieceCharge n ps z j
end OMA.S_oeis_a296508

namespace OMA.S_oeis_a296508

/-- Pol’s complete peak row, with its order and zero entries. The first
conjunct records why scanning by signed diagonal agrees with walk order. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (peaks n).Pairwise (· < ·) ∧
    (peaks n).map (charge n (peaks n)) =
      (oddLegs n).map (numEntry n) ++ ((evenLegs n).map (numEntry n)).reverse := by
  sorry
end OMA.S_oeis_a296508
