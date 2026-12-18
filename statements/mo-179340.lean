import Mathlib

/-! Count of reachable colorings of the diagram in MathOverflow 179340.
The white vertices are named by rows, from top to bottom and left to right:
ABCDE / FGH / IJKL / MNO / PQ / STXY / UVW / abc / d. Gray edges DE and XY
stay uncolored. Ordered color names distinguish recolorings. Credit: @ihor-sokoliuk -/
namespace OMA.S_mo_179340

def edges : List (Char × Char) := [('A', 'V'), ('B', 'C'), ('E', 'O'), ('F', 'G'), ('H', 'L'), ('I', 'J'), ('K', 'M'), ('N', 'W'), ('P', 'Q'), ('S', 'T'), ('X', 'U'), ('a', 'b'), ('c', 'd'), ('A', 'E'), ('B', 'd'), ('C', 'F'), ('D', 'H'), ('G', 'I'), ('K', 'L'), ('J', 'P'), ('N', 'O'), ('M', 'Q'), ('T', 'X'), ('S', 'a'), ('Y', 'W'), ('U', 'V'), ('b', 'c'), ('A', 'B'), ('C', 'D'), ('G', 'H'), ('F', 'b'), ('J', 'K'), ('I', 'a'), ('L', 'O'), ('M', 'N'), ('P', 'S'), ('Q', 'Y'), ('T', 'c'), ('V', 'W'), ('U', 'd')]

-- Bit i represents edge i in the displayed list. Edges are grouped by their
-- initial colors: 13 red, 14 green, and 13 blue.
def board : Nat := 2^40-1
def pack (r g : Nat) := r + g * 2^40
def initial := pack (2^13-1) ((2^14-1)*2^13)

def incident (v : Char) : Nat := edges.zipIdx.foldl (fun mask p =>
  if p.1.1 == v || p.1.2 == v then mask ||| (1 <<< p.2) else mask) 0

def stars : List Nat := ['A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P', 'Q', 'S', 'T', 'X', 'Y', 'U', 'V', 'W', 'a', 'b', 'c', 'd'].map incident

-- Propagate along stars meeting the current component, using only available
-- edges. Every unfinished pass adds an edge, so 40 passes suffice.
def component (available seen : Nat) : Nat → Nat
  | 0 => seen
  | n+1 =>
    let next := stars.foldl (fun s t => if s &&& t == 0 then s else s ||| (t &&& available)) seen
    if next == seen then seen else component available next n

-- Select the highest remaining edge as a seed, and remove its whole component.
def components (available : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => if available == 0 then [] else
    let c := component available (1 <<< available.log2) 40
    c :: components (available ^^^ c) n

def moves (s : Nat) : List Nat :=
  let r := s % 2^40
  let g := s / 2^40
  let b := board ^^^ (r ||| g)
  (components (r ||| g) 40).map (fun c => pack (r ^^^ c) (g ^^^ c)) ++
    (components (r ||| b) 40).map (fun c => pack (r ^^^ c) g) ++
    (components (g ||| b) 40).map (fun c => pack r (g ^^^ c))

theorem main : ({s : Nat | Relation.ReflTransGen (fun a b => b ∈ moves a) initial s} : Set Nat).ncard = 360 := by
  sorry

end OMA.S_mo_179340
