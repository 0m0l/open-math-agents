import Mathlib.Data.List.Basic

/-!
# Descent distribution of the labelings of P(4,2,4)

Source: https://mathoverflow.net/questions/265373
Credit: @ccsi010

A labeling assigns the numbers 1 through 32 to the unit lozenges of a
tiling, increasing across each shared edge in the directed sweep of
Destainville, Mosseri and Bailly, sections 3.2–3.3
(https://arxiv.org/abs/cond-mat/0004145). The list order records the labels.

In affine coordinates the three forward edge vectors are (1,-1), (2,0)
and (1,1). In each vertical strip between consecutive integer abscissas
the edges are straight and can intersect only at strip boundaries.
Doubled midpoint ordinates therefore record the full polygonal tiling:
each strip is covered exactly once and two touching intervals share an edge.
-/

namespace OMA.S_mo_265373

namespace OrderedCover

universe u v

abbrev Band := Int × Int

def Covers (b : Band) (y : Int) : Prop := b.1 ≤ y ∧ y < b.2

instance (b : Band) (y : Int) : Decidable (Covers b y) :=
  inferInstanceAs (Decidable (b.1 ≤ y ∧ y < b.2))

def cellCount (bands : List Band) (y : Int) : Nat :=
  bands.countP fun b => decide (Covers b y)

variable {Tile : Type u} {Col : Type v}

def lift (foot : Tile → Col → Option Band) (height : Col → Int) (t : Tile) (c : Col) : Int :=
  match foot t c with
  | none => height c
  | some b => b.2

/-- Every integer-height cell is covered once. An earlier tile cannot lie directly above a later tile on a common edge. -/
structure ColumnEdges (bottom top : Int) (bands : List Band) : Prop where
  orderedBoard : bottom ≤ top
  bounded : ∀ b ∈ bands, bottom ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ top
  exactlyOnce : ∀ y, bottom ≤ y → y < top → cellCount bands y = 1
  edgeOrder : bands.Pairwise (fun earlier later => later.2 ≠ earlier.1)

def EdgeExactCover {Tile : Type u} {Col : Type v}
    (foot : Tile → Col → Option Band) (bottom top : Col → Int) (tiles : List Tile) : Prop :=
  ∀ c, ColumnEdges (bottom c) (top c) (tiles.filterMap fun t => foot t c)

end OrderedCover

namespace MO265373.Geometry

abbrev Point := Int × Int × Int

inductive Plane where | ab | ac | bc
  deriving DecidableEq, Repr

structure Face where
  base : Point
  plane : Plane
  deriving DecidableEq, Repr

def opposite (f : Face) : Point :=
  let (x,y,z) := f.base
  match f.plane with
  | .ab => (x+1, y-1, z)
  | .ac => (x, y-1, z-1)
  | .bc => (x+1, y, z-1)

def center2 (f : Face) : Point :=
  let p := f.base
  let q := opposite f
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)

def facetBefore (f g : Face) : Prop :=
  let (x,y,z) := center2 f
  let (x',y',z') := center2 g
  z' < z ∨ (z = z' ∧ (y < y' ∨
    (y = y' ∧ (if z % 2 = 1 then x' < x else x < x'))))

end MO265373.Geometry

namespace MO265373.Hexagon

open Geometry (Plane)

abbrev Col := Fin 12
abbrev Sky := Vector Int 12

structure Tile where
  x : Nat
  y : Int
  plane : Plane
  deriving DecidableEq, Repr

/-- Doubled lower and upper midpoint ordinates relative to the left vertex. -/
def offsets : Plane → List OrderedCover.Band
  | .ab => [(-1,0),(-2,0),(-2,-1)]
  | .ac => [(-1,1),(-1,1)]
  | .bc => [(0,1),(0,2),(1,2)]

def foot (t : Tile) (c : Col) : Option OrderedCover.Band :=
  if c.val < t.x then none else
    ((offsets t.plane)[c.val-t.x]?).map fun b => (2*t.y+b.1, 2*t.y+b.2)

/-- The lower and upper boundary paths use the three directions in opposite orders, with multiplicities 4, 2 and 4. -/
def bottom : Sky := #v[-1,-3,-5,-7,-8,-8,-8,-8,-7,-5,-3,-1]
def top : Sky := bottom.map (fun v => -v)
def atCol (s : Sky) (c : Col) : Int := s[c]

def inside (t : Tile) : Bool :=
  decide ((t.x : Int) % 2 = t.y % 2) &&
  decide (t.x + (offsets t.plane).length ≤ 12) &&
  (List.finRange 12).all fun c => match foot t c with
    | none => true
    | some b => decide (bottom[c] ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ top[c])

def place (s : Sky) (t : Tile) : Sky :=
  Vector.ofFn (OrderedCover.lift foot (atCol s) t)

/-- Recover the lifted unit square. Each horizontal step gives two even midpoint ordinates to the left of its endpoint. -/
def lifted (s : Sky) (t : Tile) : Geometry.Face :=
  let h : Int := ((s.toList.take t.x).countP fun k => k % 2 == 0)
  let a := ((t.x : Int) - h - t.y)/2
  let c := ((t.x : Int) - h + t.y)/2
  ⟨(h/2, 4-a, 4-c), t.plane⟩

def boardTile (t : Tile) : Prop :=
  t.x < 12 ∧ -4 ≤ t.y ∧ t.y ≤ 4 ∧ inside t = true

def LabeledTiling (ts : List Tile) : Prop :=
  (∀ t ∈ ts, boardTile t) ∧ OrderedCover.EdgeExactCover foot (atCol bottom) (atCol top) ts

end MO265373.Hexagon

namespace MO265373.Frontiers

open Geometry Hexagon

def faces (sky : Sky) : List Tile → List Face
  | [] => []
  | t :: ts => lifted sky t :: faces (place sky t) ts

end MO265373.Frontiers

namespace MO265373.Hexagon

abbrev faces := Frontiers.faces

instance (f g : Geometry.Face) : Decidable (Geometry.facetBefore f g) := by
  unfold Geometry.facetBefore
  infer_instance

/-- Compare consecutive lifted faces by the paper's facet order, starting without a preceding face. -/
def drops (prev : Option Geometry.Face) : List Geometry.Face → Nat
  | [] => 0
  | f :: fs => drops (some f) fs +
      if prev.any (fun g => decide (Geometry.facetBefore f g)) then 1 else 0

def descentNumber (ts : List Tile) : Nat := drops none (faces bottom ts)

end MO265373.Hexagon

namespace MO265373

def coefficients : List Nat :=
  [1764, 438588, 31604590, 1001223980, 16833293408, 167222851122,
   1050627430483, 4369025205563, 12407611780060, 24592706692282,
   34534946298152, 34700396201462, 25084878079496, 13061241224332,
   4880314927844, 1296323817688, 240816734432, 30520492582, 2546788726,
   133094144, 4055494, 64752, 455, 1]

end MO265373

open MO265373.Hexagon

/-- The complete list of labelings has the specified multiplicity at every
descent number. Coefficients beyond the last displayed entry are zero. -/
theorem main :
    ∃ enumerated : List (List Tile), enumerated.Nodup ∧
      (∀ ts, ts ∈ enumerated ↔ LabeledTiling ts) ∧
      ∀ j : Nat, enumerated.countP (fun ts => descentNumber ts == j) =
        (MO265373.coefficients[j]?).getD 0 := by
  sorry

end OMA.S_mo_265373
