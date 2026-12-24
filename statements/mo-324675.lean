import Mathlib

/-!
https://mathoverflow.net/questions/324675 asks for the vertices of a deformed cube.
In a comment on the posted answer the asker specifies a half-turn about the line
through the midpoints of the UBL–DBL and UFR–DFR edges. We ask whether coordinates
with all the stated properties exist.

The x axis is this line, with the origin halfway between the two midpoints. The
half-turn interchanges the endpoints of both edges. Their lengths agree, so the
sum and difference of their two upper radial vectors are orthogonal. Choosing the
transverse coordinate axes along those bisectors gives radial vectors (p,q) and
(p,-q), including the parallel case. The other four vertices are unrestricted.
The ordered vertex labels A,W,B,R,D,V,E,S denote UBL,UFL,UFR,UBR,DBL,DFL,DFR,DBR.
There are two possible matchings under the half-turn since UFL and UBR are the
common neighbors of the two upper endpoints.
A face has crossing open diagonals, four coplanar vertices, and all other vertices
strictly to one side. These are convex quadrilateral faces of a genuine solid.
The three edge classes are compared by their squared Euclidean lengths.
The posted MathOverflow answer gives a diagram and some initial coordinates.
It does not settle existence with the specified symmetry.

The statement is false: no such convex solid exists. The first matching
forces all three lengths to agree. The second forces the first and third
classes to agree, which makes the top face a parallelogram, and the
planarity of the left and front faces then leads to a contradiction.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_324675

abbrev Pt := ℝ × ℝ × ℝ

def dot (a b : Pt) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def sqDist (a b : Pt) : ℝ := dot (a - b) (a - b)

def turn (a : Pt) : Pt := (a.1, -a.2.1, -a.2.2)

def mix (a b : Pt) (t : ℝ) : Pt := (1 - t) • a + t • b

def side (a b c x : Pt) : ℝ :=
  let u := b - a
  let v := c - a
  let w := x - a
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) +
  u.2.1 * (v.2.2 * w.1 - v.1 * w.2.2) +
  u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

def Face (a b c d : Pt) (others : List Pt) : Prop :=
  (∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ u ∈ Set.Ioo (0 : ℝ) 1, mix a c t = mix b d u) ∧
  side a b c d = 0 ∧ ∃ sign : ℝ, ∀ v ∈ others, 0 < sign * side a b c v

def CubeFaces (A W B R D V E S : Pt) : Prop :=
  Face A W B R [D,V,E,S] ∧ Face D V E S [A,W,B,R] ∧
  Face A D V W [B,E,S,R] ∧ Face B E V W [A,D,S,R] ∧
  Face A D S R [W,V,E,B] ∧ Face B E S R [W,V,D,A]

theorem main : ∃ h p q : ℝ, 0 < h ∧ ∃ W V R S : Pt,
    let A : Pt := (-h,p,q)
    let B : Pt := (h,p,-q)
    let D := turn A
    let E := turn B
    CubeFaces A W B R D V E S ∧
    ((V = turn W ∧ S = turn R) ∨ (S = turn W ∧ R = turn V)) ∧
    ∃ a b c : ℝ, ¬ (a = b ∧ c = b) ∧
      sqDist W A = a ∧ sqDist W V = a ∧ sqDist V E = a ∧
      sqDist R B = c ∧ sqDist R S = c ∧ sqDist S D = c ∧
      sqDist A D = b ∧ sqDist B E = b ∧ sqDist A R = b ∧
      sqDist W B = b ∧ sqDist D V = b ∧ sqDist E S = b := by
  sorry

end OMA.S_mo_324675
