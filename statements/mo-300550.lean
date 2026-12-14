import Mathlib

/-!
# The direction classes in de Grey's graphs U and V

Sources: https://mathoverflow.net/questions/300550 and de Grey, arXiv:1804.02385,
Sections 4.1–4.2 and Figures 6–7.

Use planar coordinates with the common spindle tip at the origin and the closing
edge horizontal. The two rhombi of the spindle lie to opposite sides of the
vertical. Their sides give the two tilted classes in Figure 7; the closing edge
gives the third. Equivalence is rotation by a multiple of 60 degrees.

Section 4.1 places copies by translations and rotations through multiples of
60 degrees. Taking the graph union transports the edges of each copy. To
also insert every unit edge between vertices of different copies, one can
place copies by identifying vertices, as in a connected assembly of copies.
All such copies lie on the same translate of the coordinate lattice below.
The unit vectors of this lattice are exactly the original 18 directions.

Turning the outer spindles through opposite angles makes them share a rhombus.
Taking the 60-degree orbits of the resulting directions gives the endpoints
of the spokes of V. The edge relation on V includes all unit distances.
-/

namespace OMA.S_mo_300550

/-- Coefficients of a real number in the basis (1, \sqrt{33}). -/
abbrev Q33 := ℚ × ℚ

/-- The second coordinate is stored after dividing by `Real.sqrt 3`. -/
abbrev Point := Q33 × Q33

def qAdd (x y : Q33) : Q33 := (x.1 + y.1, x.2 + y.2)
def qSub (x y : Q33) : Q33 := (x.1 - y.1, x.2 - y.2)
def qMul (x y : Q33) : Q33 :=
  (x.1 * y.1 + 33 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def add (u v : Point) : Point := (qAdd u.1 v.1, qAdd u.2 v.2)
def sub (u v : Point) : Point := (qSub u.1 v.1, qSub u.2 v.2)

/-- Multiplication of the associated complex coordinates. -/
def mul (u v : Point) : Point :=
  (qSub (qMul u.1 v.1) (qMul (3, 0) (qMul u.2 v.2)),
   qAdd (qMul u.1 v.2) (qMul u.2 v.1))

noncomputable def qValue (x : Q33) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 33
noncomputable def plane (u : Point) : ℝ × ℝ :=
  (qValue u.1, Real.sqrt 3 * qValue u.2)

def normSq (u : Point) : Q33 :=
  qAdd (qMul u.1 u.1) (qMul (3, 0) (qMul u.2 u.2))

def origin : Point := ((0, 0), (0, 0))
def one : Point := ((1, 0), (0, 0))
def hex : Point := ((1 / 2, 0), (1 / 2, 0))
def tilt : Point := ((0, 1 / 6), (1 / 6, 0))
def tiltInv : Point := ((0, 1 / 6), (-1 / 6, 0))

def hexPow : Nat → Point
  | 0 => one
  | n + 1 => mul hex (hexPow n)

def orbit (v : Point) : List Point := (List.range 6).map fun i => mul (hexPow i) v

/-- The six non-tip points of the spindle, with its closing edge from Y to Z. -/
def y : Point := ((-1 / 2, 0), (0, 1 / 6))
def z : Point := ((1 / 2, 0), (0, 1 / 6))
def spindle : List Point :=
  [origin, y, z, ((-1 / 4, 1 / 12), (1 / 12, 1 / 12)),
    ((-1 / 4, -1 / 12), (-1 / 12, 1 / 12)),
    ((1 / 4, 1 / 12), (-1 / 12, 1 / 12)),
    ((1 / 4, -1 / 12), (1 / 12, 1 / 12))]

/-- Figure 6 adds P and Q on the line YZ, forming an equilateral triangle with X. -/
def T : List Point :=
  spindle ++ [((0, -1 / 6), (0, 1 / 6)), ((0, 1 / 6), (0, 1 / 6))]

def centroid : Point := ((0, 0), (0, 1 / 9))

def U : List Point :=
  ([0, 2, 4].flatMap fun i =>
    T.map fun w => add centroid (mul (hexPow i) (sub w centroid))).eraseDups

def turnedSpindle (r : Point) : List Point := spindle.map (mul r)

def tightSpindles : List Point :=
  ([tiltInv, one, tilt].flatMap turnedSpindle).eraseDups

def sharedRhombus : List Point := [origin, hexPow 1, hexPow 2, add (hexPow 1) (hexPow 2)]

def threeClasses : List Point := [tiltInv, one, tilt].flatMap orbit

def fiveClasses : List Point :=
  [mul tiltInv tiltInv, tiltInv, one, tilt, mul tilt tilt].flatMap orbit

/-- The origin and the endpoints of the unit vectors in Figure 7, right. -/
def V : List Point := origin :: fiveClasses

def edgeVectors (vertices : List Point) : List Point :=
  vertices.flatMap fun u =>
    ((vertices.map fun v => sub v u).filter fun w => decide (normSq w = (1, 0)))

def difference (u v : ℝ × ℝ) : ℝ × ℝ := (u.1 - v.1, u.2 - v.2)

def complexProduct (u v : ℝ × ℝ) : ℝ × ℝ :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

def unit (w : ℝ × ℝ) : Prop := w.1 ^ 2 + w.2 ^ 2 = 1

/-- The directed unit edges of an induced graph in the Euclidean plane. -/
def directions (vertices : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {w | ∃ u ∈ vertices, ∃ v ∈ vertices, w = difference v u ∧ unit w}

noncomputable def rotationVector (a : ℝ) : ℝ × ℝ := (Real.cos a, Real.sin a)

noncomputable def tiltAngle : ℝ := Real.arcsin (Real.sqrt 3 / 6)

abbrev Plane := ℝ × ℝ

def translate (p w : Plane) : Plane := (p.1 + w.1, p.2 + w.2)

/-- A copy translated by its offset after a rotation through a multiple of 60 degrees. -/
abbrev Placement := Plane × Fin 6

noncomputable def placedU (p : Placement) : List Plane :=
  (U.map plane).map fun w => translate p.1 (complexProduct (plane (hexPow p.2.val)) w)

noncomputable def combinedVertices (copies : List Placement) : List Plane :=
  copies.flatMap placedU

/-- Copies can be attached successively by identifying a vertex with one already present. -/
inductive OverlapAssembly : List Placement → Prop
  | single (p : Placement) : OverlapAssembly [p]
  | attach {copies : List Placement} (built : OverlapAssembly copies) (q : Placement)
      (shared : ∃ p ∈ copies, ∃ w ∈ placedU p, w ∈ placedU q) :
      OverlapAssembly (q :: copies)

/-- The graph union merges coincident vertices and keeps the edges carried by the copies. -/
def unionDirections (copies : List Placement) : Set Plane :=
  {w | ∃ p ∈ copies, w ∈ directions (placedU p)}

/-- Integer coordinates in the scaled basis defining the lattice of Figure 6. -/
def latticePoint (a b c d : ℤ) : Point :=
  (((a : ℚ) / 12, (b : ℚ) / 12), ((c : ℚ) / 12, (d : ℚ) / 12))

def onLattice (base p : Plane) : Prop :=
  ∃ a b c d : ℤ, difference p base = plane (latticePoint a b c d)

/-- The initial orbits, placements and combined edges, and the construction of V. -/
theorem main :
    (∀ u v, plane (mul u v) = complexProduct (plane u) (plane v)) ∧
    plane hex = rotationVector (Real.pi / 3) ∧
    plane tilt = rotationVector tiltAngle ∧
    plane tiltInv = rotationVector (-tiltAngle) ∧
    U.length = 15 ∧
    (∀ t, t ∈ directions (U.map plane) ↔ t ∈ threeClasses.map plane) ∧
    (threeClasses.map plane).Nodup ∧ threeClasses.length = 18 ∧
    (∀ p t, t ∈ directions (placedU p) ↔ t ∈ threeClasses.map plane) ∧
    (∀ copies, copies ≠ [] → ∀ t,
      t ∈ unionDirections copies ↔ t ∈ threeClasses.map plane) ∧
    (∀ base p, onLattice base p.1 → ∀ w ∈ placedU p, onLattice base w) ∧
    (∀ base p q w, onLattice base p.1 → w ∈ placedU p → w ∈ placedU q →
      onLattice base q.1) ∧
    (∀ base copies, copies ≠ [] → (∀ p ∈ copies, onLattice base p.1) → ∀ t,
      t ∈ directions (combinedVertices copies) ↔ t ∈ threeClasses.map plane) ∧
    (∀ copies, OverlapAssembly copies → ∀ t,
      t ∈ directions (combinedVertices copies) ↔ t ∈ threeClasses.map plane) ∧
    (∀ t, t ∈ (turnedSpindle tiltInv).map plane ∧
        t ∈ (turnedSpindle tilt).map plane ↔ t ∈ sharedRhombus.map plane) ∧
    (∀ t, t ∈ directions (tightSpindles.map plane) ↔ t ∈ fiveClasses.map plane) ∧
    (V.map plane).Nodup ∧ V.length = 31 ∧
    (∀ t, t ∈ directions (V.map plane) ↔ t ∈ fiveClasses.map plane) ∧
    (∀ t, t ∈ fiveClasses.map plane ↔ ∃ (i : Fin 6) (j : ℤ), -2 ≤ j ∧ j ≤ 2 ∧
      t = rotationVector ((i.val : ℝ) * (Real.pi / 3) + (j : ℝ) * tiltAngle)) ∧
    (∀ t ∈ V.map plane, unit (difference t (plane origin)) ↔ t ∈ fiveClasses.map plane) := by
  sorry

end OMA.S_mo_300550
