import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The tile word of a ray in a Penrose rhomb tiling
Source: https://mathoverflow.net/questions/447575
Credit: @LDJAI

A supplied geometric tiling is accessed by unordered finite square patches. Coordinates
use the common edge length as unit. Rays may start anywhere and pass through vertices.
We record tiles whose interiors the ray traverses. A contact at only a vertex contributes
no letter. Exact real arithmetic and comparisons are the primitives of the geometric
algorithm. Its unknown per-tile routine is a pair of finite arithmetic decision trees.

The two prototiles and arrows follow de Bruijn, Remarks on Penrose tilings, Fig. 1.2.
Both orientations of the coordinate frame on an individual rhomb are allowed.
-/

namespace OMA.S_mo_447575

noncomputable section

abbrev Point := ℝ × ℝ

def det (a b : Point) : ℝ := a.1 * b.2 - a.2 * b.1

structure Tile where
  o : Point
  u : Point
  v : Point
  thin : Bool
deriving Inhabited

def coord (q : Tile) (p : Point) : Point :=
  (det (p - q.o) q.v / det q.u q.v, det q.u (p - q.o) / det q.u q.v)

def ClosedTile (q : Tile) (p : Point) : Prop :=
  (coord q p).1 ∈ Set.Icc 0 1 ∧ (coord q p).2 ∈ Set.Icc 0 1

def Inside (q : Tile) (p : Point) : Prop :=
  (coord q p).1 ∈ Set.Ioo 0 1 ∧ (coord q p).2 ∈ Set.Ioo 0 1

def ray (p d : Point) (s : ℝ) : Point := (p.1+s*d.1, p.2+s*d.2)

def dot (u v : Point) : ℝ := u.1*v.1 + u.2*v.2

def Shape (q : Tile) : Prop :=
  det q.u q.v ≠ 0 ∧ dot q.u q.u = 1 ∧ dot q.v q.v = 1 ∧
  dot q.u q.v = Real.cos (if q.thin then Real.pi / 5 else 2 * Real.pi / 5)

-- Each triple is the tail, head and multiplicity (true for double) of an arrow.
def arrows (q : Tile) : List (Point × Point × Bool) :=
  let a := q.o
  let b := a + q.u
  let c := a + q.u + q.v
  let e := a + q.v
  if q.thin then [(a,b,true), (a,e,false), (c,e,false), (c,b,true)]
  else [(b,a,true), (e,a,true), (c,e,false), (c,b,false)]

structure Tiling where
  tiles : Set Tile
  patch : ℝ → List Tile
  sound : ∀ R q, q ∈ patch R → q ∈ tiles
  complete : ∀ R q z, q ∈ tiles → ClosedTile q z →
    |z.1| + |z.2| ≤ R → q ∈ patch R
  cover : ∀ z, ∃ q ∈ tiles, ClosedTile q z
  disjoint : ∀ q ∈ tiles, ∀ r ∈ tiles, ∀ z, Inside q z → Inside r z → q = r
  shape : ∀ q ∈ tiles, Shape q
  faceToFace : ∀ q ∈ tiles, ∀ e ∈ arrows q,
    ∃ r ∈ tiles, r ≠ q ∧ e ∈ arrows r

def NoEdgeRun (T : Tiling) (p d : Point) : Prop :=
  ∀ q ∈ T.tiles, ∀ a b : ℝ, 0 ≤ a → a < b →
    ¬ ∀ s ∈ Set.Ioo a b, ClosedTile q (ray p d s) ∧ ¬ Inside q (ray p d s)

-- The four inputs are intercept and slope in each of the two tile coordinates.
inductive Expr where
  | zero | one | b | a | f | c
  | sub (x y : Expr)
  | div (x y : Expr)
  | branch (x y yes no : Expr)

def Expr.eval (b a f c : ℝ) : Expr → ℝ
  | .zero => 0
  | .one => 1
  | .b => b
  | .a => a
  | .f => f
  | .c => c
  | .sub x y => x.eval b a f c - y.eval b a f c
  | .div x y => x.eval b a f c / y.eval b a f c
  | .branch x y yes no =>
    if x.eval b a f c < y.eval b a f c then yes.eval b a f c else no.eval b a f c

abbrev Program := Expr × Expr

def cut (P : Program) (q : Tile) (p d : Point) : ℝ × ℝ :=
  let b := coord q p
  let a := det d q.v / det q.u q.v
  let c := det q.u d / det q.u q.v
  (P.1.eval b.1 a b.2 c, P.2.eval b.1 a b.2 c)

def radius (p d : Point) (x : ℝ) : ℝ :=
  |p.1| + |p.2| + (|x|+1) * (|d.1|+|d.2|)

def advance (P : Program) (T : Tiling) (p d : Point) (x : ℝ) : Tile × ℝ :=
  let candidates := T.patch (radius p d x)
  let chosen := candidates.find? (fun q =>
    decide ((cut P q p d).1 ≤ x ∧ x < (cut P q p d).2))
  let q := chosen.getD default
  (q, (cut P q p d).2)

def time (P : Program) (T : Tiling) (p d : Point) : ℕ → ℝ
  | 0 => 0
  | n+1 => (advance P T p d (time P T p d n)).2

def visited (P : Program) (T : Tiling) (p d : Point) (n : ℕ) : Tile :=
  (advance P T p d (time P T p d n)).1

def letter (P : Program) (T : Tiling) (p d : Point) (n : ℕ) : Bool :=
  (visited P T p d n).thin

-- Strictly increasing and cofinal crossing times partition the whole ray. Each
-- open piece lies in its reported rhomb and ends on its boundary. Every rhomb
-- whose interior meets the forward ray appears at exactly one index.
def ReadsRay (P : Program) (T : Tiling) (p d : Point) : Prop :=
  let t := time P T p d
  StrictMono t ∧ (∀ B : ℝ, ∃ n, B < t n) ∧
    (∀ n, ∃ q ∈ T.tiles, letter P T p d n = q.thin ∧
      (∀ s ∈ Set.Ioo (t n) (t (n+1)), Inside q (ray p d s)) ∧
      ClosedTile q (ray p d (t (n+1))) ∧ ¬ Inside q (ray p d (t (n+1)))) ∧
    ∀ q ∈ T.tiles, (∃ s : ℝ, 0 < s ∧ Inside q (ray p d s)) ↔
      ∃! n : ℕ, visited P T p d n = q

theorem main : ∃ P : Program, ∀ (T : Tiling) (p d : Point),
    d ≠ 0 → NoEdgeRun T p d → ReadsRay P T p d := by
  sorry

end

end OMA.S_mo_447575
