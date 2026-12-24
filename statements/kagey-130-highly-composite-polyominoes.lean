import Mathlib

/-!
# Is the largest number of tiling shapes of an `n`-omino always attained by a rectangle?

Source: https://peterkagey.com/problems/130/ (Problem 130 of Peter Kagey's open problem
collection, the Question; precise reading as on
https://lefttosolve.com/p/kagey-130-highly-composite-polyominoes)

Kagey: highly composite polyominoes are the `n`-ominoes that can be tiled by the greatest number
of (weakly) smaller polyominoes, where only one kind of free polyomino is allowed in the tiling.
Question: What do the highly composite polyominoes look like? Are they always rectangles?
The figure of the source lists five shapes tiling a given 12-omino: the 12-omino itself, a
tetromino, a tromino, the domino and the monomino; so the count includes the monomino and the
polyomino itself.

Precise reading (as on the problem page): for an `n`-omino `P`, its number of tiling shapes is
the number of free polyominoes `Q` (shapes up to translation, rotation and reflection) such that
`P` can be tiled by congruent copies of `Q`. An `n`-omino is highly composite when it maximizes
this number among all `n`-ominoes. The claim: for every `n ≥ 1` some rectangle of area `n` is
highly composite, that is, no `n`-omino has more tiling shapes than the best rectangle of area `n`.

Conventions:
- Cells are the points of `ℤ × ℤ`; two cells are adjacent when they share an edge, i.e. differ by
  one in exactly one coordinate: `gridGraph` is the box product of two copies of
  `SimpleGraph.hasse ℤ` (which joins integers differing by one).
- A polyomino is a finite set of cells whose induced subgraph of `gridGraph` is
  `SimpleGraph.Connected` (this includes being nonempty); holes are allowed. An `n`-omino is a
  polyomino with `n` cells.
- Congruence: `R` is congruent to `Q` when `R` is the image of `Q` under `p ↦ σ p + t` with
  `t ∈ ℤ × ℤ` and `σ` one of the eight symmetries of the square, `(x, y) ↦ (ε x, δ y)` or
  `(x, y) ↦ (ε y, δ x)` with `ε, δ ∈ ℤˣ = {1, -1}` (rotations by multiples of 90 degrees and
  reflections). A free polyomino is a congruence class, `freeShape Q`.
- Tiling: `P` is tiled by `Q` when some `Finpartition` of `P` (nonempty pairwise disjoint parts
  with union `P`) has every part congruent to `Q`; so the tiles are rotated or reflected copies
  of one free polyomino.
- `numTilingShapes P` is the `Set.ncard` of the set of congruence classes of polyominoes that
  tile `P`; it counts the monomino and `P` itself. For nonempty `P` (every set compared in
  `main`) this set is finite (a tiling shape has at most as many cells as `P`), so the value 0
  that `Set.ncard` gives infinite sets does not occur there.
- A rectangle of area `n` is `rect a b = [0, a) × [0, b)` with `a b : ℕ` and `a * b = n`; for
  `n ≥ 1` both sides are positive, so it is an `n`-omino.
- Highly composite is unfolded: `rect a b` is highly composite exactly when every `n`-omino `P`
  has `numTilingShapes P ≤ numTilingShapes (rect a b)`.
- The yes/no question is stated as the positive claim it asks about (the source conjectures
  neither answer).

Not stated here: the literal stronger reading that every highly composite polyomino is a
rectangle, which fails at once (for `n = 3` both trominoes have exactly two tiling shapes, and for
`n = 4` the L- and S-tetrominoes reach the maximum 3); the open-ended question of what highly
composite polyominoes look like; the related questions (polycubes and other tilings, counting
tilings, fixed or one-sided polyominoes).

Credit: @cenyejinxi
-/

namespace OMA.S_kagey_130_highly_composite_polyominoes

/-- The square grid graph on the cells `ℤ × ℤ`: two cells are adjacent when they share an edge. -/
noncomputable def gridGraph : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.boxProd (SimpleGraph.hasse ℤ) (SimpleGraph.hasse ℤ)

/-- A polyomino: a nonempty finite set of cells that is connected through shared edges. -/
def IsPolyomino (P : Finset (ℤ × ℤ)) : Prop :=
  (SimpleGraph.induce (P : Set (ℤ × ℤ)) gridGraph).Connected

/-- The grid isometry `p ↦ σ p + t`, where `σ` is `(x, y) ↦ (ε x, δ y)` when `swap = false` and
`(x, y) ↦ (ε y, δ x)` when `swap = true`, with `ε, δ ∈ ℤˣ = {1, -1}`. -/
def gridIsometry (swap : Bool) (ε δ : ℤˣ) (t : ℤ × ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  if swap then ((ε : ℤ) * p.2 + t.1, (δ : ℤ) * p.1 + t.2)
  else ((ε : ℤ) * p.1 + t.1, (δ : ℤ) * p.2 + t.2)

/-- `R` is a congruent copy of `Q` (translated, rotated and/or reflected). -/
def Congruent (Q R : Finset (ℤ × ℤ)) : Prop :=
  ∃ (swap : Bool) (ε δ : ℤˣ) (t : ℤ × ℤ), R = Q.image (gridIsometry swap ε δ t)

/-- `P` can be tiled by congruent copies of `Q`. -/
def TiledBy (P Q : Finset (ℤ × ℤ)) : Prop :=
  ∃ T : Finpartition P, ∀ R ∈ T.parts, Congruent Q R

/-- The free polyomino of `Q`: its congruence class. -/
def freeShape (Q : Finset (ℤ × ℤ)) : Set (Finset (ℤ × ℤ)) :=
  {R | Congruent Q R}

/-- The number of tiling shapes of `P`: the number of free polyominoes whose congruent copies
tile `P`. -/
noncomputable def numTilingShapes (P : Finset (ℤ × ℤ)) : ℕ :=
  (freeShape '' {Q | IsPolyomino Q ∧ TiledBy P Q}).ncard

/-- The `a × b` rectangle `[0, a) × [0, b)`. -/
noncomputable def rect (a b : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) a ×ˢ Finset.Ico (0 : ℤ) b

/-- For every `n ≥ 1` some rectangle of area `n` is highly composite: no `n`-omino has more
tiling shapes than it. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ a b : ℕ, a * b = n ∧
      ∀ P : Finset (ℤ × ℤ), IsPolyomino P → P.card = n →
        numTilingShapes P ≤ numTilingShapes (rect a b) := by
  sorry

end OMA.S_kagey_130_highly_composite_polyominoes
