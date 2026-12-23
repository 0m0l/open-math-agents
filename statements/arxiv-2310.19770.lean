import Mathlib

/-!
# Bijection between mazes and non-attacking rook placements

Source: https://arxiv.org/abs/2310.19770 (Lagrangian subvarieties of hyperspherical varieties, Section `comb`, Definition `maze`, Lemma `pi MN`)
Credit: @yhay81

Claim: For positive integers `M` and `N`, the map `pi_{M,N}` sending an `M × N`-maze to the
placement of non-attacking rooks at its south-east (`x`) corners is a well-defined bijection
onto the set of non-attacking rook placements on the `M × N` chessboard.

Conventions:
- Boxes of the `M × N` chessboard are `Fin M × Fin N` (row `0` at the top, column `0` at the left).
- A non-attacking rook placement is a `Finset (Fin M × Fin N)` with pairwise distinct rows and columns.
- A wall is encoded by its horizontal grid segments `h : Finset (Fin M × Fin (N + 1))` (where `(r, c)`
  joins the box `(r, c - 1)` to `(r, c)`, with `c = 0` the left boundary and `c = N` the right boundary)
  and vertical grid segments `v : Finset (Fin (M + 1) × Fin N)` (where `(r, c)` joins `(r - 1, c)` to
  `(r, c)`, with `r = 0` the top boundary and `r = M` the bottom boundary).
- At each box, the wall either misses the box, goes straight vertically or horizontally, turns at a
  south-east corner (`x`: entering from north, exiting west), or turns at a north-west corner (`o`:
  entering from east, exiting south). Because every step moves south or west, the graph is acyclic,
  so nonemptiness together with having exactly one boundary entrance (on the top or right edge)
  characterizes a single interval path from the top/right boundary to the left/bottom boundary.
- A maze is a finite set of pairwise box-disjoint walls such that each column contains a vertical
  segment of exactly one wall and each row contains a horizontal segment of exactly one wall.

Not stated here: the geometric Lagrangian results (Propositions `gl(M|N) lagr`, `f4 lagr`, `osp lagr`),
the mixed bijections (Lemma `pi MNN`), and the symmetric maze / involution statements.
-/

namespace OMA.S_arxiv_2310_19770

/-- A finite set of boxes in the `M × N` chessboard with no two in the same row or column. -/
def IsRookPlacement (M N : ℕ) (R : Finset (Fin M × Fin N)) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2

/-- The type of non-attacking rook placements on the `M × N` chessboard. -/
abbrev RookPlacement (M N : ℕ) :=
  { R : Finset (Fin M × Fin N) // IsRookPlacement M N R }

/-- A single wall of an `M × N`-maze, represented by its horizontal and vertical unit segments
between adjacent box centers (and to the four outer boundaries). -/
structure Wall (M N : ℕ) where
  h : Finset (Fin M × Fin (N + 1))
  v : Finset (Fin (M + 1) × Fin N)
  nonempty : h.Nonempty ∨ v.Nonempty
  local_shape : ∀ (r : Fin M) (c : Fin N),
    let n := (r.castSucc, c) ∈ v
    let s := (r.succ, c) ∈ v
    let w := (r, c.castSucc) ∈ h
    let e := (r, c.succ) ∈ h
    (n ∧ s ∧ ¬e ∧ ¬w) ∨
    (¬n ∧ ¬s ∧ e ∧ w) ∨
    (n ∧ ¬s ∧ ¬e ∧ w) ∨
    (¬n ∧ s ∧ e ∧ ¬w) ∨
    (¬n ∧ ¬s ∧ ¬e ∧ ¬w)
  single_entry :
    (Finset.univ.filter fun c : Fin N => ((0 : Fin (M + 1)), c) ∈ v).card +
    (Finset.univ.filter fun r : Fin M => (r, Fin.last N) ∈ h).card = 1

/-- Whether a wall passes through the center of box `p`. -/
def Wall.visits {M N : ℕ} (W : Wall M N) (p : Fin M × Fin N) : Prop :=
  (p.1.castSucc, p.2) ∈ W.v ∨ (p.1.succ, p.2) ∈ W.v ∨
  (p.1, p.2.castSucc) ∈ W.h ∨ (p.1, p.2.succ) ∈ W.h

/-- Whether box `p` is a south-east (`x`) corner of wall `W`. -/
def Wall.isX {M N : ℕ} (W : Wall M N) (p : Fin M × Fin N) : Prop :=
  (p.1.castSucc, p.2) ∈ W.v ∧ (p.1, p.2.castSucc) ∈ W.h

/-- An `M × N`-maze (Definition `maze` a). -/
structure Maze (M N : ℕ) where
  walls : Finset (Wall M N)
  disjoint_walls : ∀ W₁ ∈ walls, ∀ W₂ ∈ walls, W₁ ≠ W₂ →
    ∀ p : Fin M × Fin N, ¬(W₁.visits p ∧ W₂.visits p)
  cover_col : ∀ c : Fin N, ∃! W, W ∈ walls ∧ ∃ r : Fin (M + 1), (r, c) ∈ W.v
  cover_row : ∀ r : Fin M, ∃! W, W ∈ walls ∧ ∃ c : Fin (N + 1), (r, c) ∈ W.h

open Classical in
/-- The set of boxes marked `x` (south-east corners of walls) in a maze. -/
noncomputable def xSet {M N : ℕ} (m : Maze M N) : Finset (Fin M × Fin N) :=
  Finset.univ.filter fun p => ∃ W ∈ m.walls, W.isX p

theorem main :
    ∀ (M N : ℕ), 0 < M → 0 < N →
      (∀ m : Maze M N, IsRookPlacement M N (xSet m)) ∧
      (∀ R : RookPlacement M N, ∃! m : Maze M N, ∀ p, p ∈ R.1 ↔ ∃ W ∈ m.walls, W.isX p) := by
  sorry

end OMA.S_arxiv_2310_19770
