import Mathlib

/-!
# Width of a square-grid interface with fair independent site colours

Source: https://mathoverflow.net/questions/463658 and the author's comment defining
fluctuation by the smallest possible maximum distance to the horizontal midline.

Use the marginal of the square colouring on the strip relevant for width r.
There are w random interior columns, two prescribed side columns and 2r+2 rows
of cells incident to the permitted grid edges. This is the exact marginal of
any larger square with the extreme rows of this strip strictly inside it. The
midline is y=r+1, the permitted vertex levels are 1,...,2r+1. The square may
have even or odd width, using the grid line at the split of its side colours.
The statement gives finite probability bounds for every strip. At widths a
sufficiently small or large constant times log w they imply respectively that
the crossing probability tends to zero or one.
-/
namespace OMA.S_mo_463658

abbrev CellColouring (w r : ℕ) := Fin w → Fin (2*r+2) → Bool
abbrev Vertex := ℕ × ℕ

def colour {w r : ℕ} (a : CellColouring w r) (x y : ℕ) : Bool :=
  if hx : 0 < x ∧ x ≤ w then
    if hy : y < 2*r+2 then a ⟨x-1, by omega⟩ ⟨y,hy⟩ else false
  else decide (y ≤ r)

def positiveEdge {w r : ℕ} (a : CellColouring w r) (u v : Vertex) : Prop :=
  (v = (u.1+1,u.2) ∧ u.1 < w+2 ∧ 1 ≤ u.2 ∧ u.2 ≤ 2*r+1 ∧
    colour a u.1 (u.2-1) ≠ colour a u.1 u.2) ∨
  (v = (u.1,u.2+1) ∧ 0 < u.1 ∧ u.1 < w+2 ∧ 1 ≤ u.2 ∧ u.2 < 2*r+1 ∧
    colour a (u.1-1) u.2 ≠ colour a u.1 u.2)

def crossing {w r : ℕ} (a : CellColouring w r) : Prop :=
  Relation.ReflTransGen (fun u v => positiveEdge a u v ∨ positiveEdge a v u)
    (0,r+1) (w+2,r+1)

/-- A nearest-neighbour step between internal cells. -/
def adjacent (u v : Vertex) : Prop :=
  v = (u.1+1,u.2) ∨ v = (u.1,u.2+1) ∨ u = (v.1+1,v.2) ∨ u = (v.1,v.2+1)

def accessible {w r : ℕ} (a : CellColouring w r) (b : Bool) (u v : Vertex) : Prop :=
  let inside := fun p : Vertex => 1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2*r+2 ∧ colour a p.1 p.2 = b
  inside u ∧ inside v ∧ Relation.ReflTransGen (fun p q => inside p ∧ inside q ∧ adjacent p q) u v

/-- A monochromatic arm consisting entirely of random cells, crossing one
half of the strip. The directions keep deterministic side cells out. -/
def arm {w r : ℕ} (a : CellColouring w r) : Prop :=
  ∃ x y : ℕ, accessible a true (x,r+1) (y,2*r+1) ∨ accessible a false (x,r) (y,0)

noncomputable def countEvent {w r : ℕ} (P : CellColouring w r → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

/-- All assignments are equiprobable. The first bound is for staying in the
strip, the second is for failure to cross the strip. -/
theorem main :
    (∀ w r, countEvent (@crossing w r) ≤ (2^(2*r+2)-1)^w) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ w r : ℕ,
      (countEvent (fun a : CellColouring w r => ¬ crossing a) : ℝ) ≤
        (Fintype.card (CellColouring w r) : ℝ) * (C * w * Real.exp (-(r:ℝ)/C)) := by
  sorry

end OMA.S_mo_463658
