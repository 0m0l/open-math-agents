import Mathlib

/-!
# A182838: H-toothpick growth in the first quadrant

Source: https://oeis.org/A182838
-- Credit: @julianibarz

Statement:
Conjecture: a(n) = (A182840(n+1) + A267458(n+1) - 2)/4.

Conventions:
- All three sequences start at index 0. The subtraction and division are exact in ℚ.
- A182838 counts the toothpicks present after n stages, with the diagonal from
  (0,1) to (1,2) at stage 1. Endpoints lie in the closed first quadrant, with
  vertical toothpicks on the y-axis excluded as in the source comments and examples.
- At even heights the vertical edge goes up and the two diagonal edges go down.
  At odd heights these directions reverse. A free endpoint meets exactly one
  placed edge. Growth adds all permitted new edges at these endpoints
  simultaneously, counting shared edges once.
- A182840 uses the same hexagonal graph in the whole plane, starting with a
  vertical edge from (0,0) to (0,1) at stage 1.
- A267458 counts the ON cells at positions -n through n after n steps, as in
  the OEIS program. Each step applies Rule 133 across the entire row on ℤ.
  Initially only the origin is ON.
-/

namespace OMA.S_oeis_a182838

abbrev Point := ℤ × ℤ
abbrev Edge := Point × Point

/-- Store each edge with its lower endpoint first. -/
def orderedEdge (p q : Point) : Edge :=
  if p.2 < q.2 then (p, q) else (q, p)

/-- The three edges of the hexagonal net at a vertex, in square-grid coordinates. -/
def incidentEdges (p : Point) : Finset Edge :=
  let d : ℤ := if p.2 % 2 = 0 then 1 else -1
  {orderedEdge p (p.1, p.2 + d),
    orderedEdge p (p.1 - 1, p.2 - d),
    orderedEdge p (p.1 + 1, p.2 - d)}

def inQuadrant (e : Edge) : Bool :=
  decide (0 ≤ e.1.1 ∧ 0 ≤ e.1.2 ∧ 0 ≤ e.2.1 ∧ 0 ≤ e.2.2 ∧
    (e.1.1 ≠ 0 ∨ e.2.1 ≠ 0))

def grow (allowed : Edge → Bool) (picks : Finset Edge) : Finset Edge :=
  let endpoints := picks.biUnion fun e => {e.1, e.2}
  let free := endpoints.filter fun p => ((incidentEdges p ∩ picks).card = 1)
  picks ∪ free.biUnion (fun p => (incidentEdges p).filter fun e => allowed e = true)

def toothpicks (allowed : Edge → Bool) (seed : Edge) : ℕ → Finset Edge
  | 0 => ∅
  | 1 => {seed}
  | n + 2 => grow allowed (toothpicks allowed seed (n + 1))

def a182838 (n : ℕ) : ℕ :=
  (toothpicks inQuadrant ((0, 1), (1, 2)) n).card

def a182840 (n : ℕ) : ℕ :=
  (toothpicks (fun _ => true) ((0, 0), (0, 1)) n).card

def rule133 (left center right : Bool) : Bool :=
  (133 : ℕ).testBit (4 * left.toNat + 2 * center.toNat + right.toNat)

def cell133 : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | n + 1, i => rule133 (cell133 n (i - 1)) (cell133 n i) (cell133 n (i + 1))

def a267458 (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2 * n + 1), if cell133 n ((j : ℤ) - n) then 1 else 0

theorem main : ∀ n : ℕ,
    (a182838 n : ℚ) = ((a182840 (n + 1) : ℚ) + (a267458 (n + 1) : ℚ) - 2) / 4 := by
  sorry

end OMA.S_oeis_a182838
