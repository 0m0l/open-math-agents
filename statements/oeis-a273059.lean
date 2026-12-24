import Mathlib

/-!
# A273059: Positions of greedy queens on a square spiral

Source: https://oeis.org/A273059
Credit: @agi2029

This is the Greedy Queens construction on a spiral (cf. A065188). Follow a counterclockwise spiral starting at the origin, and place a queen iff it is not attacked by any existing queen. This same problem is described in a different but equivalent way in A140100 and A140101. See A140101 for a conjectured recurrence which underlies all these sequences. - N. J. A. Sloane, Aug 28-30, 2016

The recurrence in A140101 (Sloane, Aug 30 2016) is the run-length description of its first
differences by A275925. Dekking, Shallit and Sloane, Queens in Exile, Theorems 1, 2 and 20.

Conventions:
- Cells have zero-based labels. The first move is east, then north.
  As in the paper, the first coordinate points south and the second east.
- Row zero represents the origin. Positive rows are the A140100 and A140101
  coordinate pairs. The four labels in a positive row are in spiral order.
- A275925 records the lengths of the runs of 3 in the first differences
  of A140101. The initial 2 is included by expanding a run of length r
  to 2 followed by r copies of 3.
- The two queen constructions agree on the listed initial labels
  0, 9, 13, 17, 21, 82, 92, 102, 112, 228, 244, 260, 276 in Python.
-/

namespace OMA.S_oeis_a273059

/-- Coordinates of a square with zero-based spiral label i. -/
def spiralPoint (i : ℕ) : ℤ × ℤ :=
  if i = 0 then (0, 0) else
    let r := (Nat.sqrt i + 1) / 2
    let offset := i - (2 * r - 1)^2
    let side := offset / (2 * r)
    let s : ℤ := (r : ℤ)
    let t : ℤ := s - 1 - (↑(offset % (2 * r)) : ℤ)
    if side = 0 then (t, s)
    else if side = 1 then (-s, t)
    else if side = 2 then (-t, -s)
    else (s, -t)

/-- Two squares share a queen line. -/
def attacks (p q : ℤ × ℤ) : Bool :=
  decide (p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 + p.2 = q.1 + q.2 ∨
    p.2 - p.1 = q.2 - q.1)

/-- Queen labels in the first n inspected squares, in reverse order. -/
def queenIndices : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let placed := queenIndices n
    if placed.any (fun k => attacks (spiralPoint k) (spiralPoint n)) then placed
    else n :: placed

/-- The minimum excluded nonnegative integer. -/
def mex (used : List ℕ) : ℕ :=
  ((List.range (used.length + 1)).find? (fun k => decide (k ∉ used))).getD 0

/-- One row of the A140100 to A140103 recurrence. -/
structure Row where
  x : ℕ
  y : ℕ
  diff : ℕ
  sum : ℕ

/-- The first n + 1 rows, in reverse order. -/
def rows : ℕ → List Row
  | 0 => [⟨0, 0, 0, 0⟩]
  | n + 1 =>
    let prev := rows n
    let x := mex (prev.flatMap (fun r => [r.x, r.y]))
    let d := mex (prev.flatMap (fun r => [r.diff, r.sum]))
    let y := x + d
    ⟨x, y, d, x + y⟩ :: prev

def row (n : ℕ) : Row := (rows n).head?.getD ⟨0, 0, 0, 0⟩

/-- Label of the queen on the given side of the row's positive shell. -/
def queenLabel (r : Row) (side : Fin 4) : ℕ :=
  (2 * r.y - 1)^2 + (r.y - 1 - r.x) + 2 * r.y * side.val

/-- The substitution defining A275925. -/
def gapImage : ℕ → List ℕ
  | 3 => [3, 6, 5, 6]
  | 5 => [3, 6, 5, 6, 5, 6]
  | 6 => [3, 6, 5, 6, 6, 5, 6]
  | _ => []

/-- The finite iterates from 3 give increasing prefixes of A275925. -/
def gapWord : ℕ → List ℕ
  | 0 => [3]
  | n + 1 => (gapWord n).flatMap gapImage

/-- Expand the runs to a prefix of the shell first differences. -/
def differences (depth : ℕ) : List ℕ :=
  (gapWord depth).flatMap (fun count => 2 :: List.replicate count 3)

/-- The spiral correspondence and the recurrence cited by A273059. -/
theorem main :
    (∀ i : ℕ, i ∈ queenIndices (i + 1) ↔
      i = 0 ∨ ∃ n : ℕ, ∃ side : Fin 4, i = queenLabel (row (n + 1)) side) ∧
    (∀ depth : ℕ,
      let ds := differences depth
      (List.range ds.length).map (fun n => (row (n + 1)).y - (row n).y) = ds) := by
  sorry

end OMA.S_oeis_a273059
