import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Stabilization of the narrow D-toothpick triangle

Omar E. Pol's A194697 conjectures that for each fixed offset n ≥ 1, the
stage 2^k + n increment of the narrow triangle eventually equals twice
the stage n increment of its corner structure.

The narrow triangle uses the endpoint convention from the formalization of
A194443 by sturdy4days. At its right corner, translate the tip of the
horizontal incoming segment to (0, 0). The boundary of the old triangle
is a staircase through (0, 0), (-1, 0), (-1, 1), (-2, 1), (-2, 2), …
and the active side of the wedge is x ≤ 2y. The staircase is already
present at corner stage zero. To count the first n stages, n + 1 stairs
suffice. Endpoints move by at most one in either coordinate per stage,
and the remote end of the staircase is inactive.

https://oeis.org/A194697
https://oeis.org/A194694
https://oeis.org/A194695
https://oeis.org/A194442
https://oeis.org/A194270
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a194443.lean

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_oeis_a194697

abbrev Point := ℤ × ℤ
abbrev Edge := Point × Point

def mkEdge (u v : Point) : Edge :=
  if u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 ≤ v.2) then (u, v) else (v, u)

def isDiag (e : Edge) : Bool :=
  e.1.1 != e.2.1 && e.1.2 != e.2.2

/-- The opposite diagonal of the same unit cell, when e is diagonal. -/
def oppDiag (e : Edge) : Edge :=
  mkEdge (e.1.1, e.2.2) (e.2.1, e.1.2)

/-- Two outgoing directions at 135 degrees from the edge arriving at a tip. -/
def branchDirs (d : Point) : List Point :=
  if d.1 = 0 then [(1, d.2), (-1, d.2)]
  else if d.2 = 0 then [(d.1, 1), (d.1, -1)]
  else [(d.1, 0), (0, d.2)]

def neighbors (edges : Finset Edge) (v : Point) : Finset Point :=
  (edges.filter fun e => e.1 = v ∨ e.2 = v).image fun e =>
    if e.1 = v then e.2 else e.1

def rawCandidates (active : Point → Bool) (edges : Finset Edge) : Finset Edge :=
  let vertices := edges.biUnion fun e => {e.1, e.2}
  vertices.biUnion fun v =>
    let adjacent := neighbors edges v
    if adjacent.card = 1 ∧ active v = true then
      adjacent.biUnion fun u =>
        (branchDirs (v.1 - u.1, v.2 - u.2)).toFinset.image fun d =>
          mkEdge v (v.1 + d.1, v.2 + d.2)
    else ∅

/-- Add simultaneously, discarding overlaps with old edges and any crossings. -/
def addedEdges (active : Point → Bool) (edges : Finset Edge) : Finset Edge :=
  let free := (rawCandidates active edges).filter fun e =>
    e ∉ edges ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ edges)
  free.filter fun e => ¬ (isDiag e = true ∧ oppDiag e ∈ free)

def step (active : Point → Bool) (edges : Finset Edge) : Finset Edge :=
  edges ∪ addedEdges active edges

def narrowActive (p : Point) : Bool :=
  decide (p ≠ (0, 0) ∧ p.1 ≤ 2 * p.2 ∧ p.2 ≤ 2 * p.1)

def narrowSeed : Finset Edge :=
  {mkEdge (0, 0) (1, 1)}

/-- A194443, the increment of the narrow triangle A194442 at stage n. -/
def narrowCount : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => (addedEdges narrowActive ((step narrowActive)^[n] narrowSeed)).card

def cornerBoundary (stairs : ℕ) : Finset Edge :=
  (Finset.range stairs).biUnion fun i =>
    let x := (i : ℤ)
    {mkEdge (-x, x) (-x - 1, x), mkEdge (-x - 1, x) (-x - 1, x + 1)}

def cornerActive (stairs : ℕ) (p : Point) : Bool :=
  decide (p ≠ (-(stairs : ℤ), (stairs : ℤ)) ∧ p.1 ≤ 2 * p.2)

/-- The increment of the corner growth with a staircase of the given length. -/
def cornerCountWith (stairs : ℕ) (n : ℕ) : ℕ :=
  let active := cornerActive stairs
  match n with
  | 0 => 0
  | n + 1 => (addedEdges active ((step active)^[n] (cornerBoundary stairs))).card

/-- A194695, the increment of the corner structure A194694 at stage n. -/
def cornerCount (n : ℕ) : ℕ :=
  cornerCountWith (n + 1) n

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∀ᶠ k : ℕ in Filter.atTop, narrowCount (2 ^ k + n) = 2 * cornerCount n := by
  sorry

end OMA.S_oeis_a194697
