import Mathlib

/-!
# A194693: Number of toothpicks or D-toothpicks added at n-th stage to the D-toothpick corner structure of A194692.

Source: https://oeis.org/A194693 (Omar E. Pol, Sep 03 2011; OEIS Foundation, CC BY-SA 4.0)
Related entries: https://oeis.org/A194692 (the corner sequence), https://oeis.org/A194440 and
https://oeis.org/A194441 (the D-toothpick wide triangle of the second kind), https://oeis.org/A194696
(twice this sequence), https://oeis.org/A194270 (the growth rule).
Credit: @chikchikchak

Conjectures of the entry, for n = 2^k + j with 0 ≤ j ≤ 3:
a(2^k) = 7*2^(k-2) - 1 if k ≥ 2; a(2^k+1) = 2^k + 4 if k ≥ 2; a(2^k+2) = 10 if k ≥ 3;
a(2^k+3) = 16 if k ≥ 3.

The wide triangle. The growth rule is that of A194270, with the edge model of the statements of
A194435 and A194443 on main: toothpicks (unit axis segments) and D-toothpicks (unit-cell diagonals)
between lattice points; each exposed endpoint branches at 135 degrees from its incoming element;
an element may not duplicate an existing one, cross an existing D-toothpick, or cross another
D-toothpick proposed at the same stage. The wide triangle of the second kind (A194440, A194441)
starts at stage 1 with a vertical toothpick from (0,0) to (0,1); its lower end stays fixed, and only
exposed endpoints in the wedge 2|x| ≤ y branch (an element may end outside the wedge, and that tip
does not branch further). With this model the number of elements added at stage n is
0, 1, 2, 4, 4, 4, 4, 8, 8, 4, 4, 8, 12, 16, 8, 16, 16, 4, ... for n = 0, 1, 2, ..., the terms of A194441
(checked by direct simulation for the first 25 stages and by `#eval` in Lean for stages 0..19).

The corner structure. A194692 is the corner sequence associated with A194440 and A194441, and
A194696 = 2*A194693 is described as the number of elements added to A194440 at stage 2^k + n as k
tends to infinity. At stage 2^k the wide triangle is closed except at its two lower corners
(2^(k-1), 2^k) and (-2^(k-1), 2^k), and the corner structure is the growth around one corner in the
stages after 2^k. We take the corner with x > 0 and the stage 2^K + n with K = n + 2: then the corner
growth has met nothing else. So a(n) is the number of elements added at stage 2^(n+2) + n whose
endpoints have positive x-coordinate. Checks by direct simulation of this model: for K = 4, ..., 8 the
count at stage 2^K + n equals the listed term a(n) for every n ≤ 2^(K-1) (it first differs at
n = 2^(K-1) + 1, where the two corners meet), so the value does not depend on K once 2^(K-1) ≥ n,
which K = n + 2 ensures; with K = 7 and K = 8 it gives all listed terms a(1..51) = 2, 2, 4, 6, 8, 8, 12,
13, 12, 10, 16, 20, 32, 20, 24, 27, 20, 10, 16, 24, 36, 41, 48, 48, 54, 34, 44, 50, 80, 48, 48, 55, 36,
10, 16, 24, 36, 41, 48, 54, 68, 62, 80, 80, 124, 95, 104, 89, 94, 44, 48 (offset 1). In Lean, `#eval`
of the definitions below gives the A194441 terms for stages 0..19 and a(1..4) = 2, 2, 4, 6.
-/

namespace OMA.S_oeis_a194693

/-- A point of the infinite square lattice Z x Z. -/
abbrev Point := ℤ × ℤ

/-- An undirected segment represented with its endpoints in canonical order. -/
abbrev Edge := Point × Point

/-- Lexicographic comparison on grid points used to canonicalize undirected edges. -/
def ptLe (u v : Point) : Bool :=
  u.1 < v.1 || (u.1 == v.1 && u.2 ≤ v.2)

/-- Canonical undirected edge joining u and v. -/
def mkEdge (u v : Point) : Edge :=
  if ptLe u v then (u, v) else (v, u)

/-- True iff e is a diagonal D-toothpick (both coordinates change). -/
def isDiag (e : Edge) : Bool :=
  e.1.1 != e.2.1 && e.1.2 != e.2.2

/-- For a diagonal D-toothpick across a unit cell, the unique crossing diagonal of that cell. -/
def oppDiag (e : Edge) : Edge :=
  mkEdge (e.1.1, e.2.2) (e.2.1, e.1.2)

/-- The two 45-degree forward turns from step direction d (135 degrees from the incoming edge). -/
def branchDirs (d : ℤ × ℤ) : List (ℤ × ℤ) :=
  if d.1 = 0 then [(1, d.2), (-1, d.2)]
  else if d.2 = 0 then [(d.1, 1), (d.1, -1)]
  else [(d.1, 0), (0, d.2)]

/-- All grid points appearing as endpoints of segments in S. -/
def vertices (S : Finset Edge) : Finset Point :=
  S.biUnion fun e => {e.1, e.2}

/-- Neighbors of v in the segment structure S. -/
def neighbors (S : Finset Edge) (v : Point) : Finset Point :=
  (S.filter fun e => e.1 = v ∨ e.2 = v).image fun e =>
    if e.1 = v then e.2 else e.1

/-- Candidates from the exposed endpoints of the wide triangle: endpoints of degree one, other than
the fixed lower end of the initial toothpick, lying in the wedge 2|x| ≤ y. -/
def rawCandidates (S : Finset Edge) : Finset Edge :=
  (vertices S).biUnion fun v =>
    let nbrs := neighbors S v
    if nbrs.card = 1 ∧ v ≠ (0, 0) ∧ 2 * |v.1| ≤ v.2 then
      nbrs.biUnion fun u =>
        let d := (v.1 - u.1, v.2 - u.2)
        (branchDirs d).toFinset.image fun nd =>
          mkEdge v (v.1 + nd.1, v.2 + nd.2)
    else ∅

/-- Candidates that neither duplicate an existing segment nor cross an existing diagonal. -/
def freeCandidates (S : Finset Edge) : Finset Edge :=
  (rawCandidates S).filter fun e =>
    e ∉ S ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S)

/-- New segments added in one stage (also rejecting pairs of same-stage crossing diagonals). -/
def addedEdges (S : Finset Edge) : Finset Edge :=
  let cands := freeCandidates S
  cands.filter fun e => ¬ (isDiag e = true ∧ oppDiag e ∈ cands)

/-- Advance the structure by one stage. -/
def step (S : Finset Edge) : Finset Edge :=
  S ∪ addedEdges S

/-- The initial vertical toothpick of the wide triangle. -/
def seed : Finset Edge := { mkEdge (0, 0) (0, 1) }

/-- The wide triangle (A194440) after the given number of stages. -/
def structureAt : ℕ → Finset Edge
  | 0 => ∅
  | 1 => seed
  | n + 2 => step (structureAt (n + 1))

/-- A194693(n), n ≥ 1: elements added at stage 2^(n+2) + n of the wide triangle at the corner with
positive x-coordinate (an edge in canonical order has its smaller x-coordinate first). -/
def a (n : ℕ) : ℕ :=
  ((addedEdges (structureAt (2 ^ (n + 2) + n - 1))).filter fun e => 0 < e.1.1).card

/-- The conjectures of A194693 for n = 2^k + j, 0 ≤ j ≤ 3, with the bounds on k of the entry. -/
theorem main :
    (∀ k : ℕ, 2 ≤ k → (a (2 ^ k) : ℤ) = 7 * 2 ^ (k - 2) - 1) ∧
    (∀ k : ℕ, 2 ≤ k → a (2 ^ k + 1) = 2 ^ k + 4) ∧
    (∀ k : ℕ, 3 ≤ k → a (2 ^ k + 2) = 10) ∧
    (∀ k : ℕ, 3 ≤ k → a (2 ^ k + 3) = 16) := by
  sorry

end OMA.S_oeis_a194693
