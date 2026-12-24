import Mathlib

/-!
# TSP (shortest covering tour) in solid grid graphs

Source: https://topp.openproblem.net/p54 (E. M. Arkin, S. P. Fekete, K. Islam, H. Meijer,
J. S. B. Mitchell, Y. Núñez-Rodríguez, V. Polishchuk, D. Rappaport and H. Xiao, Not being (super)
thin or solid is hard: a study of grid Hamiltonicity, Comput. Geom. 42 (2009); C. Umans and
W. Lenhart, Hamiltonian cycles in solid grid graphs, FOCS 1997)
Problem: https://lefttosolve.com/p/e-topp54-solid-grid-tsp
Credit: @nlhoahiep

Question, as the source states it: "Given a solid grid graph (finite induced subgraph of Z² with
no holes), can a shortest closed walk visiting all vertices be computed in polynomial time?"

Conventions:
* A grid graph is a finite set `V ⊆ ℤ²` with the edges joining points at distance `1` (the induced
  subgraph of the lattice). It has no holes if every bounded face of its plane embedding is a unit
  square. Equivalently (by the 4/8 duality of digital topology) no point of `ℤ² \ V` lies in a
  finite component of `ℤ² \ V` for 8-adjacency (points differing by at most `1` in each
  coordinate): a non-square bounded face contains a missing lattice point, whose 8-component stays
  inside the face, and a finite 8-component of missing points is enclosed by a 4-connected cycle of
  `V`. That form is used here (`NoHoles`).
* A closed walk visiting all vertices exists only for a connected graph, so only connected `V` are
  asked about (`Connected4`).
* A closed walk is a list `W` of points of `V`, consecutive points adjacent, with first point equal
  to the last; it visits all vertices if every point of `V` occurs in it. Its length (number of
  edges) is `W.length - 1`; for `V` a single point the walk `[v]` has length `0`. A shortest one is
  one whose length is at most that of every closed walk visiting all vertices.
* Polynomial time: a deterministic polynomial-time finite-alphabet TM2 machine (Mathlib's
  `Turing.TM2ComputableInPolyTime`) with input and output alphabet `Bool`, given the points of `V`
  in any order without repetition, and outputting a shortest closed walk.
* Encoding: two-bit symbols `[true, d]` (digit `d`) and `[false, true]` (end of a number). An integer
  is its sign digit (`true` for negative) then the binary digits (`Nat.bits`) of its absolute value,
  then end. A point is its two coordinates; a list of points is their concatenation.

`main` states the positive answer (a polynomial-time algorithm). Its negation answers the question
in the negative (NP-hardness would show it under `P ≠ NP`).
-/

namespace OMA.S_e_topp54_solid_grid_tsp

/-- `g` is computable in deterministic polynomial time by a finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- Grid adjacency: the points are at distance `1`. -/
def Adj4 (p q : ℤ × ℤ) : Prop :=
  |p.1 - q.1| + |p.2 - q.2| = 1

/-- 8-adjacency: distinct points differing by at most `1` in each coordinate. -/
def Adj8 (p q : ℤ × ℤ) : Prop :=
  p ≠ q ∧ |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1

/-- The grid graph on `V` is connected. -/
def Connected4 (V : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ V, ∀ q ∈ V,
    Relation.ReflTransGen (fun a b => a ∈ V ∧ b ∈ V ∧ Adj4 a b) p q

/-- No holes: every point outside `V` lies in an infinite 8-connected component of `ℤ² \ V`. -/
def NoHoles (V : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∉ V,
    {q | Relation.ReflTransGen (fun a b => a ∉ V ∧ b ∉ V ∧ Adj8 a b) p q}.Infinite

/-- `W` is a closed walk in the grid graph on `V` visiting every vertex. -/
def IsCoveringTour (V : Finset (ℤ × ℤ)) (W : List (ℤ × ℤ)) : Prop :=
  W ≠ [] ∧ W.head? = W.getLast? ∧ (∀ p ∈ W, p ∈ V) ∧ (∀ v ∈ V, v ∈ W) ∧
    List.IsChain Adj4 W

/-- Two-bit symbol for a digit. -/
def digit (d : Bool) : List Bool := [true, d]

/-- An integer: sign digit, binary digits of the absolute value, end of number. -/
def encodeInt (z : ℤ) : List Bool :=
  digit (decide (z < 0)) ++ (Nat.bits z.natAbs).flatMap digit ++ [false, true]

/-- A list of points. -/
def encodePoints (L : List (ℤ × ℤ)) : List Bool :=
  L.flatMap fun p => encodeInt p.1 ++ encodeInt p.2

/-- A shortest closed walk visiting all vertices of a solid grid graph can be computed in
polynomial time. -/
theorem main :
    ∃ g : List Bool → List Bool, PolyTimeFun g ∧
      ∀ L : List (ℤ × ℤ), L.Nodup → L ≠ [] → Connected4 L.toFinset → NoHoles L.toFinset →
        ∃ W, g (encodePoints L) = encodePoints W ∧ IsCoveringTour L.toFinset W ∧
          ∀ W', IsCoveringTour L.toFinset W' → W.length ≤ W'.length := by
  sorry

end OMA.S_e_topp54_solid_grid_tsp
