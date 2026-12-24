import Mathlib

/-!
# Which ring of fused benzene units has the fewest maximal matchings?

Source: https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_621-638.pdf
(Chen, Huang and Lei, MATCH Commun. Math. Comput. Chem. 97 (2027) 621-638, Conjecture 3.1)
Problem page: https://lefttosolve.com/chemistry/p/hexacyclic-systems-maximal-matchings
Credit: @SpicyTrading

`h` hexagons `C i` (`i : ZMod h`) lie in a cyclic row. `C i` lies between the rungs `u (i-1) v (i-1)`
and `u i v i`. It is completed by a path from `u (i-1)` to `u i` and a path from `v (i-1)` to `v i`,
with new inner vertices, of lengths (2,2), (1,3), (3,1) for the types `α`, `β`, `γ`. In all three
cases the hexagon `C i` has exactly two inner vertices, called `x i` and `y i` here, so the graph
has `4 h` vertices.

The source states the conjecture for `h ≥ 5`. Its lower half fails at `h = 5` (the word `βββγγ` has 813
maximal matchings, `βββββ` has 826), so the problem starts at `h = 6`.
-/

namespace OMA.S_hexacyclic_systems_maximal_matchings

/-- The three types of a hexagon in the row. -/
inductive HexType
  | α
  | β
  | γ

/-- The `4 h` vertices: the rung ends `u i`, `v i` and the two inner vertices `x i`, `y i` of the
hexagon `C i`, for `i` modulo `h`. -/
inductive Vertex (h : ℕ)
  | u (i : ZMod h)
  | v (i : ZMod h)
  | x (i : ZMod h)
  | y (i : ZMod h)

open HexType Vertex

/-- The path of the hexagon `C i` from `u (i-1)` to `u i`: length 2, 1, 3 for type `α`, `β`, `γ`. -/
def upperPath {h : ℕ} (i : ZMod h) : HexType → List (Vertex h)
  | α => [u (i - 1), x i, u i]
  | β => [u (i - 1), u i]
  | γ => [u (i - 1), x i, y i, u i]

/-- The path of the hexagon `C i` from `v (i-1)` to `v i`: length 2, 3, 1 for type `α`, `β`, `γ`. -/
def lowerPath {h : ℕ} (i : ZMod h) : HexType → List (Vertex h)
  | α => [v (i - 1), y i, v i]
  | β => [v (i - 1), x i, y i, v i]
  | γ => [v (i - 1), v i]

/-- The hexacyclic system `F_w` of a cyclic word `w` of `h` hexagon types. Two vertices are adjacent
when they are the two ends of a rung `u i v i`, or consecutive on the upper or lower path of some
hexagon `C i` (`[a, b] <:+: l` says that `a, b` are consecutive in the list `l`). -/
def hexacyclicSystem {h : ℕ} (w : ZMod h → HexType) : SimpleGraph (Vertex h) :=
  SimpleGraph.fromRel fun a b => ∃ i : ZMod h,
    (a = u i ∧ b = v i) ∨ [a, b] <:+: upperPath i (w i) ∨ [a, b] <:+: lowerPath i (w i)

/-- `ζ(G)`: the number of maximal matchings of `G`. A matching is a subgraph in which every vertex has
exactly one neighbour; it is maximal if it is not contained in a larger matching. -/
noncomputable def zeta {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {M : G.Subgraph // Maximal (fun M' : G.Subgraph => M'.IsMatching) M}

/-- For every `h ≥ 6` and every word `w` of length `h`, the number of maximal matchings of `F_w` is at
least that of `F_{ββ⋯β}` and at most that of `F_{αα⋯α}`. -/
theorem main : ∀ h : ℕ, 6 ≤ h → ∀ w : ZMod h → HexType,
    zeta (hexacyclicSystem fun _ : ZMod h => β) ≤ zeta (hexacyclicSystem w) ∧
      zeta (hexacyclicSystem w) ≤ zeta (hexacyclicSystem fun _ : ZMod h => α) := by
  sorry

end OMA.S_hexacyclic_systems_maximal_matchings
