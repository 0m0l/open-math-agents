import Mathlib

/-!
# Optimality of greedy burning for tooth-dominant comb graphs

Source: https://arxiv.org/abs/2603.00304 (Conjecture 2 of J. Peca-Medlin, Burning rooted graph
products, v1, the only revision; GreedyComb is its Algorithm 1, completed by Algorithm 2)

The comb `C_{n,m}` has a spine `s_1 s_2 ⋯ s_n` (a path on `n` vertices) and, for each `j`, a
tooth `s_j = t_{j,1}, t_{j,2}, …, t_{j,m}` (a path on `m` vertices hanging from `s_j`), so it has
`nm` vertices. The burning number `b(G)` is the least `T` for which there are vertices
`x_1, …, x_T` with `V(G) = ⋃_{k=1}^{T} B(x_k, T - k)`, where `B(x, r)` is the ball of radius `r`
in the graph metric (the fire lit in round `k` has spread to distance `T - k` after round `T`).

For `n ≤ m`, `T ≥ n` and `S ∈ {1, …, n}`, the procedure `GreedyComb(T; n, m; S)` is:
1. Light the first fire, of radius `T - 1`, at `x_1 = s_S`. It burns the whole spine; on each
   tooth `j` the unburned vertices `t_{j,i}`, `i > T - |j - S|`, form a vertical segment (if
   nonempty), read from its top vertex down to the leaf `t_{j,m}`.
2. For `k = 2, 3, …, T`, as long as some vertex is unburned: take a longest remaining segment
   `P`, with `ℓ` vertices (ties broken arbitrarily). If `ℓ ≥ T - k + 1`, light `x_k` at the
   vertex of `P` at distance `T - k` from its top vertex; otherwise light `x_k` at the bottom
   vertex of `P`. Remove from `P` its vertices within distance `T - k` of `x_k` (only `P` is
   updated) and keep what is left of `P`, if anything, as a segment.
`GreedyComb(T; n, m; S)` succeeds if no segment is left after at most `T` fires (its fires are
then a burning sequence, so `b(C_{n,m}) ≤ T`), and `T^(S)_greedy(n, m)` is the least `T` for
which it succeeds.

Conjecture 2: if `n ≤ m`, then `b(C_{n,m}) = min {T^(S)_greedy(n, m) : S = 1, 2, …, n}`.

Conventions:
- `n`, `m` are natural numbers with `2 ≤ n ≤ m`. The source takes `n`, `m` positive, but at
  `n = 1` its Algorithm 1 and its prose disagree (see the `n = 1` bullet below), so `n = 1` is
  left out and the statement is the conjectured equality for every pair with `2 ≤ n ≤ m`.
- Vertices of `C_{n,m}` are pairs `(j, i) : Fin n × Fin m`, 0-indexed: `(j, i)` is the source's
  `t_{j+1,i+1}`, so depth `i = 0` is the spine and `(j, 0)` is `s_{j+1}`. The edges are the tooth
  edges `(j, i) — (j, i + 1)` and the spine edges `(j, 0) — (j + 1, 0)`
  (`SimpleGraph.fromRel`, which makes the relation symmetric and drops loops).
- `b(G)` is `burningNumber G`, an `sInf` over the lengths `T` of covering sequences; the set is
  nonempty for a finite graph (a fire on every vertex), so this is the least such `T`. The fire
  `x k`, `k : Fin T`, is the source's `x_{k+1}`, of radius `T - 1 - k`. Distances are
  `SimpleGraph.edist`, valued in `ℕ∞` (no junk value for unreachable pairs). This covering form
  is the one the source uses; it does not ask fires to be distinct or unburned.
- The tooth `S` of the first fire is `S : Fin n`, the source's `S.val + 1`.
- State of the procedure: the list, over the teeth `j = 0, …, n - 1` from left to right, of the
  finite set of depths of the unburned vertices of tooth `j`, which is its segment (an empty set
  is a removed or absent segment; segments are always final intervals of depths of one tooth).
  After the first fire, entry `j` is `firstSegments m T S j`, the depths `i < m` with
  `T - 1 < |j - S| + i`: in a comb, `|j - S| + i` is the distance from `(S, 0)` to `(j, i)`
  (`Nat.dist a b = |a - b|`); this is the source's set `i > T - |j - S|` in 0-indexed depths.
- Two vertices of one tooth are at distance the difference of their depths, so in `greedyStep`
  the vertex at distance `r` below the top vertex of `P` has depth `min P + r`, the bottom vertex
  is `max P`, and the removed set is `{i ∈ P : |i - x| ≤ r}`; the kept depths are written
  `x + r < i ∨ i + r < x`. Only the chosen segment changes.
- Ties: `List.argmax` over the tooth indices takes the leftmost longest segment. Success does not
  depend on this choice: a segment is determined by its tooth and its length, the step depends
  only on the length, so the multiset of segment lengths evolves the same way for every choice.
- Rounds: `greedyRounds (T - 1)` runs rounds `k = 2, …, T`, with radii `T - k = T - 2, …, 0` in
  this order. When no vertex is unburned a round changes nothing, which models the clause as
  long as some vertex is unburned. `GreedySucceeds` asks that every segment is empty at the end.
  The state is a list rather than a function on `Fin n`, so that small cases evaluate quickly.
- `greedyTime n m S` is the least `T ≥ n` for which the procedure succeeds (an `sInf`; the set is
  nonempty, as for `T ≥ n + m - 1` the first fire burns everything). The source takes the least
  `T ≥ 1`, but describes the procedure in this regime only for `T ≥ n`, where the first fire
  burns the spine; both minima agree, since a success with `T` fires yields a burning sequence of
  length `T`, and `b(C_{n,m}) ≥ b(C_{n,n}) = n` for `m ≥ n` (the source's Lemma 2 and its
  monotonicity bound (2)).
- For `n = m`, Algorithm 1 enters its spine-dominant branch, which places `T - m` spine fires
  before the fire chosen by `S`; for `T = n` that is no fire, so both procedures coincide at
  `T = n`, where `GreedyComb(n; n, n; 1)` succeeds (proof of the source's Lemma 2). Hence the
  minimum over `S` is `n` for either reading of the case `n = m`, and the statement does not
  depend on it.
- For `n = 1`, `C_{1,m}` is the path `P_m` and `s_1` is an end vertex. The source's prose says
  that `GreedyComb` is then the usual greedy burning of a path, with `⌈√m⌉` fires, but its
  Algorithm 1 lights `x_1` at `s_1`, and its formula
  `nM(T) = T^2 + (n - 2)T + 1 + r(n - r) - n(n - 1)` gives `M(T) = T^2 - T + 1` at `n = 1`. The
  statement follows Algorithm 1 as written. Read that way the equality would fail at `n = 1`,
  `m = 4` (`b(P_4) = 2`, while `GreedyComb(2; 1, 4; 1)` leaves the leaf unburned, so the
  minimum over `S` is `3`); read with the prose it is the known value `b(P_m) = ⌈√m⌉`. Because
  of this inconsistency the statement starts at `n = 2`, where the two descriptions agree.
- The minimum over `S = 1, …, n` is `⨅ S : Fin n`, a minimum over a nonempty finite set of
  natural numbers since `2 ≤ n`.

Credit: @cenyejinxi
-/

namespace OMA.S_peca_medlin_comb_greedy_burning

/-- The comb `C_{n,m}` on `Fin n × Fin m`: `(j, i)` is the vertex at depth `i` of tooth `j`
(the source's `t_{j+1,i+1}`); depth `0` is the spine. Tooth edges join `(j, i)` and
`(j, i + 1)`, spine edges join `(j, 0)` and `(j + 1, 0)`. -/
def comb (n m : ℕ) : SimpleGraph (Fin n × Fin m) :=
  SimpleGraph.fromRel fun x y =>
    (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨
      (x.2.val = 0 ∧ y.2.val = 0 ∧ x.1.val + 1 = y.1.val)

/-- `x` is a burning sequence of length `T` for `G`: the balls `B(x k, T - 1 - k)`, `k < T`,
cover all vertices (the source's `x_{k+1}`, of radius `T - (k + 1)`). -/
def IsBurningSeq {V : Type*} (G : SimpleGraph V) (T : ℕ) (x : Fin T → V) : Prop :=
  ∀ v : V, ∃ k : Fin T, G.edist (x k) v ≤ ((T - 1 - k.val : ℕ) : ℕ∞)

/-- The burning number `b(G)`: the least `T` for which `G` has a burning sequence of length
`T`. -/
noncomputable def burningNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {T : ℕ | ∃ x : Fin T → V, IsBurningSeq G T x}

/-- The segment of tooth `j` after the first fire, lit at `(S, 0)` with radius `T - 1`: the depths
`i < m` with `T - 1 < |j - S| + i`, where `|j - S| + i` is the distance in `C_{n,m}` from
`(S, 0)` to `(j, i)`. -/
def firstSegments {n : ℕ} (m T : ℕ) (S j : Fin n) : Finset ℕ :=
  (Finset.range m).filter fun i => T - 1 < Nat.dist j.val S.val + i

/-- One round of the greedy completion (Algorithm 2 of the source) with burning radius `r`
(`r = T - k` in round `k`). `segs` lists the teeth from left to right: `segs[j]` is the set of
depths of the unburned vertices of tooth `j`. A longest segment `P = segs[j]` is chosen (the
leftmost one among ties). If `P` is nonempty, the fire `x` is at depth `min P + r` when `P` has
at least `r + 1` vertices, and at depth `max P` otherwise; the depths `i ∈ P` with
`|i - x| ≤ r` are removed from `P`, and no other segment changes. If every segment is empty,
nothing changes. -/
def greedyStep (r : ℕ) (segs : List (Finset ℕ)) : List (Finset ℕ) :=
  match (List.finRange segs.length).argmax (fun j => segs[j].card) with
  | none => segs
  | some j =>
    if h : segs[j].Nonempty then
      let x := if r + 1 ≤ segs[j].card then segs[j].min' h + r else segs[j].max' h
      segs.set j (segs[j].filter fun i => x + r < i ∨ i + r < x)
    else segs

/-- `greedyRounds r segs` runs greedy rounds with radii `r - 1, r - 2, …, 0`, in this order. -/
def greedyRounds : ℕ → List (Finset ℕ) → List (Finset ℕ)
  | 0, segs => segs
  | r + 1, segs => greedyRounds r (greedyStep r segs)

/-- `GreedyComb(T; n, m; S + 1)` succeeds: after the first fire (which leaves the segments
`firstSegments m T S j` of the teeth `j = 0, …, n - 1`) and the rounds `k = 2, …, T` (radii
`T - 2, …, 0`), no unburned vertex is left. -/
def GreedySucceeds (n m T : ℕ) (S : Fin n) : Prop :=
  ∀ P ∈ greedyRounds (T - 1) ((List.finRange n).map (firstSegments m T S)), P = ∅

/-- `T^(S+1)_greedy(n, m)`: the least `T ≥ n` for which `GreedyComb(T; n, m; S + 1)`
succeeds. -/
noncomputable def greedyTime (n m : ℕ) (S : Fin n) : ℕ :=
  sInf {T : ℕ | n ≤ T ∧ GreedySucceeds n m T S}

theorem main : ∀ n m : ℕ, 2 ≤ n → n ≤ m →
    burningNumber (comb n m) = ⨅ S : Fin n, greedyTime n m S := by
  sorry

end OMA.S_peca_medlin_comb_greedy_burning
