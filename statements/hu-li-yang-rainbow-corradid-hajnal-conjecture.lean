import Mathlib

/-!
# Vertex-disjoint rainbow triangles: lowering the threshold n ≥ 40k

Source: https://arxiv.org/abs/2510.01880 (Liu, Ning, Tian, v2: Conjecture 2 and Theorem 5; the
question below is the one posed at https://lefttosolve.com/p/hu-li-yang-rainbow-corradid-hajnal-conjecture)

All graphs are finite and simple. An edge-colouring of a graph `G` is a map `c : E(G) → ℕ`
(any map: adjacent edges may share a colour). The colour degree `d^c(v)` of a vertex `v` is the
number of distinct colours appearing on the edges incident with `v`, and the minimum colour degree
is `δ^c(G) = min {d^c(v) : v ∈ V(G)}`. A triangle is rainbow if its three edges receive three
different colours. In `k` vertex-disjoint rainbow triangles each triangle is rainbow on its own:
the same colour may appear in two different triangles.

Conjecture 2 (Hu, Li, Yang): for positive integers `n, k` with `n ≥ 3k`, every edge-coloured
graph `G` on `n` vertices with `δ^c(G) ≥ (n + k)/2` contains `k` vertex-disjoint rainbow
triangles. It is known for `k = 1, 2`; Lo and Williams showed that it fails when `n ≤ 17k/5`, up
to lower-order terms; Theorem 5 of the source proves it whenever `n ≥ 40k`.

Question: prove or disprove that there is a constant `c < 40` such that for every `k ≥ 1` and
every `n ≥ ck`, every edge-coloured graph `G` on `n` vertices with `δ^c(G) ≥ (n + k)/2` contains
`k` vertex-disjoint rainbow triangles.

Conventions:
- The question is prove-or-disprove; `main` states the affirmative answer (some real `c < 40`
  works). A disproof proves the negation of `main`.
- `c` is any real number below 40 (not required to be an integer or positive); `k` and `n` are
  natural numbers, and `n ≥ ck` is the real inequality `c * k ≤ n`.
- The graph is `G : SimpleGraph (Fin n)`; every graph on `n` vertices is isomorphic to one of these.
- The colouring is Mathlib's `G.EdgeLabeling ℕ`, which is by definition a map `G.edgeSet → ℕ`,
  that is, the source's `c : E(G) → ℕ`; no properness is assumed. `C.get a b h` is the colour of
  the edge `ab` (given `h : G.Adj a b`).
- `colorDegree C v` is the `Set.ncard` of the set of colours `C e` of the edges `e` of `G` with
  `v ∈ e`; this set is finite, so `ncard` is its number of elements.
- `δ^c(G) ≥ (n + k)/2` is stated as `n + k ≤ 2 * colorDegree C v` for every vertex `v`, in `ℕ`
  without division. For `n ≥ 1` this is the condition on the minimum. The case `n = 0` (where
  the condition holds vacuously) only arises for `c ≤ 0`, and no `c < 3` can work anyway: for
  `k ≥ 2` a rainbow complete graph on `3k - 1` vertices satisfies the colour degree condition
  but has no `k` disjoint triangles. So this choice does not change the answer.
- `k` vertex-disjoint rainbow triangles are given by `t : Fin k → Fin 3 → Fin n` whose `3k`
  values `t i j` are pairwise distinct (the map `(i, j) ↦ t i j` is injective) and such that for
  each `i` the vertices `t i 0, t i 1, t i 2` span a rainbow triangle of `G`.
- The hypothesis `n ≥ 3k` of Conjecture 2 is not part of the question, so it is not assumed; it
  follows from `n ≥ ck` for every `c ≥ 3`, and smaller `c` fail as noted above.

Not stated here: the anti-Ramsey half of the source (Conjecture 1 on `ar(n, kC₃)`, which the
source disproves), and Conjecture 2 over its full range `n ≥ 3k`, which the Lo–Williams
constructions refute.

Credit: @cenyejinxi
-/

namespace OMA.S_hu_li_yang_rainbow_corradid_hajnal_conjecture

/-- The colour degree of `v`: the number of distinct colours on the edges of `G` at `v`. -/
noncomputable def colorDegree {V : Type} {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (v : V) : ℕ :=
  Set.ncard {x : ℕ | ∃ e : G.edgeSet, v ∈ (e : Sym2 V) ∧ C e = x}

/-- `a, b, c` span a triangle of `G` whose three edges have three different colours under `C`. -/
def IsRainbowTriangle {V : Type} {G : SimpleGraph V} (C : G.EdgeLabeling ℕ) (a b c : V) : Prop :=
  ∃ (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
    C.get a b hab ≠ C.get b c hbc ∧ C.get a b hab ≠ C.get a c hac ∧
      C.get b c hbc ≠ C.get a c hac

/-- `G` contains `k` pairwise vertex-disjoint triangles, each of them rainbow under `C`:
`t i 0, t i 1, t i 2` are the vertices of the `i`-th triangle, and all `3k` of them are distinct. -/
def HasDisjointRainbowTriangles {V : Type} {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (k : ℕ) : Prop :=
  ∃ t : Fin k → Fin 3 → V, Function.Injective (fun p : Fin k × Fin 3 => t p.1 p.2) ∧
    ∀ i, IsRainbowTriangle C (t i 0) (t i 1) (t i 2)

/-- Some constant `c < 40` replaces the threshold `n ≥ 40k` of Theorem 5 of the source. -/
theorem main : ∃ c : ℝ, c < 40 ∧ ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, c * k ≤ n →
    ∀ (G : SimpleGraph (Fin n)) (C : G.EdgeLabeling ℕ),
      (∀ v, n + k ≤ 2 * colorDegree C v) → HasDisjointRainbowTriangles C k := by
  sorry

end OMA.S_hu_li_yang_rainbow_corradid_hajnal_conjecture
