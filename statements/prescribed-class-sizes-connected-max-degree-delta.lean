import Mathlib

/-!
# Prescribing color class sizes in connected graphs of maximum degree Δ

Source: https://arxiv.org/abs/2612.29071 (Question 7.1 of J. Kim and Z. Xiang, Prescribing color
class sizes under an Ore-type degree condition, v1, December 2026)

All graphs are finite and simple. For a list `b` of positive integers with sum `n`, a `b`-coloring
of an `n`-vertex graph `G` is a partition of its vertex set `V(G)` into independent sets whose sizes
are the entries of `b`; the number of classes may be arbitrary.

Question 7.1. Let `G` be a connected graph on `n` vertices with maximum degree `Δ ≥ 1`. Suppose
that `G` is neither a complete graph nor an odd cycle, and that `G ≠ K_{Δ,Δ}` when `Δ` is odd.
Write `n = Δ s + m` with `0 ≤ m < Δ`. Does `G` have a `b`-coloring for every list `b` of positive
integers with sum `n` in which every entry is at most `s + 1` and at most `m` entries equal
`s + 1`?

(Since every edge has degree sum at most `2Δ`, the paper's Theorem 1.1 gives the analogous
conclusion with `Δ + 1` in place of `Δ`, for every graph of maximum degree at most `Δ` and with no
exceptions. For lists of length `Δ` the question is the Chen–Lih–Wu equitable `Δ`-coloring
conjecture.)

Conventions:
- The question is yes/no. `main` states the affirmative answer: every such `G` has a `b`-coloring
  for every such list `b`. A disproof of `main` answers the question in the negative.
- `G : SimpleGraph V` on a finite type `V : Type`, and `n = Fintype.card V`. Connected is
  `G.Connected` (which includes `V` nonempty). The maximum degree is `G.maxDegree`, named `Δ`,
  with `1 ≤ Δ` as in the source.
- Complete graph: `G = ⊤` (every two distinct vertices are adjacent); the hypothesis is `G ≠ ⊤`.
- Odd cycle: `G` is isomorphic (`≃g`) to `SimpleGraph.cycleGraph k`, the cycle on `Fin k`, for
  an odd `k ≥ 3`; the hypothesis is that there is no such isomorphism.
- `K_{Δ,Δ}` is `completeBipartiteGraph (Fin Δ) (Fin Δ)`, and `G ≠ K_{Δ,Δ}` is read up to
  isomorphism: for odd `Δ` there is no isomorphism from `G` to it.
- `s` and `m` are natural numbers with `n = Δ * s + m` and `m < Δ`, so `s = n / Δ` and
  `m = n % Δ`. Here `s ≥ 1` holds automatically, since `n ≥ Δ + 1`; it is not assumed.
- A list `b = (b_1, ..., b_r)` is `b : Fin r → ℕ` for an arbitrary length `r` (indices start at
  `0`; the order of the entries does not matter). Positive entries: `0 < b j`. Sum `n`:
  `∑ j, b j = Fintype.card V`. Every entry at most `s + 1`: `b j ≤ s + 1`. At most `m` entries
  equal `s + 1`: at most `m` indices `j` have `b j = s + 1`.
- A `b`-coloring is a family `I : Fin r → Finset V` of sets that cover `V`, are pairwise disjoint,
  are independent sets of `G` (`SimpleGraph.IsIndepSet`) and satisfy `(I j).card = b j`; see
  `IsBColoring`. Its classes are nonempty because the entries are positive.

Credit: @cenyejinxi
-/

namespace OMA.S_prescribed_class_sizes_connected_max_degree_delta

/-- `I` is a `b`-coloring of `G` for the list `b = (b 0, ..., b (r - 1))`: the sets `I j` partition
the vertex set (they cover it and are pairwise disjoint), each `I j` is an independent set of `G`,
and `I j` has exactly `b j` elements. -/
def IsBColoring {V : Type} (G : SimpleGraph V) {r : ℕ} (b : Fin r → ℕ) (I : Fin r → Finset V) :
    Prop :=
  (∀ v : V, ∃ j, v ∈ I j) ∧ (∀ i j, i ≠ j → Disjoint (I i) (I j)) ∧
    (∀ j, G.IsIndepSet (I j : Set V)) ∧ ∀ j, (I j).card = b j

/-- Question 7.1 of Kim and Xiang, stated in the affirmative. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ s m : ℕ),
      G.Connected → G.maxDegree = Δ → 1 ≤ Δ → G ≠ ⊤ →
      (∀ k : ℕ, 3 ≤ k → Odd k → IsEmpty (G ≃g SimpleGraph.cycleGraph k)) →
      (Odd Δ → IsEmpty (G ≃g completeBipartiteGraph (Fin Δ) (Fin Δ))) →
      Fintype.card V = Δ * s + m → m < Δ →
      ∀ (r : ℕ) (b : Fin r → ℕ), (∀ j, 0 < b j) → ∑ j, b j = Fintype.card V →
        (∀ j, b j ≤ s + 1) → (Finset.univ.filter fun j => b j = s + 1).card ≤ m →
        ∃ I : Fin r → Finset V, IsBColoring G b I := by
  sorry

end OMA.S_prescribed_class_sizes_connected_max_degree_delta
