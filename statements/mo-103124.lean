import Mathlib

/-!
# MathOverflow 103124: Alternating path parity under blossom contraction in Edmonds-Gallai

Source: https://mathoverflow.net/questions/103124

Let `G` be a finite simple graph, `M` a maximal matching of `G`, `X` the set of vertices of `G`
unmatched by `M`, `B` an `M`-blossom of `G` (belonging to any `M`-flower from `X`, not
necessarily with empty stem), and `v` a vertex of `G` outside `B` (so `v` is a vertex of the
shrunk graph `G / B`). Given an `M`-alternating simple path from `X` to `v` in `G`, there exists
an `(M / B)`-alternating simple path from the `(M / B)`-unmatched vertices of `G / B` to `v` in
`G / B` whose length has the same parity as the length of the original path.
-/

namespace OMA.S_mo_103124

/-- A spanning subgraph `M` of `G` is a matching of `G` if `M ≤ G` and every vertex is incident
to at most one edge of `M`. -/
def IsMatching {V : Type} (G M : SimpleGraph V) : Prop :=
  M ≤ G ∧ ∀ u w₁ w₂ : V, M.Adj u w₁ → M.Adj u w₂ → w₁ = w₂

/-- A matching `M` of `G` is maximal if every edge of `G` has at least one endpoint matched by
`M` (equivalently, no edge of `G` outside `M` can be added to `M` while preserving `IsMatching`). -/
def IsMaximalMatching {V : Type} (G M : SimpleGraph V) : Prop :=
  IsMatching G M ∧ ∀ u w : V, G.Adj u w → (∃ y : V, M.Adj u y) ∨ (∃ y : V, M.Adj w y)

/-- The set `X` of vertices unmatched by `M`. -/
def unmatchedVertices {V : Type} (M : SimpleGraph V) : Set V :=
  { u : V | ∀ y : V, ¬ M.Adj u y }

/-- A vertex sequence `p : Fin (n + 1) → V` is a simple `M`-alternating path of length `n` in `G`
starting from `unmatchedVertices M`: it is injective, starts at an `M`-unmatched vertex, follows
edges of `G`, and alternates between non-`M` edges (even indices, since `p 0` is unmatched) and
`M` edges (odd indices). -/
def IsAlternatingPath {V : Type} (G M : SimpleGraph V) {n : ℕ} (p : Fin (n + 1) → V) : Prop :=
  Function.Injective p ∧
  p ⟨0, Nat.zero_lt_succ n⟩ ∈ unmatchedVertices M ∧
  (∀ i : Fin n, G.Adj (p ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (p ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) ∧
  (∀ i : Fin n, (M.Adj (p ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (p ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) ↔
    i.1 % 2 = 1))

/-- A subset `B` of vertices is an `M`-blossom of `G` if there is an `M`-flower consisting of an
even-length simple `M`-alternating stem `stem : Fin (2 * k + 1) → V` from `unmatchedVertices M` to
a base vertex `stem (2 * k)` and an odd simple cycle `cyc : Fin (2 * r + 1) → V` (`1 ≤ r`) of
vertices `B` based at `cyc 0 = stem (2 * k)`, vertex-disjoint from the stem except at the base,
whose edges alternate in `M`. -/
def IsBlossom {V : Type} (G M : SimpleGraph V) (B : Set V) : Prop :=
  ∃ (k r : ℕ) (_ : 1 ≤ r)
    (stem : Fin (2 * k + 1) → V) (cyc : Fin (2 * r + 1) → V),
    IsAlternatingPath G M stem ∧
    Function.Injective cyc ∧
    cyc ⟨0, Nat.zero_lt_succ (2 * r)⟩ = stem ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ ∧
    B = { u : V | ∃ j : Fin (2 * r + 1), cyc j = u } ∧
    (∀ i : Fin (2 * k), stem ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ∉ B) ∧
    (∀ j : Fin (2 * r),
      G.Adj (cyc ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (cyc ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) ∧
    G.Adj (cyc ⟨2 * r, Nat.lt_succ_self (2 * r)⟩) (cyc ⟨0, Nat.zero_lt_succ (2 * r)⟩) ∧
    (∀ j : Fin (2 * r),
      (M.Adj (cyc ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (cyc ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) ↔
        j.1 % 2 = 1)) ∧
    ¬ M.Adj (cyc ⟨2 * r, Nat.lt_succ_self (2 * r)⟩) (cyc ⟨0, Nat.zero_lt_succ (2 * r)⟩)

/-- The vertex type of the contracted graph `G / B`, with `some u` representing a vertex `u ∉ B`
and `none` representing the shrunk blossom vertex. -/
abbrev ContractVert (V : Type) (B : Set V) : Type :=
  Option { u : V // u ∉ B }

/-- Pre-adjacency relation on `ContractVert V B` induced by a graph `H` on `V` upon shrinking `B`. -/
def contractRel {V : Type} (H : SimpleGraph V) (B : Set V) :
    ContractVert V B → ContractVert V B → Prop
  | some u, some w => H.Adj u.1 w.1
  | some u, none => ∃ b ∈ B, H.Adj u.1 b
  | none, some w => ∃ b ∈ B, H.Adj b w.1
  | none, none => False

/-- The simple graph `H / B` obtained from `H` by shrinking `B` to a single vertex `none`.
Applied to `G` and `M`, this gives the contracted graph `G / B` and contracted matching `M / B`. -/
def contractGraph {V : Type} (H : SimpleGraph V) (B : Set V) : SimpleGraph (ContractVert V B) :=
  SimpleGraph.fromRel (contractRel H B)

theorem main :
    ∀ (V : Type) [Fintype V]
      (G M : SimpleGraph V),
      IsMaximalMatching G M →
      ∀ (B : Set V), IsBlossom G M B →
      ∀ (v : V) (hv : v ∉ B)
        (n : ℕ) (p : Fin (n + 1) → V),
        IsAlternatingPath G M p →
        p ⟨n, Nat.lt_succ_self n⟩ = v →
        ∃ (m : ℕ) (q : Fin (m + 1) → ContractVert V B),
          IsAlternatingPath (contractGraph G B) (contractGraph M B) q ∧
          q ⟨m, Nat.lt_succ_self m⟩ = some ⟨v, hv⟩ ∧
          m % 2 = n % 2 := by
  sorry

end OMA.S_mo_103124
