import Mathlib

/-!
# Are chains the only connected graphs with `c` cut vertices minimising the number of connected induced subgraphs?

Source: https://arxiv.org/abs/2612.00029 (Alghafri and Dossou-Olory, Conjecture 1)
Problem page: https://lefttosolve.com/p/fewest-connected-induced-subgraphs-cut-vertices
Credit: @nlhoahiep

`N(G)` is the number of nonempty vertex sets `S` with `G[S]` connected. For `a ≥ 1`, `E_a` is the rooted graph on `a`
vertices: the root alone (`a = 1`), one pendant edge at the root (`a = 2`), two pendant edges at the root (`a = 3`), a
cycle `C_a` through the root (`a ≥ 4`). For `c ≥ 1` and `a, b ≥ 2` the chain `Ch(a, c, b)` is the path
`x_1 x_2 ⋯ x_c` with `E_a` glued at `x_1` and `E_b` at `x_c`; it has `n = a + b + c - 2` vertices and `c` cut
vertices. `M(n, c)` is the least `N(Ch(a, c, b))` over `2 ≤ a ≤ b`, `a + b = n - c + 2`. Conjecture: for `n ≥ 3` and
`1 ≤ c ≤ n - 2`, every connected graph of order `n` with exactly `c` cut vertices has `N(G) ≥ M(n, c)`, with equality
only if `G` is isomorphic to a chain `Ch(a, c, b)` with `N = M(n, c)`.

Formalisation: graphs of order `n` live on `Fin n`. A cut vertex of a connected graph is a vertex whose removal
disconnects it. `Ch(a, c, b)` has the vertices `Fin c ⊕ (Fin (a - 1) ⊕ Fin (b - 1))`: the path, then the `a - 1`
non-root vertices of `E_a` (attached at path vertex `0`), then the `b - 1` of `E_b` (attached at path vertex `c - 1`).
The non-root vertices of `E_a` are pendant at the root when `a ≤ 3`, and form with the root the cycle
`root, y_0, …, y_(a-2), root` when `a ≥ 4`. The equality case asks for any chain `Ch(a, c, b)` of order `n` isomorphic
to `G`; its `N` is then `N(G) = M(n, c)`.
-/

namespace OMA.S_fewest_connected_induced_subgraphs_cut_vertices

open scoped Classical

/-- `N(G)`: the number of nonempty vertex sets inducing a connected subgraph. -/
noncomputable def connectedSets {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter fun S : Finset V => S.Nonempty ∧ (G.induce (S : Set V)).Connected).card

/-- The number of cut vertices. -/
noncomputable def cutVertices {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter fun v : V => ¬ (G.induce ({v}ᶜ : Set V)).Connected).card

/-- The edges of the gadget `E_a` on the root `r` and the non-root vertices `y_0, …, y_(a-2)`, as a relation on
`Option (Fin (a - 1))` (`none` is the root). -/
def gadget (a : ℕ) (u v : Option (Fin (a - 1))) : Prop :=
  if a ≤ 3 then (u = none ∧ v ≠ none) else
    (u = none ∧ ∃ k : Fin (a - 1), v = some k ∧ (k.val = 0 ∨ k.val = a - 2)) ∨
      ∃ k l : Fin (a - 1), u = some k ∧ v = some l ∧ l.val = k.val + 1

/-- The vertex of the chain corresponding to a gadget vertex. -/
def leftVertex {a b c : ℕ} (hc : 0 < c) : Option (Fin (a - 1)) → Fin c ⊕ (Fin (a - 1) ⊕ Fin (b - 1))
  | none => Sum.inl ⟨0, hc⟩
  | some k => Sum.inr (Sum.inl k)

/-- See `leftVertex`. -/
def rightVertex {a b c : ℕ} (hc : 0 < c) : Option (Fin (b - 1)) → Fin c ⊕ (Fin (a - 1) ⊕ Fin (b - 1))
  | none => Sum.inl ⟨c - 1, Nat.sub_lt hc Nat.one_pos⟩
  | some k => Sum.inr (Sum.inr k)

/-- The chain `Ch(a, c, b)`. -/
def chain (a c b : ℕ) (hc : 0 < c) : SimpleGraph (Fin c ⊕ (Fin (a - 1) ⊕ Fin (b - 1))) :=
  SimpleGraph.fromRel fun u v =>
    (∃ i j : Fin c, u = Sum.inl i ∧ v = Sum.inl j ∧ j.val = i.val + 1) ∨
      (∃ p q, gadget a p q ∧ u = leftVertex (b := b) hc p ∧ v = leftVertex (b := b) hc q) ∨
      ∃ p q, gadget b p q ∧ u = rightVertex (a := a) hc p ∧ v = rightVertex (a := a) hc q

/-- `M(n, c)`: the least `N(Ch(a, c, b))` over `2 ≤ a ≤ b` with `a + b = n - c + 2`. -/
noncomputable def chainMin (n c : ℕ) (hc : 0 < c) : ℕ :=
  sInf {N | ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ a + b = n - c + 2 ∧ N = connectedSets (chain a c b hc)}

/-- Chains minimise the number of connected induced subgraphs among connected graphs with `c` cut vertices, and only
chains attain the minimum. -/
theorem main : ∀ (n c : ℕ) (hc : 1 ≤ c), 3 ≤ n → c ≤ n - 2 → ∀ G : SimpleGraph (Fin n), G.Connected →
    cutVertices G = c →
    chainMin n c hc ≤ connectedSets G ∧
      (connectedSets G = chainMin n c hc →
        ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a + b + c - 2 = n ∧ Nonempty (G ≃g chain a c b hc)) := by
  sorry

end OMA.S_fewest_connected_induced_subgraphs_cut_vertices
