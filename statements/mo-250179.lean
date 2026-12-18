import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace OMA.S_mo_250179

/-- Switching (resigning) an edge-parity assignment `σ` by a vertex potential `f : V → Bool`
flips the parity of every edge crossing the cut `{v | f v = true}`. -/
def switchSign {V : Type} (σ : V → V → Bool) (f : V → Bool) (u v : V) : Bool :=
  xor (σ u v) (xor (f u) (f v))

/-- The subgraph of `G` consisting of edges that are even (`false`) under `σ`. -/
def evenSubgraph {V : Type} (G : SimpleGraph V) (σ : V → V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ σ u v = false ∧ σ v u = false
  symm := ⟨fun _ _ h => ⟨G.symm.symm _ _ h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

/-- The all-odd edge signing (`odd-G`). -/
def oddSign {V : Type} : V → V → Bool :=
  fun _ _ => true

/-- The all-even edge signing. -/
def evenSign {V : Type} : V → V → Bool :=
  fun _ _ => false

/-- The parity (sum mod 2) of edge signs along a walk in `(G, σ)`. -/
def walkParity {V : Type} {G : SimpleGraph V} (σ : V → V → Bool) :
    ∀ {u v : V}, G.Walk u v → Bool
  | _, _, .nil => false
  | u, _, .cons (v := w) _ p => xor (σ u w) (walkParity σ p)

/-- A signed graph `(G, σ)` is balanced (bipartite / switching-equivalent to all-even) if there
exists a vertex potential `f : V → Bool` realizing every edge parity as `xor (f u) (f v)`. -/
def IsBalanced {V : Type} (G : SimpleGraph V) (σ : V → V → Bool) : Prop :=
  ∃ f : V → Bool, ∀ u v : V, G.Adj u v → σ u v = xor (f u) (f v)

/-- Unsigned graph minor via branch sets: `H` is a minor of `G` if there are pairwise disjoint,
nonempty, connected branch sets `φ w ⊆ V` realizing every adjacency of `H`. -/
def IsMinor {W V : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ φ : W → Set V,
    (∀ w : W, (φ w).Nonempty) ∧
    (∀ w₁ w₂ : W, w₁ ≠ w₂ → Disjoint (φ w₁) (φ w₂)) ∧
    (∀ w : W, (G.induce (φ w)).Connected) ∧
    (∀ w₁ w₂ : W, H.Adj w₁ w₂ → ∃ u ∈ φ w₁, ∃ v ∈ φ w₂, G.Adj u v)

/-- Signed graph minor (Guenin / Zaslavsky): `(H, τ)` is a signed minor of `(G, σ)` if after
resigning `(G, σ)` by some potential `f : V → Bool`, there are pairwise disjoint, nonempty branch
sets `φ w ⊆ V` each connected by even edges of the resigned graph, with every edge `w₁ w₂` of `H`
realized by an edge between `φ w₁` and `φ w₂` of matching resigned parity `τ w₁ w₂`. -/
def IsSignedMinor {W V : Type} (H : SimpleGraph W) (τ : W → W → Bool)
    (G : SimpleGraph V) (σ : V → V → Bool) : Prop :=
  ∃ (f : V → Bool) (φ : W → Set V),
    (∀ w : W, (φ w).Nonempty) ∧
    (∀ w₁ w₂ : W, w₁ ≠ w₂ → Disjoint (φ w₁) (φ w₂)) ∧
    (∀ w : W, ((evenSubgraph G (switchSign σ f)).induce (φ w)).Connected) ∧
    (∀ w₁ w₂ : W, H.Adj w₁ w₂ →
      ∃ u ∈ φ w₁, ∃ v ∈ φ w₂, G.Adj u v ∧ switchSign σ f u v = τ w₁ w₂)

/-- Structural characterization of signed treewidth `≤ 1` (forbidding `odd-K₃` as a signed minor)
in comparison with unsigned treewidth `≤ 1` (forbidding `K₃` as a minor):
1. Unsigned baseline: a simple graph `G` forbids `K₃` as a minor iff `G` is acyclic (a forest).
2. Signed characterization: a signed simple graph `(G, σ)` forbids `odd-K₃` as a signed minor
   iff `(G, σ)` is balanced iff every cycle of `G` has even parity under `σ`.
3. All-odd specialization: `odd-G` forbids `odd-K₃` as a signed minor iff `G` is bipartite.
4. Strict separation: every acyclic signed graph forbids `odd-K₃`, whereas for every `n ≥ 3`,
   all-even `Kₙ` forbids `odd-K₃` as a signed minor despite having a `K₃` unsigned minor
   (unbounded unsigned treewidth), while `odd-Kₙ` contains `odd-K₃` as a signed minor. -/
theorem main :
    (∀ (V : Type) (G : SimpleGraph V),
      ¬ IsMinor (⊤ : SimpleGraph (Fin 3)) G ↔ G.IsAcyclic) ∧
    (∀ (V : Type) (G : SimpleGraph V) (σ : V → V → Bool),
      (∀ u v : V, σ u v = σ v u) →
        (¬ IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign G σ ↔ IsBalanced G σ) ∧
        (IsBalanced G σ ↔ ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkParity σ c = false)) ∧
    (∀ (V : Type) (G : SimpleGraph V),
      ¬ IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign G oddSign ↔ G.IsBipartite) ∧
    (∀ (V : Type) (G : SimpleGraph V) (σ : V → V → Bool),
      (∀ u v : V, σ u v = σ v u) → G.IsAcyclic →
        ¬ IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign G σ) ∧
    (∀ n : ℕ, 3 ≤ n →
      ¬ IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign (⊤ : SimpleGraph (Fin n)) evenSign ∧
      IsMinor (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin n)) ∧
      IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign (⊤ : SimpleGraph (Fin n)) oddSign) := by
  sorry

end OMA.S_mo_250179
