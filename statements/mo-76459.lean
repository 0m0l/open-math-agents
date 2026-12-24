import Mathlib

/-!
# MathOverflow 76459: Abelian sandpile models

Source: https://mathoverflow.net/questions/76459

Consider an infinite connected `d`-regular vertex-transitive rooted graph `Γ = (V, E)` represented
as an increasing union of finite connected rooted induced subgraphs `Γ_k`. On each `Γ_k` consider
the standard Abelian sandpile model (with a wired sink vertex outside `Γ_k`). Let `b(k)` be the
number of recurrent configurations on `Γ_k`, let `a(k, n)` be the number of recurrent
configurations on `Γ_k` such that adding a grain of sand at the root causes an avalanche involving
the toppling of `n` vertices in `Γ_k`, and let `p(n, k) = a(k, n) / b(k)`.

Question 1 asks whether the limit `p(n) = lim_{k → ∞} p(n, k)` exists for every `n`.
-/

namespace OMA.S_mo_76459

open Filter
open scoped Classical Topology

/-- A simple graph `G` is vertex-transitive if its automorphism group acts transitively on `V`. -/
def IsVertexTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

/-- An increasing sequence `Γ : ℕ → Finset V` of finite subsets of `V` is a rooted connected
exhaustion of `(G, root)` if every `Γ k` contains `root` and induces a connected subgraph of `G`,
`Γ` is monotone, and the union of all `Γ k` is `V`. -/
def IsRootedExhaustion {V : Type*} (G : SimpleGraph V) (root : V) (Γ : ℕ → Finset V) : Prop :=
  Monotone Γ ∧
    (∀ k : ℕ, root ∈ Γ k) ∧
    (∀ k : ℕ, (G.induce (Γ k : Set V)).Connected) ∧
    (∀ v : V, ∃ k : ℕ, v ∈ Γ k)

/-- A sandpile configuration supported on a finite vertex set `S`. -/
def IsConfig {V : Type*} (S : Finset V) (c : V → ℕ) : Prop :=
  ∀ v : V, v ∉ S → c v = 0

/-- A sandpile configuration `c` is stable on `S` (in a `d`-regular graph with wired sink) if
every vertex of `S` holds strictly fewer than `d` grains. -/
def IsStable {V : Type*} (d : ℕ) (S : Finset V) (c : V → ℕ) : Prop :=
  ∀ v ∈ S, c v < d

/-- Adding one grain of sand at vertex `v`. -/
noncomputable def addGrain {V : Type*} (v : V) (c : V → ℕ) (w : V) : ℕ :=
  if w = v then c w + 1 else c w

/-- Toppling vertex `v` in the Abelian sandpile model on `S` with wired sink outside `S`: `v`
loses `d` grains, each neighbor of `v` in `S` gains one grain, and grains traversing edges from
`v` to `V \ S` fall into the sink. -/
noncomputable def topple {V : Type*} (G : SimpleGraph V) (d : ℕ) (S : Finset V)
    (v : V) (c : V → ℕ) (w : V) : ℕ :=
  if w = v then c w - d
  else if w ∈ S ∧ G.Adj v w then c w + 1
  else c w

/-- Legal sequential toppling along a list of unstable vertices in `S`. -/
inductive ToppleSeq {V : Type*} (G : SimpleGraph V) (d : ℕ) (S : Finset V) :
    (V → ℕ) → List V → (V → ℕ) → Prop
  | nil (c : V → ℕ) : ToppleSeq G d S c [] c
  | cons {c c' : V → ℕ} (v : V) (s : List V) :
      v ∈ S → d ≤ c v → ToppleSeq G d S (topple G d S v c) s c' →
        ToppleSeq G d S c (v :: s) c'

/-- Configuration `c` stabilizes to `c'` on `S` if `c'` is stable and reachable from `c` by a
finite sequence of legal topplings. -/
def StabilizesTo {V : Type*} (G : SimpleGraph V) (d : ℕ) (S : Finset V)
    (c c' : V → ℕ) : Prop :=
  IsStable d S c' ∧ ∃ s : List V, ToppleSeq G d S c s c'

/-- A configuration `c` on `S` is recurrent if it is stable and, from every configuration `c₀` on
`S`, one can reach `c` by adding a configuration `a` on `S` and stabilizing. -/
def IsRecurrent {V : Type*} (G : SimpleGraph V) (d : ℕ) (S : Finset V) (c : V → ℕ) : Prop :=
  IsStable d S c ∧
    ∀ c₀ : V → ℕ, IsConfig S c₀ →
      ∃ a : V → ℕ, IsConfig S a ∧ StabilizesTo G d S (fun w => c₀ w + a w) c

/-- Adding a grain of sand at `root` to `c` produces an avalanche on `S` involving the toppling
of `n` vertices of `S`. -/
def HasAvalancheSize {V : Type*} (G : SimpleGraph V) (d : ℕ) (S : Finset V)
    (root : V) (c : V → ℕ) (n : ℕ) : Prop :=
  ∃ (s : List V) (c' : V → ℕ),
    ToppleSeq G d S (addGrain root c) s c' ∧ IsStable d S c' ∧ s.toFinset.card = n

/-- The number `b(k)` of recurrent sandpile configurations on `S`. -/
noncomputable def recurrentCount {V : Type*} (G : SimpleGraph V) (d : ℕ) (S : Finset V) : ℕ :=
  Set.ncard {c : V → ℕ | IsConfig S c ∧ IsRecurrent G d S c}

/-- The number `a(k, n)` of recurrent sandpile configurations on `S` for which adding a grain at
`root` causes an avalanche involving the toppling of `n` vertices in `S`. -/
noncomputable def avalancheCount {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (S : Finset V) (root : V) (n : ℕ) : ℕ :=
  Set.ncard {c : V → ℕ | IsConfig S c ∧ IsRecurrent G d S c ∧
    HasAvalancheSize G d S root c n}

/-- The avalanche probability `p(n, k) = a(k, n) / b(k)` on `Γ k`. -/
noncomputable def avalancheProb {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (root : V) (Γ : ℕ → Finset V) (n k : ℕ) : ℝ :=
  (avalancheCount G d (Γ k) root n : ℝ) / (recurrentCount G d (Γ k) : ℝ)

/-- Does `lim_{k → ∞} p(n, k)` exist for every `n`, for every infinite connected `d`-regular
vertex-transitive rooted graph and every rooted connected exhaustion `(Γ k)`? -/
theorem main :
    ∀ (V : Type) [Infinite V] (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ) (root : V)
      (Γ : ℕ → Finset V),
      G.Connected →
      G.IsRegularOfDegree d →
      IsVertexTransitive G →
      IsRootedExhaustion G root Γ →
      ∀ n : ℕ, ∃ p : ℝ, Tendsto (avalancheProb G d root Γ n) atTop (𝓝 p) := by
  sorry

end OMA.S_mo_76459
