import Mathlib

/-!
# Is the Shannon capacity of a graph computable?

Source: https://www.mdpi.com/2078-2489/16/7/571
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_shannon_capacity_computable

/-- Adjacency in the strong power `G^⊠k`: two distinct `k`-tuples are adjacent when every
coordinate is equal or adjacent in `G`. -/
def StrongAdj {V : Type} (G : SimpleGraph V) (k : ℕ) (x y : Fin k → V) : Prop :=
  x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)

/-- The independence number `α(G^⊠k)` of the `k`-th strong power of `G`. -/
noncomputable def indepPow {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {c | ∃ S : Finset (Fin k → V), S.card = c ∧
    ∀ x ∈ S, ∀ y ∈ S, ¬ StrongAdj G k x y}

/-- The Shannon capacity `Θ(G) = sup_{k ≥ 1} α(G^⊠k)^{1/k}`, the zero-error capacity of the channel
with confusability graph `G`. -/
noncomputable def shannonCapacity {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ⨆ k : ℕ, (indepPow G (k + 1) : ℝ) ^ ((1 : ℝ) / (k + 1))

/-- The input encoding: a list of rows `M` describes the graph on `Fin M.length` in which distinct
`i, j` are adjacent when entry `(i, j)` or `(j, i)` of `M` is `true` (a missing entry counts as
`false`). Every finite simple graph is, up to isomorphism, one of these. -/
def graphOf (M : List (List Bool)) : SimpleGraph (Fin M.length) :=
  SimpleGraph.fromRel fun i j => (M.getD i []).getD j false = true

/-- Is there an algorithm that, given a finite graph `G` and `m`, outputs a rational number within
`1/(m+1)` of `Θ(G)`? An algorithm is a computable function in the sense of Mathlib's
`Computable₂`; it outputs a pair `(p, q)` standing for the rational `p / (q + 1) ≥ 0`, which loses
nothing since `Θ(G) ≥ 0`. -/
theorem main : ∃ f : List (List Bool) → ℕ → ℕ × ℕ, Computable₂ f ∧
    ∀ M m, |((f M m).1 : ℝ) / ((f M m).2 + 1) - shannonCapacity (graphOf M)| ≤ 1 / (m + 1) := by
  sorry

end OMA.S_shannon_capacity_computable
