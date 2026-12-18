import Mathlib

/-!
# Convergence of the labeled-subgraph edge density of a planar graph

Source: https://mathoverflow.net/questions/215750
Credit: @romechenko

The statement is the universal convergence assertion asked in the
original question. Every labeled graph on Fin n is counted once if it
embeds as a subgraph of the host. Edges must be preserved, and the
embedding may put nonadjacent vertices at adjacent host vertices.
-/

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_215750

def EmbedsAsSubgraph {V : Type*} {n : ℕ}
    (H : SimpleGraph (Fin n)) (G : SimpleGraph V) : Prop :=
  ∃ e : Fin n ↪ V, ∀ i j, H.Adj i j → G.Adj (e i) (e j)

noncomputable def labeledSubgraphs {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun H => EmbedsAsSubgraph H G

noncomputable def density {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℝ :=
  let graphs := labeledSubgraphs G n
  (∑ H ∈ graphs, (H.edgeSet.ncard : ℝ)) / ((n : ℝ) * (graphs.card : ℝ))

def HasPlanarDrawing {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (place : V ↪ ℝ × ℝ) (arc : V → V → ℝ → ℝ × ℝ),
    (∀ a b, G.Adj a b →
      ContinuousOn (arc a b) (Set.Icc 0 1) ∧
      Set.InjOn (arc a b) (Set.Icc 0 1) ∧
      arc a b 0 = place a ∧ arc a b 1 = place b ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, arc b a t = arc a b (1 - t)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ v, arc a b t ≠ place v)) ∧
    (∀ a b c d, G.Adj a b → G.Adj c d →
      (a ≠ c ∨ b ≠ d) → (a ≠ d ∨ b ≠ c) →
      Disjoint (arc a b '' Set.Ioo 0 1) (arc c d '' Set.Ioo 0 1))

theorem main :
    ∀ (V : Type*) [Infinite V] (G : SimpleGraph V), HasPlanarDrawing G →
      ∃ L : ℝ, Tendsto (density G) atTop (𝓝 L) := by
  sorry

end OMA.S_mo_215750
