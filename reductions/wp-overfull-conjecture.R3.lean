import OMAStatements.S_wp_overfull_conjecture

/-!
Split the Overfull Conjecture at the vertex count `n = 2 ^ 99`:
the forward direction for `n ≥ 2 ^ 99` (Class 2 with `Δ(G) > n/3` implies a max-degree
overfull subgraph), the forward direction for `n < 2 ^ 99`, and the elementary reverse
direction (a max-degree overfull subgraph implies Class 2).
-/

namespace OMA.R_wp_overfull_conjecture_R3

/-- Forward direction for graphs on at least `2 ^ 99` vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 ^ 99 ≤ Fintype.card V →
    (G.maxDegree : ℝ) > (Fintype.card V : ℝ) / 3 →
    OMA.S_wp_overfull_conjecture.IsClassTwo G →
    ∃ S : G.Subgraph, OMA.S_wp_overfull_conjecture.IsOverfull S ∧
      OMA.S_wp_overfull_conjecture.subMaxDegree S = G.maxDegree

/-- Forward direction for graphs on fewer than `2 ^ 99` vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V < 2 ^ 99 →
    (G.maxDegree : ℝ) > (Fintype.card V : ℝ) / 3 →
    OMA.S_wp_overfull_conjecture.IsClassTwo G →
    ∃ S : G.Subgraph, OMA.S_wp_overfull_conjecture.IsOverfull S ∧
      OMA.S_wp_overfull_conjecture.subMaxDegree S = G.maxDegree

/-- Reverse direction: a max-degree overfull subgraph forces Class 2. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (G.maxDegree : ℝ) > (Fintype.card V : ℝ) / 3 →
    (∃ S : G.Subgraph, OMA.S_wp_overfull_conjecture.IsOverfull S ∧
      OMA.S_wp_overfull_conjecture.subMaxDegree S = G.maxDegree) →
    OMA.S_wp_overfull_conjecture.IsClassTwo G

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_overfull_conjecture.main := by
  intro h1 h2 h3 V _ G _ hdeg
  refine ⟨fun hc => ?_, h3 V G hdeg⟩
  rcases le_or_gt (2 ^ 99) (Fintype.card V) with hn | hn
  · exact h1 V G hn hdeg hc
  · exact h2 V G hn hdeg hc

end OMA.R_wp_overfull_conjecture_R3
