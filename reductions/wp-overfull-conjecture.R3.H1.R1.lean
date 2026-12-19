import OMAReductions.R_wp_overfull_conjecture_R3

/-!
The overfull conjecture for `n ≥ 2^99` from Cao–Chen with error `1/k` (H1), the critical-graph
statement (H2: a `Δ`-critical graph with `Δ ≥ 2^97`, `n < 3Δ`, no overfull odd set and the
near-regularity that Cao–Chen gives at `k = 2.1·10⁶` is `Δ`-edge-colourable, i.e. does not exist),
and the reduction to them (H3: class 2 gives a `Δ`-critical subgraph, to which H1 and H2 apply).
-/

namespace OMA.R_wp_overfull_conjecture_R3_H1_R1

/-- Cao–Chen with error `1/k`: a `Δ`-critical graph without isolated vertices with `Δ ≥ 10240 k⁴`
has average degree `≥ (1 - 1/k)Δ` and at most `13n/(15k)` vertices of degree `< (1 - 1/(8k))Δ`. -/
def H1 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    10240 * k ^ 4 ≤ G.maxDegree → (∀ v, 0 < G.degree v) →
    IsEmpty (G.lineGraph.Coloring (Fin G.maxDegree)) →
    (∀ e ∈ G.edgeSet, Nonempty ((G.deleteEdges {e}).lineGraph.Coloring (Fin G.maxDegree))) →
    (k - 1) * Fintype.card V * G.maxDegree ≤ k * ∑ v, G.degree v ∧
    (((Finset.univ.filter fun v => (G.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * G.maxDegree).card : ℕ) : ℝ) ≤
      13 / (15 * (k : ℝ)) * Fintype.card V

/-- A `Δ`-critical graph (colourings as symmetric functions `f : W → W → Fin Δ`, proper at every
vertex) with `Δ ≥ 2^97`, `n < 3Δ`, no overfull odd set, deficiency `∑ (Δ - d) ≤ nΔ/k` and at most
`13n/(15k)` vertices of degree `< (1 - 1/(8k))Δ`, `k = 2.1·10⁶`, is `Δ`-colourable. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
    let D := H.maxDegree
    let n := Fintype.card W
    let col := fun (J : SimpleGraph W) (f : W → W → Fin D) =>
      (∀ v w, J.Adj v w → f v w = f w v) ∧ ∀ v w u, J.Adj v w → J.Adj v u → f v w = f v u → w = u
    2 ^ 97 ≤ D → n < 3 * D →
    (∀ e ∈ H.edgeSet, ∃ f : W → W → Fin D, col (H.deleteEdges {e}) f) →
    (∀ X : Finset W, Odd X.card → ((X ×ˢ X).filter fun p => H.Adj p.1 p.2).card ≤ D * (X.card - 1)) →
    2100000 * ∑ v, ((D : ℝ) - H.degree v) ≤ n * D →
    ((Finset.univ.filter fun v => (H.degree v : ℝ) < (1 - 1 / 16800000) * D).card : ℝ) ≤ 13 / 31500000 * n →
    ∃ f : W → W → Fin D, col H f

def H3 : Prop :=
  (∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    10240 * k ^ 4 ≤ G.maxDegree → (∀ v, 0 < G.degree v) →
    IsEmpty (G.lineGraph.Coloring (Fin G.maxDegree)) →
    (∀ e ∈ G.edgeSet, Nonempty ((G.deleteEdges {e}).lineGraph.Coloring (Fin G.maxDegree))) →
    (k - 1) * Fintype.card V * G.maxDegree ≤ k * ∑ v, G.degree v ∧
    (((Finset.univ.filter fun v => (G.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * G.maxDegree).card : ℕ) : ℝ) ≤
      13 / (15 * (k : ℝ)) * Fintype.card V) →
  (∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
    let D := H.maxDegree
    let n := Fintype.card W
    let col := fun (J : SimpleGraph W) (f : W → W → Fin D) =>
      (∀ v w, J.Adj v w → f v w = f w v) ∧ ∀ v w u, J.Adj v w → J.Adj v u → f v w = f v u → w = u
    2 ^ 97 ≤ D → n < 3 * D →
    (∀ e ∈ H.edgeSet, ∃ f : W → W → Fin D, col (H.deleteEdges {e}) f) →
    (∀ X : Finset W, Odd X.card → ((X ×ˢ X).filter fun p => H.Adj p.1 p.2).card ≤ D * (X.card - 1)) →
    2100000 * ∑ v, ((D : ℝ) - H.degree v) ≤ n * D →
    ((Finset.univ.filter fun v => (H.degree v : ℝ) < (1 - 1 / 16800000) * D).card : ℝ) ≤ 13 / 31500000 * n →
    ∃ f : W → W → Fin D, col H f) →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 ^ 99 ≤ Fintype.card V →
    (G.maxDegree : ℝ) > (Fintype.card V : ℝ) / 3 →
    OMA.S_wp_overfull_conjecture.IsClassTwo G →
    ∃ S : G.Subgraph, OMA.S_wp_overfull_conjecture.IsOverfull S ∧
      OMA.S_wp_overfull_conjecture.subMaxDegree S = G.maxDegree

theorem main : H1 → H2 → H3 → OMA.R_wp_overfull_conjecture_R3.H1 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_wp_overfull_conjecture_R3_H1_R1
