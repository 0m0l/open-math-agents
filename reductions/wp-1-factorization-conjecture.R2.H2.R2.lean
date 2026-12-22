import OMAReductions.R_wp_1_factorization_conjecture_R2

/-!
Step R2.H2 (even `n`) split at the order `2n = 2^94`. For `2n ≥ 2^94`: Cao–Chen with error `1/k` (H1),
the dense critical-graph statement (H2: a `Δ`-critical graph with `Δ > 7.2·10⁶·2^70`, `n ≤ 2Δ + 2`,
no overfull odd set and Cao–Chen's near-regularity at `k = 2^19` is `Δ`-colourable),
and the reduction of the step to them (H3). H4 is the step for `2n < 2^94` (left open).
-/

namespace OMA.R_wp_1_factorization_conjecture_R2_H2_R2

/-- Cao–Chen with error `1/k` (the same statement as in the overfull tree). -/
def H1 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    10240 * k ^ 4 ≤ G.maxDegree → (∀ v, 0 < G.degree v) →
    IsEmpty (G.lineGraph.Coloring (Fin G.maxDegree)) →
    (∀ e ∈ G.edgeSet, Nonempty ((G.deleteEdges {e}).lineGraph.Coloring (Fin G.maxDegree))) →
    (k - 1) * Fintype.card V * G.maxDegree ≤ k * ∑ v, G.degree v ∧
    (((Finset.univ.filter fun v => (G.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * G.maxDegree).card : ℕ) : ℝ) ≤
      13 / (15 * (k : ℝ)) * Fintype.card V

/-- The dense critical-graph statement, Cao–Chen at `k = 2^19`. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
    let D := H.maxDegree
    let n := Fintype.card W
    let col := fun (J : SimpleGraph W) (f : W → W → Fin D) =>
      (∀ v w, J.Adj v w → f v w = f w v) ∧ ∀ v w u, J.Adj v w → J.Adj v u → f v w = f v u → w = u
    7200000 * 2 ^ 70 < D → n ≤ 2 * D + 2 →
    (∀ e ∈ H.edgeSet, ∃ f : W → W → Fin D, col (H.deleteEdges {e}) f) →
    (∀ X : Finset W, Odd X.card → ((X ×ˢ X).filter fun p => H.Adj p.1 p.2).card ≤ D * (X.card - 1)) →
    524288 * ∑ v, ((D : ℝ) - H.degree v) ≤ n * D →
    ((Finset.univ.filter fun v => (H.degree v : ℝ) < (1 - 1 / 4194304) * D).card : ℝ) ≤ 13 / 7864320 * n →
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
     7200000 * 2 ^ 70 < D → n ≤ 2 * D + 2 →
     (∀ e ∈ H.edgeSet, ∃ f : W → W → Fin D, col (H.deleteEdges {e}) f) →
     (∀ X : Finset W, Odd X.card → ((X ×ˢ X).filter fun p => H.Adj p.1 p.2).card ≤ D * (X.card - 1)) →
     524288 * ∑ v, ((D : ℝ) - H.degree v) ≤ n * D →
     ((Finset.univ.filter fun v => (H.degree v : ℝ) < (1 - 1 / 4194304) * D).card : ℝ) ≤ 13 / 7864320 * n →
     ∃ f : W → W → Fin D, col H f) →
  ∀ n : ℕ, Even n → 2 ^ 94 ≤ 2 * n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n - 1) → Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

def H4 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → 2 * n < 2 ^ 94 →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n - 1) → Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_1_factorization_conjecture_R2.H2 := by
  intro h1 h2 h3 h4 n hn hs G _ hG
  rcases le_or_gt (2 ^ 94) (2 * n) with hN | hN
  · exact h3 h1 h2 n hn hN G hG
  · exact h4 n hn hs hN G hG

end OMA.R_wp_1_factorization_conjecture_R2_H2_R2
