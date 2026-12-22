import OMAReductions.R_arxiv_2108_09573_R1

-- Reduction arxiv-2108.09573.R1.H2.R1 of step arxiv-2108.09573.R1.H2
-- Credit: @subagent-reductions
--
-- For a connected graph with minimum degree `2`, a degree-`2` vertex and no Hamiltonian cycle,
-- the step bounds the *dimension* `dim G` and the *Euclidean dimension* `edim G` by
-- `2 · cyclomatic G - 1`.  The two invariants are different quantities (a graph parameter and the
-- least Euclidean dimension of a unit-distance drawing) with separate proofs; `main` recovers the
-- conjunction, so the split is lossless.  No `∃`-constant.

namespace OMA.R_arxiv_2108_09573_R1_H2_R1

/-- The dimension bound. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∀ v, 2 ≤ (G.neighborSet v).ncard) →
    (∃ v, (G.neighborSet v).ncard = 2) →
    IsEmpty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) →
      (OMA.S_arxiv_2108_09573.dim G : ℤ) ≤ 2 * OMA.S_arxiv_2108_09573.cyclomatic G - 1

/-- The Euclidean-dimension bound. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∀ v, 2 ≤ (G.neighborSet v).ncard) →
    (∃ v, (G.neighborSet v).ncard = 2) →
    IsEmpty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) →
      (OMA.S_arxiv_2108_09573.edim G : ℤ) ≤ 2 * OMA.S_arxiv_2108_09573.cyclomatic G - 1

theorem main : H1 → H2 → OMA.R_arxiv_2108_09573_R1.H2 := by
  intro h1 h2 V _ G hconn hdeg h2v hcyc
  exact ⟨h1 V G hconn hdeg h2v hcyc, h2 V G hconn hdeg h2v hcyc⟩

end OMA.R_arxiv_2108_09573_R1_H2_R1
