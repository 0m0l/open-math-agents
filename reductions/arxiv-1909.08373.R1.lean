import OMAStatements.S_arxiv_1909_08373

-- Reduction arxiv-1909.08373.R1 of On the Infinite Lucchesi-Younger Conjecture I
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The split is by the size of the edge set, which is the natural division of the problem:
-- `H1` is the finite case (the classical Lucchesi–Younger theorem, where every dicut is finite),
-- `H2` is the case of an infinite edge set (the actual infinite conjecture, where finitary
-- dioins matter).  Together they cover every weakly connected digraph without loops.

namespace OMA.R_arxiv_1909_08373_R1

/-- The finite case: every weakly connected loopless digraph on a finite edge type admits an optimal
pair.  Here every dicut is automatically finite, so a finitary dijoin is just a dijoin. -/
def H1 : Prop :=
  ∀ (V E : Type), Finite E →
    ∀ (tail head : E → V), (∀ e, tail e ≠ head e) →
    (OMA.S_arxiv_1909_08373.underlying tail head).Connected →
      ∃ (F : Set E) (𝓑 : Set (Set E)), OMA.S_arxiv_1909_08373.IsOptimalPair tail head F 𝓑

/-- The infinite case: every weakly connected loopless digraph whose edge type is infinite admits an
optimal pair. -/
def H2 : Prop :=
  ∀ (V E : Type), ¬ Finite E →
    ∀ (tail head : E → V), (∀ e, tail e ≠ head e) →
    (OMA.S_arxiv_1909_08373.underlying tail head).Connected →
      ∃ (F : Set E) (𝓑 : Set (Set E)), OMA.S_arxiv_1909_08373.IsOptimalPair tail head F 𝓑

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1909_08373.main := by
  intro h1 h2 V E tail head hloop hconn
  by_cases hfin : Finite E
  · exact h1 V E hfin tail head hloop hconn
  · exact h2 V E hfin tail head hloop hconn

end OMA.R_arxiv_1909_08373_R1
