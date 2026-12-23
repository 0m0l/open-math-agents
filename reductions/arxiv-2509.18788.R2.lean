import OMAStatements.S_arxiv_2509_18788

/-!
The arboreal-gas bunkbed conjecture on finite base forests and the remaining
base graphs containing a cycle. The forest case is proved in the companion
leaf by a weighted leaf-removal induction.

Mathematical source: Yuanhongde Wang, Open Math & TCS Problems,
arboreal-bunkbed-2509.18788/report.md, DOI 10.5281/zenodo.24922207,
https://github.com/zianyan233/mo-open-problems-notes, CC BY 4.0.
The conjecture is due to Ayyer, Linusson and Ravichandran;
the canonical statement was contributed by @tox5tox5.
-/

namespace OMA.R_arxiv_2509_18788_R2

open OMA.S_arxiv_2509_18788

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsAcyclic →
    ∀ (lam : ℝ), 0 < lam → ∀ u v : V,
      forestWeight G lam (fun F => Conn F (u,0) (v,1)) ≤
        forestWeight G lam (fun F => Conn F (u,0) (v,0))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), ¬ G.IsAcyclic →
    ∀ (lam : ℝ), 0 < lam → ∀ u v : V,
      forestWeight G lam (fun F => Conn F (u,0) (v,1)) ≤
        forestWeight G lam (fun F => Conn F (u,0) (v,0))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_18788.main := by
  classical
  intro h1 h2 V _ _ G lam hlam u v
  by_cases hG : G.IsAcyclic
  · exact h1 V G hG lam hlam u v
  · exact h2 V G hG lam hlam u v

end OMA.R_arxiv_2509_18788_R2
