import OMAReductions.R_opg_domination_in_cubic_graphs_R3

/-!
# Cubic domination after separating high girth and triple partitions

Cheng and Zhang prove the high-girth case in Theorem 1.5 of
"A one-third bound for domination in cubic graphs of girth at least six"
(https://arxiv.org/abs/2611.30512). It remains a formalization step here.
A partition into three-vertex paths gives an elementary domination witness.
The remaining hypothesis concerns low-girth graphs without such a partition.
-/

namespace OMA.R_opg_domination_in_cubic_graphs_R3_H2_R1

open OMA.S_opg_domination_in_cubic_graphs (IsDominating IsKConnected)

open Finset

private theorem triples_dominate {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (p : (Fin (Fintype.card V / 3) × Fin 3) ≃ V)
    (links : ∀ j, G.Adj (p (j,0)) (p (j,1)) ∧
                  G.Adj (p (j,1)) (p (j,2))) :
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V+2)/3 := by
  let D := (univ : Finset (Fin (Fintype.card V/3))).image (fun j => p (j,1))
  have size : D.card ≤ Fintype.card V/3 := card_image_le.trans_eq (by simp)
  refine ⟨D,?_,by omega⟩
  intro v
  obtain ⟨⟨i,j⟩,rfl⟩ := p.surjective v
  have chosen : p (i,1)∈D := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  fin_cases j
  · exact Or.inr ⟨p (i,1),chosen,(links i).1⟩
  · exact Or.inl chosen
  · exact Or.inr ⟨p (i,1),chosen,(links i).2.symm⟩

/-- The high-girth case follows informally from Cheng and Zhang, Theorem 1.5. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 6 ∣ Fintype.card V → ¬ G.Colorable 2 →
    6 ≤ G.egirth →
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V+2)/3

/-- The graphs of girth at most five with no partition into three-vertex paths. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 6 ∣ Fintype.card V → ¬ G.Colorable 2 →
    G.egirth < 6 →
    (¬ ∃ p : (Fin (Fintype.card V / 3) × Fin 3) ≃ V,
      ∀ j, G.Adj (p (j,0)) (p (j,1)) ∧ G.Adj (p (j,1)) (p (j,2))) →
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V+2)/3

theorem main : H1 → H2 → OMA.R_opg_domination_in_cubic_graphs_R3.H2 := by
  intro high short V _ _ G _ regular connected divisible nonbip
  by_cases long : 6 ≤ G.egirth
  · exact high V G regular connected divisible nonbip long
  by_cases triples : ∃ p : (Fin (Fintype.card V / 3) × Fin 3) ≃ V,
      ∀ j, G.Adj (p (j,0)) (p (j,1)) ∧ G.Adj (p (j,1)) (p (j,2))
  · obtain ⟨p,links⟩ := triples
    exact triples_dominate G p links
  · exact short V G regular connected divisible nonbip (lt_of_not_ge long) triples

theorem converse : OMA.R_opg_domination_in_cubic_graphs_R3.H2 → H1 ∧ H2 := by
  intro source
  constructor
  · intro V _ _ G _ regular connected divisible nonbip _
    exact source V G regular connected divisible nonbip
  · intro V _ _ G _ regular connected divisible nonbip _ _
    exact source V G regular connected divisible nonbip

end OMA.R_opg_domination_in_cubic_graphs_R3_H2_R1
