import OMAStatements.S_opg_kriesells_conjecture

namespace OMA.R_opg_kriesells_conjecture_R1

open OMA.S_opg_kriesells_conjecture

private lemma reachable_induce_of_walk {V : Type} (G : SimpleGraph V) (t₀ : V)
    {u v : V} (p : G.Walk u v) (hu : G.Reachable t₀ u) :
    (G.induce {x | G.Reachable t₀ x}).Reachable ⟨u, hu⟩
      ⟨v, hu.trans ⟨p⟩⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab pbc ih =>
    have hb : G.Reachable t₀ b := hu.trans ⟨SimpleGraph.Walk.cons hab .nil⟩
    have hadj : (G.induce {x | G.Reachable t₀ x}).Adj ⟨a, hu⟩ ⟨b, hb⟩ := hab
    exact hadj.reachable.trans (ih hb)

private lemma k0_case : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : Set V), T.Nonempty →
    (∀ u ∈ T, ∀ v ∈ T, HasEdgeDisjointPaths G u v (2 * 0)) →
    ∃ H : Fin 0 → G.Subgraph, (∀ i, (H i).coe.IsTree ∧ T ⊆ (H i).verts) ∧
      ∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet := by
  intro V _ G T _ _
  exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

private lemma k1_case : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : Set V), T.Nonempty →
    (∀ u ∈ T, ∀ v ∈ T, HasEdgeDisjointPaths G u v (2 * 1)) →
    ∃ H : Fin 1 → G.Subgraph, (∀ i, (H i).coe.IsTree ∧ T ⊆ (H i).verts) ∧
      ∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet := by
  intro V _ G T hT hpaths
  obtain ⟨t₀, ht₀⟩ := hT
  let C : Set V := {x | G.Reachable t₀ x}
  have hTC : T ⊆ C := by
    intro u hu
    obtain ⟨P, _, _⟩ := hpaths t₀ ht₀ u hu
    exact ⟨P 0⟩
  have : Nonempty C := ⟨⟨t₀, SimpleGraph.Reachable.refl t₀⟩⟩
  have hconn : (G.induce C).Connected := by
    constructor
    intro ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨p⟩ := hu.symm.trans hv
    exact reachable_induce_of_walk G t₀ p hu
  obtain ⟨T_tree, hT_le, hT_tree⟩ := hconn.exists_isTree_le
  let H₀ : G.Subgraph :=
    { verts := C
      Adj := fun u v => ∃ (hu : u ∈ C) (hv : v ∈ C), T_tree.Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := by
        rintro u v ⟨hu, hv, hadj⟩
        exact hT_le hadj
      edge_vert := by
        rintro u v ⟨hu, _, _⟩
        exact hu
      symm := ⟨by
        rintro u v ⟨hu, hv, hadj⟩
        exact ⟨hv, hu, hadj.symm⟩⟩ }
  have hiso : T_tree ≃g H₀.coe :=
    { toFun := fun ⟨v, hv⟩ => ⟨v, hv⟩
      invFun := fun ⟨v, hv⟩ => ⟨v, hv⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_rel_iff' := by
        intro ⟨u, hu⟩ ⟨v, hv⟩
        constructor
        · rintro ⟨_, _, h⟩; exact h
        · intro h; exact ⟨hu, hv, h⟩ }
  have hH₀_tree : H₀.coe.IsTree := (SimpleGraph.Iso.isTree_iff hiso).mp hT_tree
  refine ⟨fun _ => H₀, fun _ => ⟨hH₀_tree, hTC⟩, ?_⟩
  intro i j hij
  exact absurd (Subsingleton.elim i j) hij

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : Set V), T.Nonempty →
    (∀ u ∈ T, ∀ v ∈ T, HasEdgeDisjointPaths G u v (2 * 2)) →
    ∃ H : Fin 2 → G.Subgraph, (∀ i, (H i).coe.IsTree ∧ T ⊆ (H i).verts) ∧
      ∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : Set V) (k : ℕ), 3 ≤ k → T.Nonempty →
    (∀ u ∈ T, ∀ v ∈ T, HasEdgeDisjointPaths G u v (2 * k)) →
    ∃ H : Fin k → G.Subgraph, (∀ i, (H i).coe.IsTree ∧ T ⊆ (H i).verts) ∧
      ∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet

theorem main : H1 → H2 → type_of% @OMA.S_opg_kriesells_conjecture.main := by
  intro h1 h2 V _ G T k hT hpaths
  by_cases hk0 : k = 0
  · subst hk0; exact k0_case V G T hT hpaths
  · by_cases hk1 : k = 1
    · subst hk1; exact k1_case V G T hT hpaths
    · by_cases hk2 : k = 2
      · subst hk2; exact h1 V G T hT hpaths
      · exact h2 V G T k (by omega) hT hpaths

end OMA.R_opg_kriesells_conjecture_R1
