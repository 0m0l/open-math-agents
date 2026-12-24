import OMAReductions.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1

-- Credit: @para1lel

/-!
A proper three-edge coloring of a cubic graph yields three spanning 2-regular
subgraphs, one for each omitted color. Their connected components form a
cycle double cover. The two components containing an edge are distinct since
they omit different colors at its endpoint. The remaining cases without a
proper three-edge coloring are split at the presence of a triangle.
-/

namespace OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H1_R1

open SimpleGraph OMA.S_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs

private def ThreeEdgeColored {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ color : V → V → Fin 3,
    (∀ u v, G.Adj u v → color u v = color v u) ∧
    ∀ v i, ∃! w, G.Adj v w ∧ color v w = i

private theorem other_colors (i q : Fin 3) : q ≠ i ↔ q = i + 1 ∨ q = i + 2 :=
  (by decide : ∀ i q : Fin 3, q ≠ i ↔ q = i + 1 ∨ q = i + 2) i q

private theorem two_colors_ne (i : Fin 3) : i + 1 ≠ i + 2 :=
  (by decide : ∀ i : Fin 3, i + 1 ≠ i + 2) i

private def omitColor {V : Type} (G : SimpleGraph V) (color : V → V → Fin 3)
    (symm : ∀ u v, G.Adj u v → color u v = color v u) (i : Fin 3) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ color u v ≠ i
  symm.symm u v h := ⟨h.1.symm, (symm u v h.1) ▸ h.2⟩
  loopless.irrefl _ h := G.irrefl h.1

private def inGraph {V : Type} {G K : SimpleGraph V} (hle : K ≤ G)
    (C : K.Subgraph) : G.Subgraph where
  verts := C.verts
  Adj := C.Adj
  adj_sub h := hle (C.adj_sub h)
  edge_vert := C.edge_vert
  symm := C.symm

private def colorComponent {V : Type} {G : SimpleGraph V} {color : V → V → Fin 3}
    {symm : ∀ u v, G.Adj u v → color u v = color v u} {i : Fin 3}
    (C : (omitColor G color symm i).ConnectedComponent) : G.Subgraph :=
  inGraph (K := omitColor G color symm i) (fun _ _ h => h.1) C.toSubgraph

private theorem component_adj {V : Type} {G : SimpleGraph V} {color : V → V → Fin 3}
    {symm : ∀ u v, G.Adj u v → color u v = color v u} {i : Fin 3}
    (C : (omitColor G color symm i).ConnectedComponent) (u v : V) :
    (colorComponent C).Adj u v ↔ u ∈ C.supp ∧ G.Adj u v ∧ color u v ≠ i := by
  change (u ∈ C.supp ∧ v ∈ C.supp ∧ (omitColor G color symm i).Adj u v) ↔ _
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (C.mem_supp_congr_adj h.2).mp h.1, h.2⟩⟩

private theorem component_cycle {V : Type} {G : SimpleGraph V} {color : V → V → Fin 3}
    {symm : ∀ u v, G.Adj u v → color u v = color v u} {i : Fin 3}
    (C : (omitColor G color symm i).ConnectedComponent)
    (unique : ∀ v k, ∃! w, G.Adj v w ∧ color v w = k) :
    IsCycleSubgraph (colorComponent C) := by
  constructor
  · refine ⟨?_⟩
    exact C.connected_toSubgraph.coe
  · intro v hv
    obtain ⟨a, ha, uniqA⟩ := unique v (i + 1)
    obtain ⟨b, hb, uniqB⟩ := unique v (i + 2)
    have hab : a ≠ b := fun h => two_colors_ne i (ha.2.symm.trans (h ▸ hb.2))
    have hset : (colorComponent C).neighborSet v = ({a, b} : Set V) := by
      ext w
      rw [Subgraph.mem_neighborSet, component_adj]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hadj, hcolor⟩
        rcases (other_colors i (color v w)).mp hcolor with h | h
        · exact Or.inl (uniqA w ⟨hadj, h⟩)
        · exact Or.inr (uniqB w ⟨hadj, h⟩)
      · rintro (rfl | rfl)
        · exact ⟨hv, ha.1, (other_colors i _).mpr (Or.inl ha.2)⟩
        · exact ⟨hv, hb.1, (other_colors i _).mpr (Or.inr hb.2)⟩
    rw [hset, Set.ncard_pair hab]

private theorem threeColorCover {V : Type} (G : SimpleGraph V) (h : ThreeEdgeColored G) :
    ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
      (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) := by
  obtain ⟨color, symm, unique⟩ := h
  let L := omitColor G color symm
  let 𝒞 : Set G.Subgraph := {C | ∃ i : Fin 3, ∃ D : (L i).ConnectedComponent, C = colorComponent D}
  refine ⟨𝒞, ?_, ?_⟩
  · rintro C ⟨i, D, rfl⟩
    exact component_cycle D unique
  · intro e he
    induction e using Sym2.ind
    rename_i u v
    have hAdj : G.Adj u v := G.mem_edgeSet.mp he
    let A (i : Fin 3) : G.Subgraph := colorComponent ((L i).connectedComponentMk u)
    have edge_iff (i : Fin 3) : s(u, v) ∈ (A i).edgeSet ↔ color u v ≠ i := by
      rw [Subgraph.mem_edgeSet, component_adj]
      exact ⟨fun h => h.2.2, fun h => ⟨rfl, hAdj, h⟩⟩
    let a := color u v + 1
    let b := color u v + 2
    have ab : a ≠ b := two_colors_ne _
    have distinct : A a ≠ A b := by
      intro heq
      obtain ⟨w, hw, _⟩ := unique u b
      have h₁ : (A a).Adj u w := (component_adj _ _ _).mpr ⟨rfl, hw.1, hw.2 ▸ ab.symm⟩
      have h₂ : (A b).Adj u w := heq ▸ h₁
      exact ((component_adj _ _ _).mp h₂).2.2 hw.2
    have count : {C ∈ 𝒞 | s(u, v) ∈ C.edgeSet} = ({A a, A b} : Set G.Subgraph) := by
      ext C
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨i, D, rfl⟩, hD⟩
        have ha := (component_adj D u v).mp (Subgraph.mem_edgeSet.mp hD)
        have hEq := (D.mem_supp_iff u).mp ha.1
        subst D
        rcases (other_colors (color u v) i).mp ha.2.2.symm with hi | hi
        · exact Or.inl (congrArg A hi)
        · exact Or.inr (congrArg A hi)
      · rintro (rfl | rfl)
        · exact ⟨⟨a, (L a).connectedComponentMk u, rfl⟩,
            (edge_iff a).mpr ((other_colors (color u v) a).mpr (Or.inl rfl)).symm⟩
        · exact ⟨⟨b, (L b).connectedComponentMk u, rfl⟩,
            (edge_iff b).mpr ((other_colors (color u v) b).mpr (Or.inr rfl)).symm⟩
    rw [count, Set.ncard_pair distinct]

/-- The triangle-free case among graphs without a proper three-edge coloring. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V → Even (Fintype.card V) → IsKConnected G 2 → G.IsRegularOfDegree 3 →
    ¬ ThreeEdgeColored G → G.CliqueFree 3 →
    ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
      (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2)

/-- The case with a triangle among graphs without a proper three-edge coloring. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V → Even (Fintype.card V) → IsKConnected G 2 → G.IsRegularOfDegree 3 →
    ¬ ThreeEdgeColored G → ¬ G.CliqueFree 3 →
    ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
      (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2)

theorem main : H1 → H2 → OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1.H1 := by
  intro h1 h2 V _ G _ order parity connectivity cubic
  by_cases color : ThreeEdgeColored G
  · exact threeColorCover G color
  by_cases free : G.CliqueFree 3
  · exact h1 V G order parity connectivity cubic color free
  · exact h2 V G order parity connectivity cubic color free

end OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H1_R1
