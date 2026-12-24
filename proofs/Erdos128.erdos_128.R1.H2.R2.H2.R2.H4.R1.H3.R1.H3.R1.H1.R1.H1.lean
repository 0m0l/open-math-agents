import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Count the edges incident to one side of the bipartite remainder. -/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  classical
  intro V _ G u v A B
  dsimp only
  intro hTF huv hpair hA hB hAB hR
  let N := G.neighborSet
  let E := fun S => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  change A ∪ B = R at hR
  let cross (S T : Finset V) : ℕ := ∑ x ∈ S, #(T.filter (G.Adj x))
  have cross_comm (S T : Finset V) : cross S T = cross T S := by
    simp only [cross, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp [G.adj_comm]
  have cross_left (S T U : Finset V) (h : Disjoint S T) :
      cross (S ∪ T) U = cross S U + cross T U := by
    simp only [cross, Finset.sum_union h]
  have cross_right (S T U : Finset V) (h : Disjoint T U) :
      cross S (T ∪ U) = cross S T + cross S U := by
    rw [cross_comm S, cross_left T U S h, cross_comm T S, cross_comm U S]
  have cross_self (S : Finset V) (hS : G.IsIndepSet (S : Set V)) : cross S S = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun y hy hxy => hS hx hy (G.ne_of_adj hxy) hxy
  -- Counting both orientations gives the degree-sum formula for the induced graph.
  have twice_edges (S : Finset V) : 2 * E (S : Set V) = cross S S := by
    change 2 * (G.induce (S : Set V)).edgeSet.ncard = _
    have h : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    dsimp only [cross]
    rw [← Finset.sum_coe_sort S (fun x => #(S.filter (G.Adj x)))]
    apply Finset.sum_congr rfl
    intro x _
    rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
    congr 1
    ext y
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
      Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
    exact ⟨fun ⟨_, hy, hxy, rfl⟩ => ⟨hy, hxy⟩, fun ⟨hy, hxy⟩ => ⟨y, hy, hxy, rfl⟩⟩
  have toDisj (S T : Set V) (h : Disjoint S T) : Disjoint S.toFinset T.toFinset := by
    rw [← Finset.disjoint_coe]
    simpa using h
  have pair_edges (S T : Set V) (hS : G.IsIndepSet S) (hT : G.IsIndepSet T)
      (hd : Disjoint S T) : E (S ∪ T) = cross S.toFinset T.toFinset := by
    have hd' := toDisj S T hd
    have h := twice_edges (S.toFinset ∪ T.toFinset)
    rw [cross_left _ _ _ hd', cross_right _ _ _ hd', cross_right _ _ _ hd',
      cross_self _ (by simpa using hS), cross_self _ (by simpa using hT),
      cross_comm T.toFinset S.toFinset] at h
    rw [Finset.coe_union, Set.coe_toFinset, Set.coe_toFinset] at h
    omega
  have hAR : A ⊆ R := hR ▸ Set.subset_union_left
  have hBR : B ⊆ R := hR ▸ Set.subset_union_right
  have hNvA : Disjoint (N v) A := Set.disjoint_left.mpr fun x hx hxA =>
    (hAR hxA).2 (Or.inr hx)
  have hNvB : Disjoint (N v) B := Set.disjoint_left.mpr fun x hx hxB =>
    (hBR hxB).2 (Or.inr hx)
  have hNuB : Disjoint (N u) B := Set.disjoint_left.mpr fun x hx hxB =>
    (hBR hxB).2 (Or.inl hx)
  have hNuNv : Disjoint (N u) (N v) := Set.disjoint_left.mpr fun z hu hv =>
    hTF {u, v, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hu, hv⟩)
  have hleft := pair_edges (N v) A (G.isIndepSet_neighborSet_of_triangleFree hTF v) hA hNvA
  have hright := pair_edges A B hA hB hAB
  rw [hR] at hright
  change E (N v ∪ A) + E R ≤ A.ncard * ((Fintype.card V-1)/2 - (N u).ncard)
  rw [hleft, hright]
  erw [cross_comm (N v).toFinset A.toFinset,
    ← cross_right A.toFinset (N v).toFinset B.toFinset (toDisj _ _ hNvB)]
  -- For each vertex in A, the counted neighbors are disjoint from N(u).
  have pointwise (a : V) (ha : a ∈ A.toFinset) :
      #(((N v).toFinset ∪ B.toFinset).filter (G.Adj a)) ≤
        (Fintype.card V-1)/2 - (N u).ncard := by
    have haR := hAR (Set.mem_toFinset.mp ha)
    let D := ((N v).toFinset ∪ B.toFinset).filter (G.Adj a)
    have hsub : (D : Set V) ⊆ N a := fun _ hz => (Finset.mem_filter.mp hz).2
    have hdisjoint : Disjoint (N u) (D : Set V) := by
      refine Set.disjoint_left.mpr fun z hz hd => ?_
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hd).1 with hv | hb
      · exact Set.disjoint_left.mp hNuNv hz (Set.mem_toFinset.mp hv)
      · exact Set.disjoint_left.mp hNuB hz (Set.mem_toFinset.mp hb)
    have hle := Set.ncard_le_ncard (Set.union_subset_union_right (N u) hsub)
    rw [Set.ncard_union_eq hdisjoint, Set.ncard_coe_finset] at hle
    have hlt := hpair u a (fun h => haR.2 (Or.inl h))
    change 2*(N u ∪ N a).ncard < Fintype.card V at hlt
    change #D ≤ _
    omega
  calc
    _ ≤ ∑ _a ∈ A.toFinset, ((Fintype.card V-1)/2 - (N u).ncard) :=
      Finset.sum_le_sum pointwise
    _ = _ := by simp [Set.ncard_eq_toFinset_card']
