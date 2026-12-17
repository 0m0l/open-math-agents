import OMAReductions.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1

/-!
# Restrict counterexamples to connected bicyclic thrackles

From a graph with excess edges, retain exactly one excess edge. If the graph
is disconnected, some component has positive excess. If a vertex has at most
one neighbor, deleting it preserves positive excess. Both operations reduce
the vertex count. A connected graph left at the end has minimum degree two
and total degree excess two, giving the two hypotheses of the reduction.
-/

-- Credit: @pRizz
-- uses note #565147
-- The drawing restriction adapts the proof by @skoll43.
-- The minimum-core strategy follows Woodall, as in Fulek and Pach (arXiv:1002.3904).

namespace OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1

open OMA.S_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices
open scoped BigOperators

private theorem thrackle_of_copy {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsThrackle G) (f : SimpleGraph.Copy H G) : IsThrackle H := by
  obtain ⟨pos, curve, hpos, harc, havoids, hmeet, hcross⟩ := h
  have liftEdge (e : Sym2 W) (he : e ∈ H.edgeSet) : Sym2.map f e ∈ G.edgeSet :=
    (f.mapEdgeSet ⟨e, he⟩).property
  refine ⟨pos ∘ f, curve ∘ Sym2.map f, hpos.comp f.injective, ?_, ?_, ?_, ?_⟩
  · exact fun u v huv => harc (f u) (f v) (f.toHom.map_adj huv)
  · intro u v huv w hw
    exact (havoids (f u) (f v) (f.toHom.map_adj huv) (f w) hw).imp
      (fun he => f.injective he) (fun he => f.injective he)
  · intro e he e' he' hne w hwe hwe'
    exact hmeet _ (liftEdge e he) _ (liftEdge e' he')
      (f.toEmbedding.sym2Map.injective.ne hne) (f w)
      (Sym2.mem_map.mpr ⟨w, hwe, rfl⟩) (Sym2.mem_map.mpr ⟨w, hwe', rfl⟩)
  · intro e he e' he' hdisj
    apply hcross _ (liftEdge e he) _ (liftEdge e' he')
    intro v hve hve'
    obtain ⟨w, hwe, ew⟩ := Sym2.mem_map.mp hve
    obtain ⟨w', hwe', ew'⟩ := Sym2.mem_map.mp hve'
    exact hdisj w hwe (f.injective (ew'.trans ew.symm) ▸ hwe')

private theorem trim_edges {V : Type} [Finite V] (G : SimpleGraph V)
    (h : Nat.card V < G.edgeSet.ncard) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet.ncard = Nat.card V + 1 := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨edges, hedges, hcard⟩ := Finset.exists_subset_card_eq
    (show Nat.card V + 1 ≤ G.edgeFinset.card by
      rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card']
      omega)
  have hsub : (edges : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he =>
    SimpleGraph.mem_edgeFinset.mp (hedges he)
  have hEq : (SimpleGraph.fromEdgeSet (edges : Set (Sym2 V))).edgeSet = edges := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    exact ⟨And.left, fun he => ⟨he, G.not_isDiag_of_mem_edgeSet (hsub he)⟩⟩
  exact ⟨_, SimpleGraph.edgeSet_subset_edgeSet.mp (hEq ▸ hsub),
    by simpa only [hEq, Set.ncard_coe_finset] using hcard⟩

private theorem degree_sum {V : Type} [Fintype V] (G : SimpleGraph V) :
    (∑ v, (G.neighborSet v).ncard) = 2 * G.edgeSet.ncard := by
  classical
  simpa only [SimpleGraph.degree, SimpleGraph.edgeFinset, SimpleGraph.neighborFinset,
    ← Set.ncard_eq_toFinset_card'] using G.sum_degrees_eq_twice_card_edges

private theorem component_neighbors {V : Type} (G : SimpleGraph V)
    (c : G.ConnectedComponent) (v : c.supp) :
    (c.toSimpleGraph.neighborSet v).ncard = (G.neighborSet v.val).ncard := by
  exact Set.ncard_congr' {
    toFun := fun w => ⟨w.val.val, w.prop⟩
    invFun := fun w => ⟨⟨w.val, c.mem_supp_of_adj_mem_supp v.prop w.prop⟩, w.prop⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem component_vertices {V : Type} (G : SimpleGraph V) :
    ∃ e : V ≃ (c : G.ConnectedComponent) × c.supp, ∀ v, (e v).2.val = v := by
  refine ⟨{
    toFun := fun v => ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
    invFun := fun v => v.2.val
    left_inv := fun _ => rfl
    right_inv := ?_ }, fun _ => rfl⟩
  rintro ⟨c, v, hv⟩
  have he : G.connectedComponentMk v = c := hv
  cases he
  rfl

private theorem excess_component {V : Type} [Finite V] (G : SimpleGraph V)
    (h : Nat.card V < G.edgeSet.ncard) :
    ∃ c : G.ConnectedComponent, Nat.card c.supp < c.toSimpleGraph.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite G.ConnectedComponent
  by_contra! hn
  obtain ⟨e, he⟩ := component_vertices G
  have hs (f : V → ℕ) : (∑ v, f v) = ∑ c : G.ConnectedComponent, ∑ v : c.supp, f v.val := by
    calc
      (∑ v, f v) = ∑ p : (c : G.ConnectedComponent) × c.supp, f p.2.val :=
        Fintype.sum_equiv e _ _ fun v => congrArg f (he v).symm
      _ = ∑ c : G.ConnectedComponent, ∑ v : c.supp, f v.val := Fintype.sum_sigma _
  have hlocal (c : G.ConnectedComponent) :
      (∑ v : c.supp, (G.neighborSet v.val).ncard) ≤ ∑ _v : c.supp, (2 : ℕ) := by
    simp_rw [← component_neighbors G c]
    rw [degree_sum, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    have := hn c
    omega
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hlocal c
  rw [← hs (fun v => (G.neighborSet v).ncard), ← hs (fun _ => 2), degree_sum,
    Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hsum
  omega

private theorem component_card_lt {V : Type} [Finite V] (G : SimpleGraph V)
    (h : ¬ G.Connected) (c : G.ConnectedComponent) : Nat.card c.supp < Nat.card V := by
  rw [Nat.card_coe_set_eq]
  apply Set.ncard_lt_card
  intro hfull
  apply h
  obtain ⟨v, hv⟩ := c.exists_rep
  refine G.connected_iff_exists_forall_reachable.mpr ⟨v, fun w => ?_⟩
  have hw : w ∈ c.supp := hfull.symm ▸ Set.mem_univ w
  exact SimpleGraph.ConnectedComponent.exact (hv.trans hw.symm)

private theorem delete_vertex_count {V : Type} [Finite V] (G : SimpleGraph V) (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeSet.ncard =
      G.edgeSet.ncard - (G.neighborSet v).ncard := by
  classical
  let := Fintype.ofFinite V
  simpa only [SimpleGraph.edgeFinset, SimpleGraph.degree, SimpleGraph.neighborFinset,
    ← Set.ncard_eq_toFinset_card'] using
    (G.card_edgeFinset_induce_compl_singleton v).trans
      (G.card_edgeFinset_deleteIncidenceSet v)

/-- Every graph with positive edge excess contains a core, as a graph copy. -/
theorem exists_core {V : Type} [Finite V] (G : SimpleGraph V)
    (h : Nat.card V < G.edgeSet.ncard) :
    ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W), Nonempty (SimpleGraph.Copy H G) ∧
      H.Connected ∧ H.edgeSet.ncard = Nat.card W + 1 ∧
      ∀ v, 2 ≤ (H.neighborSet v).ncard := by
  classical
  suffices aux : ∀ n, ∀ (U : Type) [Finite U] (J : SimpleGraph U), Nat.card U = n →
      Nat.card U < J.edgeSet.ncard →
      ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W),
        Nonempty (SimpleGraph.Copy H J) ∧ H.Connected ∧
          H.edgeSet.ncard = Nat.card W + 1 ∧ ∀ v, 2 ≤ (H.neighborSet v).ncard from
    aux (Nat.card V) V G rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ J hn hJ
    obtain ⟨K, hKJ, hK⟩ := trim_edges J hJ
    let inclusion := SimpleGraph.Copy.ofLE K J hKJ
    have hKpos : Nat.card U < K.edgeSet.ncard := by omega
    by_cases hc : K.Connected
    · by_cases hd : ∀ v, 2 ≤ (K.neighborSet v).ncard
      · exact ⟨U, inferInstance, K, ⟨inclusion⟩, hc, hK, hd⟩
      · push Not at hd
        obtain ⟨v, hv⟩ := hd
        let s : Set U := {v}ᶜ
        have hs : Nat.card s + 1 = Nat.card U := by
          simpa [s, Nat.card_coe_set_eq] using Set.ncard_compl_add_ncard ({v} : Set U)
        have hsmall : Nat.card s < n := by omega
        have hpos : Nat.card s < (K.induce s).edgeSet.ncard := by
          have he := delete_vertex_count K v
          change (K.induce s).edgeSet.ncard = _ at he
          omega
        obtain ⟨W, hW, L, ⟨copy⟩, hcore⟩ :=
          ih (Nat.card s) hsmall s (K.induce s) rfl hpos
        exact ⟨W, hW, L, ⟨inclusion.comp ((SimpleGraph.Copy.induce K s).comp copy)⟩, hcore⟩
    · obtain ⟨c, hcpos⟩ := excess_component K hKpos
      have hcsmall : Nat.card c.supp < n := hn ▸ component_card_lt K hc c
      obtain ⟨W, hW, L, ⟨copy⟩, hcore⟩ :=
        ih (Nat.card c.supp) hcsmall c.supp c.toSimpleGraph rfl hcpos
      exact ⟨W, hW, L, ⟨inclusion.comp ((SimpleGraph.Copy.induce K c.supp).comp copy)⟩, hcore⟩

private theorem exists_positive {V : Type} (x : V → ℕ) (s : Finset V)
    (h : 0 < ∑ v ∈ s, x v) : ∃ v ∈ s, 0 < x v := by
  by_contra! hn
  exact (Nat.ne_of_gt h) (Finset.sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (hn v hv))

/-- The two branch structures follow from the total degree excess of two. -/
theorem core_profiles {V : Type} [Finite V] (G : SimpleGraph V)
    (he : G.edgeSet.ncard = Nat.card V + 1) (hm : ∀ v, 2 ≤ (G.neighborSet v).ncard) :
    (∃ v, (G.neighborSet v).ncard = 4 ∧
      ∀ w, w ≠ v → (G.neighborSet w).ncard = 2) ∨
    (∃ v w, v ≠ w ∧ (G.neighborSet v).ncard = 3 ∧ (G.neighborSet w).ncard = 3 ∧
      ∀ u, u ≠ v → u ≠ w → (G.neighborSet u).ncard = 2) := by
  classical
  let := Fintype.ofFinite V
  let d (v : V) := (G.neighborSet v).ncard
  let x (v : V) := d v - 2
  have hd (v : V) : 2 ≤ d v := hm v
  have hdeq (v : V) : x v + 2 = d v := Nat.sub_add_cancel (hd v)
  have degree_of_excess {v : V} {k : ℕ} (h : x v = k) : (G.neighborSet v).ncard = k + 2 := by
    change d v = k + 2
    exact (hdeq v).symm.trans (congrArg (· + 2) h)
  have hsum := degree_sum G
  change (∑ v, d v) = 2 * G.edgeSet.ncard at hsum
  rw [he, Nat.card_eq_fintype_card] at hsum
  have hxadd : (∑ v, (x v + 2)) = ∑ v, d v := Finset.sum_congr rfl fun v _ => hdeq v
  rw [Finset.sum_add_distrib] at hxadd
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at hxadd
  have hx : ∑ v, x v = 2 := by omega
  clear hsum hxadd
  obtain ⟨v, _, hv⟩ := exists_positive x Finset.univ (by omega)
  let s := Finset.univ.erase v
  have hsv : (∑ u ∈ s, x u) + x v = 2 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ v)).trans hx
  by_cases hfour : x v = 2
  · refine Or.inl ⟨v, degree_of_excess hfour, fun w hw => ?_⟩
    have hwmem : w ∈ s := Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩
    have hwle := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) hwmem
    exact degree_of_excess (show x w = 0 by omega)
  · obtain ⟨w, hw, hwpos⟩ := exists_positive x s (by omega)
    have hsw : (∑ u ∈ s.erase w, x u) + x w = ∑ u ∈ s, x u :=
      Finset.sum_erase_add _ _ hw
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    refine Or.inr ⟨v, w, hwv.symm, degree_of_excess (show x v = 1 by omega),
      degree_of_excess (show x w = 1 by omega), fun u huv huw => ?_⟩
    have humem : u ∈ s.erase w :=
      Finset.mem_erase.mpr ⟨huw, Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩⟩
    have hule := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) humem
    exact degree_of_excess (show x u = 0 by omega)

/-- Exclude a core with one degree-four branch vertex. -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsThrackle G → G.Connected →
    G.edgeSet.ncard = Nat.card V + 1 → (∀ v, 2 ≤ (G.neighborSet v).ncard) →
    (∃ v, (G.neighborSet v).ncard = 4 ∧
      ∀ w, w ≠ v → (G.neighborSet w).ncard = 2) → False

/-- Exclude a core with two degree-three branch vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsThrackle G → G.Connected →
    G.edgeSet.ncard = Nat.card V + 1 → (∀ v, 2 ≤ (G.neighborSet v).ncard) →
    (∃ v w, v ≠ w ∧ (G.neighborSet v).ncard = 3 ∧ (G.neighborSet w).ncard = 3 ∧
      ∀ u, u ≠ v → u ≠ w → (G.neighborSet u).ncard = 2) → False

theorem main : H1 → H2 →
    OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1.H2 := by
  intro h₁ h₂ V _ G hG _
  by_contra! hn
  obtain ⟨W, hW, K, ⟨copy⟩, hc, he, hm⟩ := exists_core G hn
  have hK := thrackle_of_copy hG copy
  rcases core_profiles K he hm with h | h
  · exact h₁ W K hK hc he hm h
  · exact h₂ W K hK hc he hm h

end OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1
