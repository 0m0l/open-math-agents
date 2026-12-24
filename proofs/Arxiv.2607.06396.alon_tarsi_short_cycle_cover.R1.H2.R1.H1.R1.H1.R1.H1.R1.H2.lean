import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Finset SimpleGraph

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2

private lemma walk_cross {V : Type} {G : SimpleGraph V} (S : Set V)
    {a b : V} (P : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, s(x, y) ∈ P.edges := by
  revert ha
  induction P with
  | nil => intro h; exact (hb h).elim
  | cons h P ih =>
    rename_i u v w
    intro hu
    by_cases hv : v ∈ S
    · obtain ⟨x,hx,y,hy,he⟩ := ih hb hv
      exact ⟨x,hx,y,hy,by simp [SimpleGraph.Walk.edges_cons, he]⟩
    · exact ⟨u,hu,v,hv,by simp [SimpleGraph.Walk.edges_cons]⟩

private lemma opposite_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (h3 : ∀ v, G.degree v = 3) :
    ((S ×ˢ (univ \ S)).filter (fun p => G.Adj p.1 p.2)).card +
      2 * (G.induce (S : Set V)).edgeFinset.card = 3 * S.card := by
  classical
  let U := (S ×ˢ univ).filter (fun p => G.Adj p.1 p.2)
  let I := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  let B := (S ×ˢ (univ \ S)).filter (fun p => G.Adj p.1 p.2)
  have upart : B ∪ I = U := by
    ext p
    simp only [B,I,U,mem_union,mem_filter,mem_product,mem_sdiff,mem_univ,true_and]
    tauto
  have hdis : Disjoint B I := by
    rw [Finset.disjoint_left]
    intro p
    simp only [B,I,mem_filter,mem_product,mem_sdiff,mem_univ,true_and]
    tauto
  have ucard : U.card = 3 * S.card := by
    rw [show U = (S ×ˢ univ).filter (fun p => G.Adj p.1 p.2) by rfl, card_filter, sum_product]
    calc
      _ = ∑ x ∈ S, (G.neighborFinset x).card := by
        apply sum_congr rfl
        intro x _
        rw [← card_filter]
        congr 1
        ext y
        simp [SimpleGraph.mem_neighborFinset]
      _ = 3 * S.card := by simp [card_neighborFinset_eq_degree,h3,mul_comm]
  let J : Finset (↥(S : Set V) × ↥(S : Set V)) :=
    univ.filter (fun p => (G.induce (S : Set V)).Adj p.1 p.2)
  have icard : J.card = I.card := by
    apply Finset.card_bij (fun p _ => (p.1.val,p.2.val))
    · intro p hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨p.1.prop,p.2.prop⟩, (mem_filter.mp hp).2⟩
    · intro x hx y hy he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
    · intro p hp
      obtain ⟨hh,ha⟩ := mem_filter.mp hp
      obtain ⟨h1,h2⟩ := mem_product.mp hh
      exact ⟨(⟨p.1,h1⟩,⟨p.2,h2⟩), mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  have hI : I.card = 2 * (G.induce (S : Set V)).edgeFinset.card :=
    icard.symm.trans ((G.induce (S : Set V)).two_mul_card_edgeFinset).symm
  change B.card + 2 * (G.induce (S : Set V)).edgeFinset.card = 3 * S.card
  rw [← hI, ← card_union_of_disjoint hdis, upart, ucard]

private lemma odd_boundary_three {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (S : Finset V) (ho : Odd S.card) :
    3 ≤ ((S ×ˢ (univ \ S)).filter (fun p => G.Adj p.1 p.2)).card := by
  classical
  let B := (S ×ˢ (univ \ S)).filter (fun p => G.Adj p.1 p.2)
  have hB (p : V × V) : p ∈ B ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 := by
    simp [B,and_assoc]
  have hnot : B.card ≠ 1 := by
    intro hh
    obtain ⟨⟨a,b⟩,hab⟩ := card_eq_one.mp hh
    have ha := (hB (a,b)).mp (by rw [hab]; exact mem_singleton_self _)
    have hbridge : G.IsBridge s(a,b) := by
      rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
      intro P
      obtain ⟨x,hx,y,hy,he⟩ := walk_cross (S : Set V) P ha.1 ha.2.1
      have hxy : G.Adj x y := G.mem_edgeSet.mp (P.edges_subset_edgeSet he)
      have hmem : (x,y) ∈ B := (hB _).mpr ⟨hx,hy,hxy⟩
      have heq : (x,y) = (a,b) := mem_singleton.mp (hab ▸ hmem)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      exact he
    exact hb _ (G.mem_edgeSet.mpr ha.2.2) hbridge
  have hsum := opposite_card G S h3
  change B.card + 2 * _ = 3 * S.card at hsum
  change 3 ≤ B.card
  obtain ⟨k,hk⟩ := ho
  omega

private theorem pm_avoids {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (p q : V) :
    ∃ M : (G.deleteEdges {s(p,q)}).Subgraph, M.IsPerfectMatching := by
  classical
  let H := G.deleteEdges {s(p,q)}
  change ∃ M : H.Subgraph, M.IsPerfectMatching
  rw [SimpleGraph.tutte]
  intro U hv
  let K := (⊤ : H.Subgraph).deleteVerts U
  let O := K.coe.oddComponents
  let C (c : O) : Set V := Subtype.val '' c.val.supp
  let B (c : O) : Finset (V × V) :=
    ((C c).toFinset ×ˢ (univ \ (C c).toFinset)).filter (fun p => G.Adj p.1 p.2)
  have hB (c : O) (a : V × V) : a ∈ B c ↔
      a.1 ∈ C c ∧ a.2 ∉ C c ∧ G.Adj a.1 a.2 := by
    simp [B,and_assoc]
  have cnot {c : O} {x : V} (hx : x ∈ C c) : x ∉ U := by
    obtain ⟨v,-,rfl⟩ := hx
    exact ((Set.mem_sdiff _).mp v.prop).2
  have cadj {c : O} {x y : V} (hx : x ∈ C c) (hy : y ∉ U)
      (hxy : H.Adj x y) : y ∈ C c := by
    obtain ⟨v,hv,rfl⟩ := hx
    have hyK : y ∈ K.verts := by simp [K,hy]
    let w : K.verts := ⟨y,hyK⟩
    have hh : K.coe.Adj v w := by
      change ((⊤ : H.Subgraph).deleteVerts U).Adj v.val y
      rw [Subgraph.deleteVerts_adj]
      exact ⟨by simp,cnot (c := c) ⟨v,hv,rfl⟩,by simp,hy,hxy⟩
    exact ⟨w,(ConnectedComponent.mem_supp_congr_adj c.val hh).mp hv,rfl⟩
  have lower (c : O) : 3 ≤ (B c).card := by
    apply odd_boundary_three G h3 hb
    rw [← Set.ncard_eq_toFinset_card',Set.ncard_image_of_injective _ Subtype.val_injective]
    exact c.prop
  have pairwise : Set.PairwiseDisjoint (↑(univ : Finset O)) B := by
    intro c _ d _ hcd
    change Disjoint (B c) (B d)
    rw [Finset.disjoint_left]
    intro a hc hd
    obtain ⟨v,hv,hve⟩ := ((hB c a).mp hc).1
    obtain ⟨w,hw,hwe⟩ := ((hB d a).mp hd).1
    have h : v = w := Subtype.ext (hve.trans hwe.symm)
    exact hcd (Subtype.ext (ConnectedComponent.eq_of_common_vertex hv (h ▸ hw)))
  let D : Finset (V × V) := U.toFinset.biUnion
    (fun y => (G.neighborFinset y).image (fun x => (x,y)))
  have hsub : (univ : Finset O).biUnion B ⊆ D ∪ {(p,q),(q,p)} := by
    intro a ha
    obtain ⟨c,-,hc⟩ := mem_biUnion.mp ha
    obtain ⟨hx,hy,he⟩ := (hB c a).mp hc
    by_cases hU : a.2 ∈ U
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a.2,Set.mem_toFinset.mpr hU,
        mem_image.mpr ⟨a.1,(G.mem_neighborFinset _ _).mpr he.symm,Prod.eta a⟩⟩)
    · have heq : s(a.1,a.2) = s(p,q) := by
        by_contra hn
        apply hy (cadj hx hU ?_)
        rw [show H = G.deleteEdges {s(p,q)} by rfl, SimpleGraph.deleteEdges_adj]
        exact ⟨he, fun hf => hn (Set.mem_singleton_iff.mp hf)⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact mem_union_right _ (by rcases a with ⟨x,y⟩; simp_all)
      · exact mem_union_right _ (by rcases a with ⟨x,y⟩; simp_all)
  have hd : D.card ≤ 3 * U.ncard := by
    calc
      _ ≤ ∑ y ∈ U.toFinset, ((G.neighborFinset y).image (fun x => (x,y))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ y ∈ U.toFinset, (G.neighborFinset y).card :=
        sum_le_sum (fun _ _ => card_image_le)
      _ = _ := by
        rw [sum_congr rfl (fun y _ => (card_neighborFinset_eq_degree G y).trans (h3 y))]
        rw [sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']
  have hpairs : ({(p,q),(q,p)} : Finset (V × V)).card ≤ 2 := by
    calc
      _ ≤ ({(q,p)} : Finset (V × V)).card + 1 := card_insert_le _ _
      _ = 2 := by simp
  have hl : 3 * Fintype.card O ≤ ((univ : Finset O).biUnion B).card := by
    rw [card_biUnion pairwise]
    simpa [mul_comm] using (sum_le_sum (s := (univ : Finset O)) (fun c _ => lower c))
  have hu : ((univ : Finset O).biUnion B).card ≤ 3 * U.ncard + 2 :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hd hpairs))
  have ho : Fintype.card O = K.coe.oddComponents.ncard := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  change U.ncard < K.coe.oddComponents.ncard at hv
  omega

/-- Deleting the prescribed edge leaves a perfect matching, whose complement is a 2-factor. -/
theorem main : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro V _ _ G _ hb h3 p q hpq
  classical
  obtain ⟨M,hM⟩ := pm_avoids G h3 hb p q
  let N := M.spanningCoe
  have hNG : N ≤ G := fun _ _ h => (M.adj_sub h).1
  have hnot : s(p,q) ∉ N.edgeFinset := by
    intro he
    have h : (G.deleteEdges {s(p,q)}).Adj p q := M.adj_sub (mem_edgeFinset.mp he)
    exact ((SimpleGraph.deleteEdges_adj).mp h).2 (Set.mem_singleton _)
  refine ⟨G.edgeFinset \ N.edgeFinset,sdiff_subset,mem_sdiff.mpr ⟨mem_edgeFinset.mpr hpq,hnot⟩,?_⟩
  intro v
  have hNdeg : N.degree v = 1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    exact (Subgraph.isPerfectMatching_iff.mp hM) v
  have hFilt : ((G.edgeFinset \ N.edgeFinset).filter (v ∈ ·)) =
      G.edgeFinset.filter (v ∈ ·) \ N.edgeFinset.filter (v ∈ ·) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hSub : N.edgeFinset.filter (v ∈ ·) ⊆ G.edgeFinset.filter (v ∈ ·) := by
    intro e he
    exact mem_filter.mpr ⟨edgeFinset_mono hNG (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  rw [hFilt, Finset.card_sdiff_of_subset hSub, ← incidenceFinset_eq_filter,
    ← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree,
    card_incidenceFinset_eq_degree, h3, hNdeg]

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2


-- Credit: @sovrana
theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2.main
