import OMAReductions.R_opg_chords_of_longest_cycles_R2_H2_R1
import Mathlib
open Bool renaming eq_false_or_eq_true → 𝒱,false_eq_true → 𝓎,true_eq_false → 𝔛
open Finite renaming injective_iff_bijective → 𝓸,of_injective → 𝕐,injective_iff_surjective → 𝕒
open Finset renaming mem_filter → 𝒞,mem_univ → 𝒢,univ → 𝒥,sum_congr → 𝒬,mem_of_mem_erase → 𝒯,sum_add_distrib → 𝒰,card_filter → 𝒵,disjoint_left → 𝒷,card_bij → 𝒹,mem_erase → 𝒻,prod_eq_zero → 𝒾,card_eq_sum_card_fiberwise → 𝓀,mem_singleton → 𝓆,add_sum_erase → 𝓇,mem_image → 𝓈,card_erase_add_one → 𝓉,mem_insert → 𝓐,not_nonempty_iff_eq_empty → 𝓑,mem_union → 𝓘,card_union_of_disjoint → 𝓙,mul_sum → 𝓢,card_filter_add_card_filter_not → 𝓮,mem_biUnion → 𝓰,prod_congr → 𝓱,sum_const → 𝓵,card_univ → 𝓶,card_pair → 𝓷,sum_comm → 𝓺,prod_mul_distrib → 𝓽,mem_image_of_mem → 𝓾,card_biUnion → 𝔇,prod_eq_one → 𝔎,prod_const → 𝔓,card_empty → 𝔔,mem_sigma → 𝔙,mem_sdiff → 𝔚,even_sum → 𝔟,card → 𝔦,sum_singleton → 𝔲,sum_lt_sum → 𝔳,sum_insert → 𝔴,sum_filter_add_sum_filter_not → 𝔵,sum_filter → 𝔶,sum_empty → 𝔷,prod_filter → 𝔸,prod_fiberwise_of_maps_to → 𝔹,prod_add → 𝔾,notMem_empty → 𝕀,nonempty_iff_ne_empty → 𝕁,mem_inter → 𝕂,mem_coe → 𝕃,filter_congr → 𝕄,exists_subset_card_eq → 𝕆,dvd_sum → 𝕊,card_union_le → 𝕌,card_sigma → 𝕍,card_pos → 𝕎,card_le_card → 𝕏
open Fintype renaming card → 𝒪,card_congr → 𝓠,prod_sum → 𝓳,card_sum → 𝓴,equivFinOfCardEq → 𝓼,card_pos_iff → 𝔂,card_prod → 𝔍,ofFinite → 𝔑,card_fin → 𝔒,sum_prod_type → 𝔮,card_sigma → 𝔯,card_eq_zero → 𝔰,card_coe → 𝔱
open Function renaming iterate_succ_apply' → 𝒳,Injective → 𝓋,update_of_ne → 𝓒,injective_id → 𝓓,iterate_succ_apply → 𝓜,update → 𝓦,Involutive → 𝓭,iterate_add_apply → 𝓻,update_self → 𝔁,Surjective → 𝔭
open List renaming mem_toFinset → 𝒜,toFinset_card_of_nodup → 𝒦,nodup_cons → 𝒲,mem_cons_of_mem → 𝒴,idxOf_append_of_notMem → 𝒶,append_assoc → 𝒸,mem_cons → 𝒽,idxOf_cons_self → 𝓁,isChain_cons_cons → 𝓃,drop_eq_getElem_cons → 𝓊,isChain_split → 𝓍,mem_of_mem_tail → 𝓚,nodup_append' → 𝓣,cons → 𝓧,length_cons → 𝓨,filter_cons → 𝓩,IsChain → 𝓫,isChain_reverse → 𝓯,mem_of_mem_dropLast → 𝔀,take_append_drop → 𝔃,mem_append_right → 𝔄,dropLast_sublist → 𝔅,mem_append_left → 𝔉,filter_toFinset → 𝔊,mem_iff_append → 𝔐,filter_append → 𝔘,reverse_cons → 𝔞,mem_reverse → 𝔡,length_tail → 𝔢,cons_ne_nil → 𝔣,cons_append → 𝔤,mem_append → 𝔥,length → 𝔨,toFinset_reverse → 𝕔,toFinset_cons → 𝕕,toFinset_card_le → 𝕖,reverse_perm → 𝕗,reverse_injective → 𝕘,reverse_append → 𝕙,nodup_reverse → 𝕚,nil_append → 𝕛,mem_singleton → 𝕜,mem_of_mem_getLast? → 𝕝,mem_filter → 𝕞,length_pos_of_ne_nil → 𝕟,length_nil → 𝕠,length_eq_zero_iff → 𝕡,isChain_pair → 𝕢,head_mem → 𝕣,getLast_eq_iff_getLast?_eq_some → 𝕤,getLast_eq_getElem → 𝕥,getLast_cons → 𝕦,getLast?_cons_cons → 𝕧,getElem_of_mem → 𝕨,getElem_mem → 𝕩,drop_eq_nil_of_le → 𝕪,drop_drop → 𝕫,dropLast_singleton → 𝕬,dropLast_cons_cons → 𝕭,dropLast_append_of_ne_nil → 𝕮
open List.Nodup renaming getElem_inj_iff → 𝓛
open List.cons renaming inj → 𝓔
open Nat renaming mod_eq_of_lt → 𝒩,card_eq_fintype_card → 𝓂,find_spec → 𝓅,sub_add_cancel → 𝓏,add_zero → 𝓖,add_mod_right → 𝓗,mod_lt → 𝓥,strong_induction_on → 𝓪,mod_self → 𝓬,find_min → 𝓹,add_mul_mod_self_left → 𝓿,mul_le_mul_right → 𝔏,succ_eq_add_one → 𝔗,find_min' → 𝔧,add_mod → 𝔩,find → 𝔪,card → 𝔫
open Option.some renaming inj → 𝒿
open Set renaming ncard_le_ncard → 𝓲,mem_singleton_iff → 𝔈,mem_insert_iff → 𝔜


/-! Combined Thomassen cubic longest-cycle step, assembled from the merged independent
transversal and spanning-cycle rotation proofs. Credits: @longvvy, @zepedroc,
and the original reduction/proof authors. -/


/-!
# Thomassen's cubic longest-cycle theorem

Partition the cycle vertices by the components obtained after removing all edges internal to
the cycle's vertex set. Three-connectivity gives each class at least three vertices. An independent
transversal supplies centers for the stars in the auxiliary graph. The cycle-parity lemma gives an
alternative spanning cycle, and an overlap argument gives one that uses both kinds of edge at a
center. Replacing the added edges by paths in the attachment components gives a longer cycle.

The graph argument is from C. Thomassen, *Chords of Longest Cycles in Cubic Graphs*,
J. Combin. Theory Ser. B 71 (1997), 211–214, https://doi.org/10.1006/jctb.1997.1776.
The transversal theorem is the single-cycle case of Aharoni, Holzman, Howard and Sprüssel,
*Cooperative Colorings and Independent Systems of Representatives*, Theorem 5.1. It follows
from the cycle-plus-triangles theorem of Fleischner and Stiebitz. The path-rotation formulation
of the parity lemma uses the cut-edge count as in Li and Liu, *Bound vertices of longest paths
between two vertices in cubic graphs*, Lemmas 2.2, 2.4 and 2.5, https://arxiv.org/abs/2406.07942.
-/

namespace OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H1_R1

open SimpleGraph Finset OMA.S_opg_chords_of_longest_cycles

/-- A partition of the vertices of a cycle into classes of size at least three has an
independent transversal. The class function is only used on the cycle's support. -/
def H1 : Prop :=
  ∀ (V ι : Type) [DecidableEq V] [DecidableEq ι] (G : SimpleGraph V)
    (u : V) (c : G.Walk u u) (cls : V → ι), c.IsCycle →
    (∀ x ∈ c.support, 3 ≤ (c.support.toFinset.filter fun y => cls y = cls x).card) →
    ∃ A : Finset V, (∀ a ∈ A, a ∈ c.support) ∧
      (∀ x ∈ c.support, ∃! a, a ∈ A ∧ cls a = cls x) ∧
      (∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)

/-- The spanning-cycle path-rotation lemma. If every edge of the graph is on the cycle
or touches the independent set, and every vertex outside that set adjacent to it has odd
degree, then a prescribed cycle edge starting in the set lies on a second spanning cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (c : G.Walk a a), c.IsCycle → ∀ B : Finset V, a ∈ B →
    (∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) →
    (∀ ⦃x y : V⦄, G.Adj x y → x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset) →
    (∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y) →
    (∀ x ∉ B, (∃ y ∈ B, G.Adj x y) → Odd (G.degree x)) →
    ∃ d : G.Walk a a, d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a c.snd ∧ d.toSubgraph ≠ c.toSubgraph


section EdgeCount

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

private theorem offSet_pair (B : Finset V) (x y : V) :
    Disjoint B s(x, y).toFinset ↔ x ∉ B ∧ y ∉ B := by
  rw [𝒷                   ]
  constructor
  · intro h
    exact ⟨fun hx => h hx (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)),
      fun hy => h hy (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))⟩
  · rintro ⟨hx, hy⟩ v hv he
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp he) with rfl | rfl
    · exact hx hv
    · exact hy hv

private theorem filtered_card {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup)
    (p : α → Prop) [DecidablePred p] :
    (l.toFinset.filter p).card = (l.filter p).length := by
  rw [𝔊                   , 𝒦                           (h.filter _)]

/-- Every visit to an independent set uses two incident edges, except at an endpoint. -/
private theorem count_edges {a b : V} (w : G.Walk a b) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    (w.edges.filter (fun e => Disjoint B e.toFinset)).length + 2 * (w.support.filter (· ∈ B)).length =
      w.length + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) := by
  induction w with
  | @nil x => by_cases h : x ∈ B <;> simp [h]
  | @cons x y z hxy p ih =>
    have hs : Disjoint B s(x, y).toFinset ↔ x ∉ B ∧ y ∉ B := offSet_pair B x y
    by_cases hx : x ∈ B
    · have hy := hi hxy hx
      simp [Walk.edges_cons, Walk.support_cons, hs, hx, hy] at ih ⊢
      omega
    · by_cases hy : y ∈ B <;>
        simp [Walk.edges_cons, Walk.support_cons, hs, hx, hy] at ih ⊢ <;> omega

private theorem count_path {a b : V} {w : G.Walk a b} (hw : w.IsPath) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    ((w.edges.toFinset.filter fun e => Disjoint B e.toFinset)).card + 2 * (w.support.toFinset ∩ B).card =
      w.length + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) := by
  have he : w.support.toFinset ∩ B = w.support.toFinset.filter (· ∈ B) := by ext; simp
  rw [filtered_card _ hw.isTrail.edges_nodup, he,
    filtered_card _ hw.support_nodup]
  exact count_edges w B hi

private theorem count_cycle {a : V} {w : G.Walk a a} (hw : w.IsCycle) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    ((w.edges.toFinset.filter fun e => Disjoint B e.toFinset)).card + 2 * (w.support.toFinset ∩ B).card = w.length := by
  have he : w.support.toFinset = w.support.tail.toFinset := by
    ext x
    simp only [𝒜                ]
    rw [← w.cons_tail_support, 𝒽            ]
    exact ⟨fun h => h.elim (fun h => h ▸ w.end_mem_tail_support hw.not_nil) id, Or.inr⟩
  have he' : w.support.tail.toFinset ∩ B = w.support.tail.toFinset.filter (· ∈ B) := by
    ext
    simp
  have h := count_edges w B hi
  rw [← w.cons_tail_support] at h
  rw [filtered_card _ hw.isTrail.edges_nodup, he, he',
    filtered_card _ hw.support_nodup]
  by_cases ha : a ∈ B
  · simp only [𝓩               , ha, decide_true, if_pos rfl, if_true,
      𝓨               ] at h
    omega
  · simp only [𝓩               , ha, decide_false, 𝓎                 , if_false] at h
    omega

private theorem spanning_path_keeps_edges {a b v : V} {w : G.Walk a b} {c : G.Walk v v}
    (hw : w.IsPath) (hc : c.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hs : w.support.toFinset = c.support.toFinset) (hl : w.length + 1 = c.length)
    (he : (w.edges.toFinset.filter fun e => Disjoint B e.toFinset) ⊆ (c.edges.toFinset.filter fun e => Disjoint B e.toFinset)) :
    b ∉ B ∧ (w.edges.toFinset.filter fun e => Disjoint B e.toFinset) = (c.edges.toFinset.filter fun e => Disjoint B e.toFinset) := by
  have hp := count_path hw B hi
  have hc' := count_cycle hc B hi
  have hle := card_le_card he
  rw [hs, if_pos ha] at hp
  have hb : b ∉ B := by
    intro hb
    rw [if_pos hb] at hp
    omega
  rw [if_neg hb] at hp
  exact ⟨hb, eq_of_subset_of_card_le he (by omega)⟩

private theorem spanning_cycle_keeps_edges {a v : V} {w : G.Walk a a} {c : G.Walk v v}
    (hw : w.IsCycle) (hc : c.IsCycle) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hs : w.support.toFinset = c.support.toFinset) (hl : w.length = c.length)
    (he : (w.edges.toFinset.filter fun e => Disjoint B e.toFinset) ⊆ (c.edges.toFinset.filter fun e => Disjoint B e.toFinset)) : (w.edges.toFinset.filter fun e => Disjoint B e.toFinset) = (c.edges.toFinset.filter fun e => Disjoint B e.toFinset) := by
  have hp := count_cycle hw B hi
  have hc' := count_cycle hc B hi
  rw [hs, hl] at hp
  exact eq_of_subset_of_card_le he (by omega)

private theorem keptEdges_sub (B : Finset V) {a b u : V}
    (w : G.Walk a b) (c : G.Walk u u)
    (hbase : ∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y) :
    (w.edges.toFinset.filter fun e => Disjoint B e.toFinset) ⊆ (c.edges.toFinset.filter fun e => Disjoint B e.toFinset) := by
  intro e
  induction e using Sym2.ind with
  | h x y =>
    simp only [mem_filter, 𝒜                , offSet_pair,
      ← Walk.adj_toSubgraph_iff_mem_edges]
    rintro ⟨hw, hx, hy⟩
    exact ⟨hbase (w.toSubgraph.adj_sub hw) hx hy, hx, hy⟩

end EdgeCount

section Attachments

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem rim_degree {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    {x : V} (hx : x ∈ c.support) [DecidableRel (c.toSubgraph.spanningCoe).Adj] : (c.toSubgraph.spanningCoe).degree x = 2 := by
  rw [← (c.toSubgraph.spanningCoe).card_neighborSet_eq_degree, ← 𝓂                       ]
  exact hc.ncard_neighborSet_toSubgraph_eq_two hx

private theorem rim_card {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.toFinset.card = c.length := by
  have he : c.support.tail.toFinset = c.support.toFinset := by
    ext x
    simp only [𝒜                ]
    rw [← c.cons_tail_support, 𝒽            ]
    exact ⟨Or.inr, fun h => h.elim (fun h => h ▸ c.end_mem_tail_support hc.not_nil) id⟩
  rw [← he, 𝒦                           hc.support_nodup, 𝔢               , Walk.length_support]
  omega

private theorem attachment_degree {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) (hreg : G.IsRegularOfDegree 3)
    {x : V} (hx : x ∈ c.support) [DecidableRel K.Adj] :
    K.degree x ≤ 1 := by
  classical
  let D := c.toSubgraph.spanningCoe
  let A := K
  have hd : D ≤ G := c.toSubgraph.spanningCoe_le
  have ha : A ≤ G := fun _ _ h => (hK.mp h).1
  have hdis : Disjoint (D.neighborFinset x) (A.neighborFinset x) := by
    refine 𝒷.mpr                    fun y hy hz => ?_
    have hy' : c.toSubgraph.Adj x y := (D.mem_neighborFinset x y).mp hy
    exact (hK.mp ((A.mem_neighborFinset x y).mp hz)).2
      ⟨𝒜.mpr                 hx, 𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph hy'.symm)⟩
  have hsub : D.neighborFinset x ∪ A.neighborFinset x ⊆ G.neighborFinset x := by
    intro y hy
    simp only [𝓘               , mem_neighborFinset] at hy ⊢
    exact hy.elim (fun h => hd h) (fun h => ha h)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis, D.card_neighborFinset_eq_degree,
    A.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree,
    rim_degree hc hx, hreg x] at hcard
  change A.degree x ≤ 1
  omega

/-- Every component with an outside vertex has at least three attachments to the cycle. -/
private theorem three_attachments {G : SimpleGraph V} (hk : IsKConnected G 3)
    {u : V} {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) {x : V} (hx : x ∉ c.support)
    [DecidablePred fun v => K.Reachable x v] :
    3 ≤ (c.support.toFinset.filter fun v => K.Reachable x v).card := by
  classical
  let R := c.support.toFinset
  let A := K
  let T := R.filter fun v => A.Reachable x v
  change 3 ≤ T.card
  by_contra! hT
  have hR : 3 ≤ R.card := (rim_card hc).symm ▸ hc.three_le_length
  obtain ⟨z, hzR, hzT⟩ : ∃ z ∈ R, z ∉ T := by
    by_contra! hall
    have hle : R.card ≤ T.card := card_le_card hall
    omega
  have hxT : x ∉ T := fun h => hx (𝒜.mp                 (mem_filter.mp h).1)
  let U := (↑T : Set V)ᶜ
  obtain ⟨p⟩ := (hk.2 T hT).preconnected (⟨x, hxT⟩ : U) (⟨z, hzT⟩ : U)
  have hstay {v w : U} (q : (G.induce U).Walk v w)
      (hv : A.Reachable x v.1) : A.Reachable x w.1 := by
    induction q with
    | nil => exact hv
    | @cons v y w hvy _ ih =>
      have hvR : v.1 ∉ R := fun h => v.2 (mem_filter.mpr ⟨h, hv⟩)
      exact ih (hv.trans (show A.Adj v.1 y.1 from hK.mpr ⟨hvy, fun h => hvR h.1⟩).reachable)
  exact hzT (mem_filter.mpr ⟨hzR, hstay p .rfl⟩)

private theorem outside_path {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) (hreg : G.IsRegularOfDegree 3)
    {a b : V} (ha : a ∈ c.support) (hb : b ∈ c.support) (hab : a ≠ b)
    (hreach : K.Reachable a b) :
    ∃ p : G.Walk a b, p.IsPath ∧ 1 < p.length ∧
      (∀ x ∈ p.support, x ∈ c.support → x = a ∨ x = b) ∧
      ∀ x ∈ p.support, K.Reachable a x := by
  classical
  let A := K
  obtain ⟨w⟩ := hreach
  let q : A.Walk a b := w.toPath
  have hq : q.IsPath := w.toPath.property
  let f := Hom.ofLE (show K ≤ G from fun _ _ h => (hK.mp h).1)
  let p := q.map f
  have hs : p.support = q.support := by simp [p, f, Walk.support_map]
  refine ⟨p, hq.map 𝓓                    , ?_, ?_, ?_⟩
  · have hnot : ¬ q.Nil := fun hn => hab hn.eq
    have hne : ¬ A.Adj a b := fun h => (hK.mp h).2 ⟨𝒜.mpr                 ha, 𝒜.mpr                 hb⟩
    have hpos : 0 < q.length := Walk.not_nil_iff_lt_length.mp hnot
    change 1 < (q.map f).length
    rw [Walk.length_map]
    by_contra! hlen
    exact hne (Walk.exists_length_eq_one_iff.mp ⟨q, by omega⟩)
  · intro x hx hxR
    rw [hs, Walk.mem_support_iff_exists_getVert] at hx
    obtain ⟨i, rfl, hi⟩ := hx
    by_cases h0 : i = 0
    · subst i
      exact Or.inl (q.getVert_zero)
    by_cases hend : i = q.length
    · subst i
      exact Or.inr q.getVert_length
    have hd := hq.ncard_neighborSet_toSubgraph_internal_eq_two h0 (by omega : i < q.length)
    have hsub : q.toSubgraph.neighborSet (q.getVert i) ⊆ A.neighborSet (q.getVert i) :=
      fun _ hh => q.toSubgraph.adj_sub hh
    have hle := 𝓲                  hsub
    rw [hd] at hle
    change 2 ≤ 𝔫        (A.neighborSet (q.getVert i)) at hle
    rw [𝓂                       , A.card_neighborSet_eq_degree] at hle
    have hdeg := attachment_degree hK hc hreg hxR
    change A.degree (q.getVert i) ≤ 1 at hdeg
    omega
  · intro x hx
    rw [hs] at hx
    exact ⟨q.takeUntil x hx⟩

/-- Two attachments in the same component cannot be consecutive on a longest cycle. -/
private theorem consecutive_attachments {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hreg : G.IsRegularOfDegree 3)
    {a b : V} (hab : c.toSubgraph.Adj a b) :
    ¬ K.Reachable a b := by
  intro hreach
  have ha := Walk.mem_support_of_adj_toSubgraph hab
  have hb := Walk.mem_support_of_adj_toSubgraph hab.symm
  have hne := (c.toSubgraph.adj_sub hab).ne
  obtain ⟨q, hq, hql, hqR, _⟩ := outside_path hK hc.1 hreg ha hb hne hreach
  let d := c.rotate a ha
  have hd : d.IsCycle := hc.1.rotate ha
  have hdt : d.toSubgraph = c.toSubgraph := c.toSubgraph_rotate ha
  obtain ⟨e, he, heb, het⟩ := hd.exists_isCycle_snd_verts_eq
    (show d.toSubgraph.Adj a b from hdt.symm ▸ hab)
  have hec : e.support.toFinset = c.support.toFinset := by
    ext v
    simp only [𝒜                , ← Walk.mem_verts_toSubgraph]
    rw [het, hdt]
  have hel : e.length = c.length := by rw [← rim_card he, hec, rim_card hc.1]
  cases e with
  | nil => exact (he.ne_nil rfl).elim
  | @cons _ z _ haz p =>
    have hzb : z = b := by simpa using heb
    subst z
    have hp : p.IsPath := ((Walk.cons_isCycle_iff p haz).mp he).1
    have hpR : ∀ x ∈ p.support, x ∈ c.support :=
      fun x hx => 𝒜.mp                 (hec ▸ 𝒜.mpr                 (𝒴                    _ hx))
    have hdj : q.support.tail.Disjoint p.support.tail := by
      intro x hx hy
      rcases hqR x (𝓚                    hx) (hpR x (𝓚                    hy)) with rfl | rfl
      · exact (𝒲.mp               (q.cons_tail_support ▸ hq.support_nodup)).1 hx
      · exact (𝒲.mp               (p.cons_tail_support ▸ hp.support_nodup)).1 hy
    have hcyc := hq.isCycle_append hp hdj (Or.inl hql)
    have hlen := hc.2 a (q.append p) hcyc
    rw [Walk.length_append] at hlen
    simp only [Walk.length_cons] at hel
    omega

/-- Every class occurring on the cycle contains three cycle vertices. -/
private theorem three_in_class {G : SimpleGraph V} (hk : IsKConnected G 3)
    {u : V} {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle)
    (hout : ∀ x ∈ c.support, ∃ y, G.Adj x y ∧ y ∉ c.support)
    (x : V) (hx : x ∈ c.support)
    [DecidablePred fun v => K.connectedComponentMk v =
      K.connectedComponentMk x] :
    3 ≤ (c.support.toFinset.filter fun v => K.connectedComponentMk v =
      K.connectedComponentMk x).card := by
  classical
  let R := c.support.toFinset
  let A := K
  obtain ⟨y, hxy, hy⟩ := hout x hx
  have hr : A.Reachable y x := (show A.Adj y x from
    hK.mpr ⟨hxy.symm, fun h => hy (𝒜.mp                 h.1)⟩).reachable
  have hcard := three_attachments hk hK hc hy
  have he : (R.filter fun v => A.Reachable y v) =
      (R.filter fun v => K.connectedComponentMk v = K.connectedComponentMk x) := by
    ext v
    simp only [𝒞                ]
    refine and_congr_right fun _ => ?_
    exact ⟨fun h => ConnectedComponent.sound (h.symm.trans hr),
      fun h => hr.trans (ConnectedComponent.exact h).symm⟩
  rw [← he]
  exact hcard

/-- Chosen paths in different attachment classes have disjoint support. -/
private theorem stars_not_rim {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hreg : G.IsRegularOfDegree 3)
    {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hreach : ∀ x ∈ c.support.toFinset, K.Reachable x (r x))
    {x y : V} (hs : S.Adj x y) :
    ¬ (c.toSubgraph.spanningCoe).Adj x y := by
  intro hd
  have hd' : c.toSubgraph.Adj x y := hd
  have hs := hS.mp hs
  rcases hs.2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact consecutive_attachments hK hc hreg hd' (hreach _ hs.1)
  · exact consecutive_attachments hK hc hreg hd'.symm (hreach _ hs.2.1)

/-- Every vertex outside the representatives has one star edge and its two cycle edges. -/
private theorem degree_rim_with_stars {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hreg : G.IsRegularOfDegree 3)
    (A : Finset V) (r : V → V)
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hr : ∀ x ∈ c.support.toFinset, r x ∈ c.support.toFinset ∧ r x ∈ A ∧
      K.Reachable x (r x))
    {x : V} (hx : x ∈ c.support.toFinset) (hxA : x ∉ A)
    [DecidableRel (c.toSubgraph.spanningCoe ⊔ S).Adj] :
    (c.toSubgraph.spanningCoe ⊔ S).degree x = 3 := by
  classical
  let D := c.toSubgraph.spanningCoe
  let H := D ⊔ S
  have hn : H.neighborFinset x = insert (r x) (D.neighborFinset x) := by
    ext y
    simp only [mem_neighborFinset, mem_insert, H, SimpleGraph.sup_adj]
    have hs : S.Adj x y ↔ y = r x := by
      rw [hS]
      change x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
        ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)) ↔ y = r x
      obtain ⟨hRx, hAx, _⟩ := hr x hx
      constructor
      · rintro ⟨_, _, h | h⟩
        · exact h.2.1
        · exact (hxA h.2.2).elim
      · rintro rfl
        exact ⟨hx, hRx, Or.inl ⟨hxA, rfl, hAx⟩⟩
    rw [hs, or_comm]
  have hn' : r x ∉ D.neighborFinset x := by
    intro h
    exact stars_not_rim hK hc hreg hS (fun v hv => (hr v hv).2.2)
      (show S.Adj x (r x) from hS.mpr ⟨hx, (hr x hx).1, Or.inl ⟨hxA, rfl, (hr x hx).2.1⟩⟩)
      ((D.mem_neighborFinset _ _).mp h)
  change H.degree x = 3
  rw [← H.card_neighborFinset_eq_degree, hn, card_insert_of_notMem hn',
    D.card_neighborFinset_eq_degree, rim_degree hc.1 (𝒜.mp                 hx)]

private theorem first_alternative_cycle (parity : H2) {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hreg : G.IsRegularOfDegree 3)
    (A : Finset V) (r : V → V)
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A))) (a : V) (ha : a ∈ A) (haR : a ∈ c.support)
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)
    (hr : ∀ x ∈ c.support.toFinset, r x ∈ c.support.toFinset ∧ r x ∈ A ∧
      K.Reachable x (r x)) :
    let c₀ := c.rotate a haR
    let H := c.toSubgraph.spanningCoe ⊔ S
    ∃ d : H.Walk a a, d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a c₀.snd ∧ ∃ x y, d.toSubgraph.Adj x y ∧
        ¬c.toSubgraph.Adj x y := by
  classical
  dsimp only
  let c₀ := c.rotate a haR
  let R := c.support.toFinset
  let H := c.toSubgraph.spanningCoe ⊔ S
  have hrim : c₀.toSubgraph = c.toSubgraph := c.toSubgraph_rotate haR
  have hE : ∀ e ∈ c₀.edges, e ∈ H.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      apply H.mem_edgeSet.mpr
      have h := Walk.adj_toSubgraph_iff_mem_edges.mpr he
      rw [hrim] at h
      exact Or.inl h
  let d₀ := c₀.transfer H hE
  have hd₀ := (hc.1.rotate haR).transfer hE
  have hd₀Adj (x y : V) : d₀.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
    rw [Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_transfer,
      ← Walk.adj_toSubgraph_iff_mem_edges, hrim]
  have hd₀s : d₀.support.toFinset = R := by
    rw [Walk.support_transfer]
    ext v
    simp only [R, 𝒜                , ← Walk.mem_verts_toSubgraph]
    rw [hrim]
  have hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A := by
    rintro x y (hd | hs) hx
    · exact hA hd hx
    · exact (hS.mp hs).2.2.elim (fun h => (h.1 hx).elim) (fun h => h.1)
  have hG : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ d₀.support.toFinset ∧ y ∈ d₀.support.toFinset := by
    rintro x y (hd | hs)
    · have h : c.toSubgraph.Adj x y := hd
      rw [hd₀s]
      exact ⟨𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph h),
        𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph h.symm)⟩
    · rw [hd₀s]
      exact ⟨(hS.mp hs).1, (hS.mp hs).2.1⟩
  have hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → d₀.toSubgraph.Adj x y := by
    rintro x y (hd | hs) hx hy
    · exact (hd₀Adj _ _).mpr hd
    · exact (hS.mp hs).2.2.elim (fun h => (hy h.2.2).elim) (fun h => (hx h.2.2).elim)
  have hodd x (hx : x ∉ A) (h : ∃ y ∈ A, H.Adj x y) : Odd (H.degree x) := by
    obtain ⟨y, _, hxy⟩ := h
    have hxr := (hG hxy).1
    rw [hd₀s] at hxr
    rw [show H.degree x = 3 from degree_rim_with_stars hK hc hreg A r hS hr hxr hx]
    decide
  obtain ⟨d, hd, hds, hda, hne⟩ := parity V H a d₀ hd₀ A ha hB hG hbase hodd
  have hdsnd : d₀.snd = c₀.snd := by
    have h₀ : 1 ≤ c₀.length := le_trans (by decide) (hc.1.rotate haR).three_le_length
    have h₁ : 1 ≤ d₀.length := by simpa only [d₀, Walk.length_transfer] using h₀
    apply 𝒿              
    change some (d₀.getVert 1) = some (c₀.getVert 1)
    rw [d₀.getVert_eq_support_getElem? h₁, c₀.getVert_eq_support_getElem? h₀,
      Walk.support_transfer]
  refine ⟨d, hd, hds.trans hd₀s, hdsnd ▸ hda, ?_⟩
  by_contra! h
  have hle : d.toSubgraph ≤ d₀.toSubgraph := by
    refine (Walk.toSubgraph_le_iff hd.not_nil).mpr ?_
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      exact d₀.mem_edges_toSubgraph.mpr ((Walk.adj_toSubgraph_iff_mem_edges).mp
        ((hd₀Adj x y).mpr (h x y (Walk.adj_toSubgraph_iff_mem_edges.mpr he))))
  have hcount (w : H.Walk a a) (hw : w.IsCycle) :
      w.edges.toFinset.card = w.support.toFinset.card := by
    rw [𝒦                           hw.isTrail.edges_nodup, Walk.length_edges, rim_card hw]
  have he : d.edges.toFinset = d₀.edges.toFinset := by
    refine eq_of_subset_of_card_le ?_ (by rw [hcount d hd, hcount d₀ hd₀, hds])
    intro e he
    exact 𝒜.mpr                 (d₀.mem_edges_toSubgraph.mp
      (Subgraph.edgeSet_mono hle (d.mem_edges_toSubgraph.mpr (𝒜.mp                 he))))
  apply hne
  apply le_antisymm hle
  apply (Walk.toSubgraph_le_iff hd₀.not_nil).mpr
  intro e he'
  exact d.mem_edges_toSubgraph.mpr (𝒜.mp                
    (he.symm ▸ 𝒜.mpr                 he'))

end Attachments

section Overlap

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}

private theorem orient_through_edge {u a b : V} {c : H.Walk u u} (hc : c.IsCycle)
    (he : c.toSubgraph.Adj a b) :
    ∃ d : H.Walk a a, d.IsCycle ∧ d.snd = b ∧ d.toSubgraph = c.toSubgraph := by
  have ha := Walk.mem_support_of_adj_toSubgraph he
  let w := c.rotate a ha
  have hw := hc.rotate ha
  have hsub := c.toSubgraph_rotate ha
  have hb : b ∈ w.toSubgraph.neighborSet a := hsub.symm ▸ he
  rw [hw.neighborSet_toSubgraph_endpoint] at hb
  rcases 𝔜.mp                  hb with hs | hp
  · exact ⟨w, hw, hs.symm, hsub⟩
  · refine ⟨w.reverse, hw.reverse, ?_, (Walk.toSubgraph_reverse w).trans hsub⟩
    rw [𝔈                    ] at hp
    rw [hp, Walk.snd, Walk.penultimate, Walk.getVert_reverse]

private theorem degree_union_three {D E H : SimpleGraph V}
    [DecidableRel D.Adj] [DecidableRel E.Adj] [DecidableRel H.Adj]
    [DecidableRel (D ⊔ E).Adj] (hDH : D ≤ H) (hEH : E ≤ H)
    {x : V} (hd : D.degree x = 2) (he : E.degree x = 2) (hH : H.degree x ≤ 3)
    (hne : D.neighborFinset x ≠ E.neighborFinset x) :
    (D ⊔ E).degree x = 3 := by
  classical
  let J := D ⊔ E
  have hle : J.degree x ≤ H.degree x := degree_le_of_le (sup_le hDH hEH)
  have hDle : D.degree x ≤ J.degree x := degree_le_of_le (show D ≤ J from le_sup_left)
  have hne' : J.degree x ≠ 2 := by
    intro h2
    have hsD : D.neighborFinset x ⊆ J.neighborFinset x := by
      intro y
      simp only [mem_neighborFinset]
      exact fun h => Or.inl h
    have hsE : E.neighborFinset x ⊆ J.neighborFinset x := by
      intro y
      simp only [mem_neighborFinset]
      exact fun h => Or.inr h
    have hD : D.neighborFinset x = J.neighborFinset x :=
      eq_of_subset_of_card_le hsD (by rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hd, h2])
    have hE : E.neighborFinset x = J.neighborFinset x :=
      eq_of_subset_of_card_le hsE (by rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, he, h2])
    exact hne (hD.trans hE.symm)
  change J.degree x = 3
  omega

private theorem spanning_off_set_adj {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    (hc : c.IsCycle) (hd : d.IsCycle) (A : Finset V)
    (hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → c.toSubgraph.Adj x y)
    (hs : d.support.toFinset = c.support.toFinset) {x y : V} (hx : x ∉ A) (hy : y ∉ A) :
    d.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
  have hl : d.length = c.length := by rw [← rim_card hd, ← rim_card hc, hs]
  have he := spanning_cycle_keeps_edges hd hc A hB hs hl (keptEdges_sub A d c hbase)
  have hpair := (offSet_pair A x y).mpr ⟨hx,hy⟩
  simpa only [mem_filter, 𝒜                , hpair, and_true,
    ← Walk.adj_toSubgraph_iff_mem_edges] using
    (show s(x, y) ∈ (d.edges.toFinset.filter fun e => Disjoint A e.toFinset) ↔ s(x, y) ∈ (c.edges.toFinset.filter fun e => Disjoint A e.toFinset) from he ▸ Iff.rfl)

private theorem compare_cycle_edges {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    (hc : c.IsCycle) (hd : d.IsCycle) (hs : d.support.toFinset = c.support.toFinset)
    (hle : d.edges.toFinset ⊆ c.edges.toFinset) : d.toSubgraph = c.toSubgraph := by
  have hcount {a : V} (w : H.Walk a a) (hw : w.IsCycle) :
      w.edges.toFinset.card = w.support.toFinset.card := by
    rw [𝒦                           hw.isTrail.edges_nodup, Walk.length_edges, rim_card hw]
  have he := eq_of_subset_of_card_le hle (by rw [hcount d hd, hcount c hc, hs])
  apply le_antisymm
  · apply (Walk.toSubgraph_le_iff hd.not_nil).mpr
    intro e hem
    exact c.mem_edges_toSubgraph.mpr (𝒜.mp                 (he ▸ 𝒜.mpr                 hem))
  · apply (Walk.toSubgraph_le_iff hc.not_nil).mpr
    intro e hem
    exact d.mem_edges_toSubgraph.mpr (𝒜.mp                 (he.symm ▸ 𝒜.mpr                 hem))

private theorem second_cycle_through (parity : H2) [DecidableRel H.Adj] {u a b : V} {c : H.Walk u u}
    (hc : c.IsCycle) (hab : c.toSubgraph.Adj a b) (B : Finset V) (ha : a ∈ B)
    (hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ B → y ∉ B)
    (hG : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, H.Adj x y) → Odd (H.degree x)) :
    ∃ d : H.Walk a a, d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a b ∧ d.toSubgraph ≠ c.toSubgraph := by
  obtain ⟨e, he, hes, het⟩ := orient_through_edge hc hab
  have hR : e.support.toFinset = c.support.toFinset := by
    ext x
    simp only [𝒜                , ← Walk.mem_verts_toSubgraph, het]
  have hG' : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ e.support.toFinset ∧ y ∈ e.support.toFinset := by
    simpa only [hR] using hG
  have hbase' : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ B → y ∉ B → e.toSubgraph.Adj x y := by
    simpa only [het] using hbase
  obtain ⟨d,hd,hds,hda,hne⟩ := parity V H a e he B ha hB hG' hbase' hodd
  exact ⟨d, hd, hds.trans hR, hes ▸ hda, fun h => hne (h.trans het.symm)⟩

/-- In the union graph, a new cycle through an added edge improves the original-edge overlap. -/
private theorem increase_overlap (parity : H2) [DecidableRel H.Adj] {u v a b : V}
    {c : H.Walk u u} {d : H.Walk v v}
    (hd : d.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hab : d.toSubgraph.Adj a b)
    (hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ B → y ∉ B)
    (hG : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ d.support.toFinset ∧ y ∈ d.support.toFinset)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ B → y ∉ B → d.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, H.Adj x y) → Odd (H.degree x))
    (hcover : ∀ ⦃x y : V⦄, H.Adj x y → c.toSubgraph.Adj x y ∨ d.toSubgraph.Adj x y)
    (hshared : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → d.toSubgraph.Adj x y → x ∉ B ∧ y ∉ B) :
    ∃ e : H.Walk a a, e.IsCycle ∧ e.support.toFinset = d.support.toFinset ∧
      e.toSubgraph.Adj a b ∧
      c.edges.toFinset ∩ d.edges.toFinset ⊂ c.edges.toFinset ∩ e.edges.toFinset := by
  obtain ⟨e, he, hes, hab', hne⟩ := second_cycle_through parity hd hab B ha hB hG hbase hodd
  have hg (x y : V) (hc' : c.toSubgraph.Adj x y) (hd' : d.toSubgraph.Adj x y) :
      e.toSubgraph.Adj x y := by
    obtain ⟨hx, hy⟩ := hshared hc' hd'
    exact (spanning_off_set_adj hd he B hB hbase hes hx hy).mpr hd'
  have hgain : ∃ x y, e.toSubgraph.Adj x y ∧ ¬d.toSubgraph.Adj x y := by
    by_contra! h
    apply hne
    apply compare_cycle_edges hd he hes
    intro f
    induction f using Sym2.ind with
    | h x y =>
      simp only [𝒜                , ← Walk.adj_toSubgraph_iff_mem_edges]
      exact h x y
  obtain ⟨x, y, hexy, hdxy⟩ := hgain
  have hcxy := (hcover (e.toSubgraph.adj_sub hexy)).resolve_right hdxy
  refine ⟨e, he, hes, hab', ssubset_of_subset_of_ne ?_ ?_⟩
  · intro f
    induction f using Sym2.ind with
    | h x y =>
      simp only [mem_inter, 𝒜                , ← Walk.adj_toSubgraph_iff_mem_edges]
      exact fun ⟨hc', hd'⟩ => ⟨hc', hg x y hc' hd'⟩
  · intro heq
    have hmem : s(x, y) ∈ c.edges.toFinset ∩ e.edges.toFinset := by
      simp only [mem_inter, 𝒜                , ← Walk.adj_toSubgraph_iff_mem_edges]
      exact ⟨hcxy, hexy⟩
    rw [← heq] at hmem
    exact hdxy (Walk.adj_toSubgraph_iff_mem_edges.mpr (𝒜.mp                 (mem_inter.mp hmem).2))

/-- Every common edge avoids the changed representatives when none is mixed. -/
private theorem common_edges_avoid_changed {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    {A : Finset V}
    (hmon : ∀ x ∈ A, (∀ y, d.toSubgraph.Adj x y → c.toSubgraph.Adj x y) ∨
      ∀ y, d.toSubgraph.Adj x y → ¬c.toSubgraph.Adj x y)
    {x y : V} (hc : c.toSubgraph.Adj x y) (hd : d.toSubgraph.Adj x y) :
    x ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y) ∧ y ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y) := by
  classical
  have h {p q : V} (hp : c.toSubgraph.Adj p q) (hq : d.toSubgraph.Adj p q) :
      p ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y) := by
    intro hb
    obtain ⟨hpA, t, ht, hnt⟩ := mem_filter.mp hb
    exact (hmon p hpA).elim (fun h => hnt (h t ht)) (fun h => h q hq hp)
  exact ⟨h hc hd, h hc.symm hd.symm⟩

/-- Outside the changed representatives, each rim edge is retained by the second cycle. -/
private theorem rim_edges_away_from_changed {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    (hc : c.IsCycle) (hd : d.IsCycle) (A : Finset V)
    (hA : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → c.toSubgraph.Adj x y)
    (hs : d.support.toFinset = c.support.toFinset)
    {x y : V} (hcx : c.toSubgraph.Adj x y)
    (hx : x ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y)) (hy : y ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y)) :
    d.toSubgraph.Adj x y := by
  classical
  have hkeep {p q : V} (h : c.toSubgraph.Adj p q) (hp : p ∈ A)
      (hpB : p ∉ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y)) : d.toSubgraph.Adj p q := by
    let C := c.toSubgraph.spanningCoe
    let D := d.toSubgraph.spanningCoe
    have hsub : D.neighborFinset p ⊆ C.neighborFinset p := by
      intro t ht
      by_contra ht'
      exact hpB (mem_filter.mpr ⟨hp, t, (D.mem_neighborFinset p t).mp ht,
        fun h => ht' ((C.mem_neighborFinset p t).mpr h)⟩)
    have hpc := Walk.mem_support_of_adj_toSubgraph h
    have hpd : p ∈ d.support :=
      𝒜.mp                 (hs.symm ▸ 𝒜.mpr                 hpc)
    have he : D.neighborFinset p = C.neighborFinset p := by
      refine eq_of_subset_of_card_le hsub ?_
      rw [C.card_neighborFinset_eq_degree, D.card_neighborFinset_eq_degree,
        rim_degree hc hpc, rim_degree hd hpd]
    exact (D.mem_neighborFinset p q).mp (he.symm ▸ (C.mem_neighborFinset p q).mpr h)
  by_cases hxA : x ∈ A
  · exact hkeep hcx hxA hx
  by_cases hyA : y ∈ A
  · exact (hkeep hcx.symm hyA hy).symm
  exact (spanning_off_set_adj hc hd A hA hbase hs hxA hyA).mpr hcx

/-- In the union, a vertex adjacent to a changed representative has degree three. -/
private theorem union_degree_near_changed [DecidableRel H.Adj] {u v : V}
    {c : H.Walk u u} {d : H.Walk v v} (hc : c.IsCycle) (hd : d.IsCycle)
    (A : Finset V)
    (hA : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hdeg : ∀ x ∈ c.support, x ∉ A → H.degree x ≤ 3)
    (hmon : ∀ x ∈ A, (∀ y, d.toSubgraph.Adj x y → c.toSubgraph.Adj x y) ∨
      ∀ y, d.toSubgraph.Adj x y → ¬c.toSubgraph.Adj x y)
    (hs : d.support.toFinset = c.support.toFinset)
    {x y : V} (hy : y ∈ (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y))
    (hxy : (c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe).Adj x y) [DecidableRel (c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe).Adj] :
    (c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe).degree x = 3 := by
  classical
  let C := c.toSubgraph.spanningCoe
  let D := d.toSubgraph.spanningCoe
  have hyA : y ∈ A := (mem_filter.mp hy).1
  have hcle : C ≤ H := c.toSubgraph.spanningCoe_le
  have hdle : D ≤ H := d.toSubgraph.spanningCoe_le
  have hxA := hA ((sup_le hcle hdle) hxy).symm hyA
  have hxc : x ∈ c.support := by
    rcases hxy with h | h
    · exact Walk.mem_support_of_adj_toSubgraph h
    · exact 𝒜.mp                 (hs ▸ 𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph h))
  have hxd : x ∈ d.support := 𝒜.mp                 (hs.symm ▸ 𝒜.mpr                 hxc)
  have hne : C.neighborFinset x ≠ D.neighborFinset x := by
    intro he
    apply (common_edges_avoid_changed hmon (x := x) (y := y) ?_ ?_).2 hy
    · rcases hxy with h | h
      · exact h
      · exact (C.mem_neighborFinset x y).mp (he.symm ▸ (D.mem_neighborFinset x y).mpr h)
    · rcases hxy with h | h
      · exact (D.mem_neighborFinset x y).mp (he ▸ (C.mem_neighborFinset x y).mpr h)
      · exact h
  exact degree_union_three hcle hdle (rim_degree hc hxc) (rim_degree hd hxd)
    (hdeg x hxc hxA) hne

private theorem mixed_cycle_of_second (parity : H2) [DecidableRel H.Adj] {u a b : V} {c : H.Walk u u}
    (hc : c.IsCycle) (A : Finset V)
    (hA : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → c.toSubgraph.Adj x y)
    (hdeg : ∀ x ∈ c.support, x ∉ A → H.degree x ≤ 3)
    (hab : c.toSubgraph.Adj a b)
    (hinit : ∃ (v : V) (d : H.Walk v v), d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a b ∧ ∃ x y, d.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x y) :
    ∃ (v : V) (d : H.Walk v v), d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      ∃ x ∈ A, ∃ y z, d.toSubgraph.Adj x y ∧ d.toSubgraph.Adj x z ∧
        c.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x z := by
  classical
  let valid := fun dE : Finset (Sym2 V) => ∃ (v : V) (d : H.Walk v v),
    d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
    d.toSubgraph.Adj a b ∧ (∃ x y, d.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x y) ∧
    dE = d.edges.toFinset
  let opts : Finset (Finset (Sym2 V)) := univ.filter valid
  have hopts : opts.Nonempty := by
    obtain ⟨v, d, hd, hs, hf, he⟩ := hinit
    exact ⟨d.edges.toFinset, mem_filter.mpr ⟨mem_univ _, v, d, hd, hs, hf, he, rfl⟩⟩
  let score := fun dE : Finset (Sym2 V) => (c.edges.toFinset ∩ dE).card
  obtain ⟨m, hm, hmax⟩ := exists_max_image opts score hopts
  obtain ⟨v, d, hd, hs, hfix, he, hmE⟩ := (mem_filter.mp hm).2
  by_cases hmixed : ∃ x ∈ A, ∃ y z, d.toSubgraph.Adj x y ∧ d.toSubgraph.Adj x z ∧
      c.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x z
  · exact ⟨v, d, hd, hs, hmixed⟩
  have hmon x (hx : x ∈ A) :
      (∀ y, d.toSubgraph.Adj x y → c.toSubgraph.Adj x y) ∨
        ∀ y, d.toSubgraph.Adj x y → ¬c.toSubgraph.Adj x y := by
    by_cases h : ∃ z, d.toSubgraph.Adj x z ∧ ¬c.toSubgraph.Adj x z
    · obtain ⟨z, hdz, hcz⟩ := h
      exact Or.inr fun y hdy hcy => hmixed ⟨x, hx, y, z, hdy, hdz, hcy, hcz⟩
    · exact Or.inl (by push Not at h; exact h)
  let B := (A.filter fun t => ∃ y, d.toSubgraph.Adj t y ∧ ¬c.toSubgraph.Adj t y)
  have hBA : B ⊆ A := fun _ h => (mem_filter.mp h).1
  obtain ⟨x, y, hdxy, hcxy⟩ := he
  have hxyA : x ∈ A ∨ y ∈ A := by
    by_contra! h
    exact hcxy (hbase (d.toSubgraph.adj_sub hdxy) h.1 h.2)
  obtain ⟨p, q, hp, hpq, hcpq⟩ :
      ∃ p q, p ∈ B ∧ d.toSubgraph.Adj p q ∧ ¬c.toSubgraph.Adj p q := by
    rcases hxyA with hx | hy
    · exact ⟨x, y, mem_filter.mpr ⟨hx, y, hdxy, hcxy⟩, hdxy, hcxy⟩
    · exact ⟨y, x, mem_filter.mpr ⟨hy, x, hdxy.symm, fun h => hcxy h.symm⟩,
        hdxy.symm, fun h => hcxy h.symm⟩
  let J := c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe
  have hcJ : ∀ f ∈ c.edges, f ∈ J.edgeSet := by
    intro f
    induction f using Sym2.ind with
    | h x y => exact fun h => J.mem_edgeSet.mpr (Or.inl (Walk.adj_toSubgraph_iff_mem_edges.mpr h))
  have hdJ : ∀ f ∈ d.edges, f ∈ J.edgeSet := by
    intro f
    induction f using Sym2.ind with
    | h x y => exact fun h => J.mem_edgeSet.mpr (Or.inr (Walk.adj_toSubgraph_iff_mem_edges.mpr h))
  let cJ := c.transfer J hcJ
  let dJ := d.transfer J hdJ
  have hJ : J ≤ H := sup_le c.toSubgraph.spanningCoe_le d.toSubgraph.spanningCoe_le
  have hcJa (x y : V) : cJ.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, cJ, Walk.edges_transfer]
  have hdJa (x y : V) : dJ.toSubgraph.Adj x y ↔ d.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, dJ, Walk.edges_transfer]
  have hB : ∀ ⦃x y : V⦄, J.Adj x y → x ∈ B → y ∉ B :=
    fun _ _ h hx hy => hA (hJ h) (hBA hx) (hBA hy)
  have hG : ∀ ⦃x y : V⦄, J.Adj x y → x ∈ dJ.support.toFinset ∧ y ∈ dJ.support.toFinset := by
    intro x y he
    simp only [dJ, Walk.support_transfer]
    rcases he with he | he
    · have h : c.toSubgraph.Adj x y := he
      rw [hs]
      exact ⟨𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph h),
        𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph h.symm)⟩
    · have h : d.toSubgraph.Adj x y := he
      exact ⟨𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph h),
        𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph h.symm)⟩
  have hbaseJ : ∀ ⦃x y : V⦄, J.Adj x y → x ∉ B → y ∉ B → dJ.toSubgraph.Adj x y := by
    rintro x y (he | he) hx hy
    · exact (hdJa _ _).mpr (rim_edges_away_from_changed hc hd A hA hbase hs he hx hy)
    · exact (hdJa _ _).mpr he
  have hodd x (_ : x ∉ B) : (∃ y ∈ B, J.Adj x y) → Odd (J.degree x) := by
    rintro ⟨y, hy, hxy⟩
    rw [show J.degree x = 3 from union_degree_near_changed hc hd A hA hdeg hmon hs hy hxy]
    decide
  have hcover : ∀ ⦃x y : V⦄, J.Adj x y → cJ.toSubgraph.Adj x y ∨ dJ.toSubgraph.Adj x y :=
    fun x y h => h.imp (hcJa x y).mpr (hdJa x y).mpr
  have hshared : ∀ ⦃x y : V⦄, cJ.toSubgraph.Adj x y → dJ.toSubgraph.Adj x y → x ∉ B ∧ y ∉ B :=
    fun x y h k => common_edges_avoid_changed hmon ((hcJa x y).mp h) ((hdJa x y).mp k)
  obtain ⟨e, he, hes, hepq, hbetter⟩ := increase_overlap parity (hd.transfer hdJ) B hp
    ((hdJa p q).mpr hpq) hB hG hbaseJ hodd hcover hshared
  let eH := e.mapLe hJ
  have heH : eH.IsCycle := he.map 𝓓                    
  have hesH : eH.support.toFinset = c.support.toFinset := by
    rw [Walk.support_mapLe_eq_support, hes, Walk.support_transfer, hs]
  have hea (x y : V) : eH.toSubgraph.Adj x y ↔ e.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, eH, Walk.edges_mapLe_eq_edges]
  have hbetter' :
      c.edges.toFinset ∩ d.edges.toFinset ⊂ c.edges.toFinset ∩ eH.edges.toFinset := by
    simpa only [cJ, dJ, eH, Walk.edges_transfer, Walk.edges_mapLe_eq_edges] using hbetter
  have hfixe : eH.toSubgraph.Adj a b := by
    have hmem : s(a, b) ∈ c.edges.toFinset ∩ d.edges.toFinset := by
      simp only [mem_inter, 𝒜                , ← Walk.adj_toSubgraph_iff_mem_edges]
      exact ⟨hab, hfix⟩
    exact Walk.adj_toSubgraph_iff_mem_edges.mpr
      (𝒜.mp                 (mem_inter.mp (hbetter'.1 hmem)).2)
  have hmE' : eH.edges.toFinset ∈ opts :=
    mem_filter.mpr ⟨mem_univ _, p, eH, heH, hesH, hfixe, ⟨p, q, (hea p q).mpr hepq, hcpq⟩, rfl⟩
  have hle := hmax _ hmE'
  exact ((not_lt_of_ge hle) (hmE.symm ▸ card_lt_card hbetter')).elim

end Overlap

section Lifting

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem mixed_auxiliary_cycle (parity : H2) {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : OMA.S_opg_chords_of_longest_cycles.IsLongestCycle c)
    (hreg : G.IsRegularOfDegree 3)
    (A : Finset V) (r : V → V)
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A))) (a : V) (ha : a ∈ A) (haR : a ∈ c.support)
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)
    (hr : ∀ x ∈ c.support.toFinset, r x ∈ c.support.toFinset ∧ r x ∈ A ∧
      K.Reachable x (r x)) :
    let J := c.toSubgraph.spanningCoe ⊔ S
    ∃ (v : V) (d : J.Walk v v), d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      ∃ x ∈ A, ∃ y z, d.toSubgraph.Adj x y ∧ d.toSubgraph.Adj x z ∧
        c.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x z := by
  classical
  dsimp only
  let R := c.support.toFinset
  let J := c.toSubgraph.spanningCoe ⊔ S
  have hE : ∀ e ∈ c.edges, e ∈ J.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | h x y => exact fun h => J.mem_edgeSet.mpr (Or.inl (Walk.adj_toSubgraph_iff_mem_edges.mpr h))
  let w := c.transfer J hE
  have hw := hc.1.transfer hE
  have hwa (x y : V) : w.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, w, Walk.edges_transfer]
  have hB : ∀ ⦃x y : V⦄, J.Adj x y → x ∈ A → y ∉ A := by
    rintro x y (hd | hs) hx
    · exact hA hd hx
    · exact (hS.mp hs).2.2.elim (fun h => (h.1 hx).elim) (fun h => h.1)
  have hbase : ∀ ⦃x y : V⦄, J.Adj x y → x ∉ A → y ∉ A → w.toSubgraph.Adj x y := by
    rintro x y (hd | hs) hx hy
    · exact (hwa _ _).mpr hd
    · exact (hS.mp hs).2.2.elim (fun h => (hy h.2.2).elim) (fun h => (hx h.2.2).elim)
  have hdeg x (hx : x ∈ w.support) (hn : x ∉ A) : J.degree x ≤ 3 := by
    have hs : w.support = c.support := Walk.support_transfer _ _
    exact (degree_rim_with_stars hK hc hreg A r hS hr (𝒜.mpr                 (hs ▸ hx)) hn).le
  let c₀ := c.rotate a haR
  have hfix := c₀.toSubgraph_adj_snd (hc.1.rotate haR).not_nil
  rw [show c₀.toSubgraph = c.toSubgraph from c.toSubgraph_rotate haR] at hfix
  obtain ⟨q, hq, hqs, hqa, x, y, hxy, hnxy⟩ :=
    first_alternative_cycle parity hK hc hreg A r hS a ha haR hA hr
  have hinit : ∃ (v : V) (d : J.Walk v v), d.IsCycle ∧ d.support.toFinset = w.support.toFinset ∧
      d.toSubgraph.Adj a c₀.snd ∧ ∃ x y, d.toSubgraph.Adj x y ∧ ¬w.toSubgraph.Adj x y := by
    refine ⟨a, q, hq, ?_, hqa, x, y, hxy, fun h => hnxy ((hwa _ _).mp h)⟩
    simpa only [w, Walk.support_transfer] using hqs
  obtain ⟨v, d, hd, hds, x, hx, y, z, hxy, hxz, hwy, hwz⟩ :=
    mixed_cycle_of_second parity hw A hB hbase hdeg ((hwa _ _).mpr hfix) hinit
  exact ⟨v, d, hd, by simpa only [w, Walk.support_transfer] using hds, x, hx, y, z,
    hxy, hxz, (hwa _ _).mp hwy, fun h => hwz ((hwa _ _).mpr h)⟩

private theorem dropLast_append_walk {G : SimpleGraph V} {a b d : V}
    (p : G.Walk a b) (q : G.Walk b d) :
    (p.append q).support.dropLast = p.support.dropLast ++ q.support.dropLast := by
  rw [Walk.support_append_eq_support_dropLast_append, 𝕮                             
    q.support_ne_nil]

private theorem dropLast_cons_walk {G : SimpleGraph V} {a b d : V}
    (h : G.Adj a b) (p : G.Walk b d) :
    (Walk.cons h p).support.dropLast = a :: p.support.dropLast := by
  simpa using dropLast_append_walk h.toWalk p

private theorem path_dropLast_avoids_end {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) : b ∉ p.support.dropLast := by
  have hn := hp.support_nodup
  rw [← p.dropLast_support_concat, 𝓣                 ] at hn
  exact fun h => hn.2.2 h (by simp)

-- In a replacement, a rim vertex comes from the original segment. An outside
-- vertex belongs to the attachment component of a representative in that segment.
private theorem append_tracked {G J K : SimpleGraph V} (R A : Finset V)
    (hsep : ∀ ⦃x y⦄, x ∈ A → y ∈ A → K.Reachable x y → x = y)
    {a b d : V} (p : J.Walk a b) (q : J.Walk b d) (p' : G.Walk a b) (q' : G.Walk b d)
    (h : (p.append q).support.dropLast.Nodup)
    (hp : p'.support.dropLast.Nodup) (hq : q'.support.dropLast.Nodup)
    (htp : (∀ vertex ∈ p'.support.dropLast, (vertex ∈ R → vertex ∈ p.support.dropLast) ∧
        (vertex ∉ R → ∃ center ∈ p.support.dropLast, center ∈ A ∧ K.Reachable center vertex)))
    (htq : (∀ vertex ∈ q'.support.dropLast, (vertex ∈ R → vertex ∈ q.support.dropLast) ∧
        (vertex ∉ R → ∃ center ∈ q.support.dropLast, center ∈ A ∧ K.Reachable center vertex))) :
    (p'.append q').support.dropLast.Nodup ∧
      (∀ vertex ∈ (p'.append q').support.dropLast, (vertex ∈ R → vertex ∈ (p.append q).support.dropLast) ∧
        (vertex ∉ R → ∃ center ∈ (p.append q).support.dropLast, center ∈ A ∧ K.Reachable center vertex)) := by
  simp only [dropLast_append_walk, 𝓣                 ] at h ⊢
  refine ⟨⟨hp, hq, ?_⟩, ?_⟩
  · intro x hx hy
    by_cases hxR : x ∈ R
    · exact h.2.2 ((htp x hx).1 hxR) ((htq x hy).1 hxR)
    · obtain ⟨s, hs, hsA, hsx⟩ := (htp x hx).2 hxR
      obtain ⟨t, ht, htA, htx⟩ := (htq x hy).2 hxR
      obtain rfl := hsep hsA htA (hsx.trans htx.symm)
      exact h.2.2 hs ht
  · intro x hx
    rcases 𝔥.mp               hx with hx | hx
    · exact ⟨fun hR => 𝔉                    _ ((htp x hx).1 hR), fun hR => by
        obtain ⟨t, ht, htA, htx⟩ := (htp x hx).2 hR
        exact ⟨t, 𝔉                    _ ht, htA, htx⟩⟩
    · exact ⟨fun hR => 𝔄                     _ ((htq x hx).1 hR), fun hR => by
        obtain ⟨t, ht, htA, htx⟩ := (htq x hx).2 hR
        exact ⟨t, 𝔄                     _ ht, htA, htx⟩⟩

private theorem auxiliary_independent {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A) :
    ∀ ⦃x y : V⦄, (c.toSubgraph.spanningCoe ⊔ S).Adj x y → x ∈ A → y ∉ A := by
  rintro x y (hd | hs) hx
  · exact hA hd hx
  · exact (hS.mp hs).2.2.elim (fun h => (h.1 hx).elim) (fun h => h.1)

private theorem star_reachable {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    {K : SimpleGraph V} (hr : ∀ x ∈ c.support.toFinset, K.Reachable x (r x))
    {x y : V} (h : S.Adj x y) :
    K.Reachable x y := by
  have h := hS.mp h
  rcases h.2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact hr _ h.1
  · exact (hr _ h.2.1).symm

private theorem lift_two_edges {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) (hreg : G.IsRegularOfDegree 3)
    {a x b : V} (ha : a ∈ c.support) (hx : x ∈ c.support) (hb : b ∈ c.support)
    (hax : a ≠ x) (hxb : x ≠ b) (hab : a ≠ b)
    (h₁ : G.Adj a x ∨ K.Reachable a x)
    (h₂ : G.Adj x b ∨ K.Reachable x b) :
    ∃ p : G.Walk a b, p.IsPath ∧ 2 ≤ p.length ∧
      ((¬ G.Adj a x ∨ ¬ G.Adj x b) → (G.Adj a x ∨ G.Adj x b) → 2 < p.length) ∧
      (∀ v ∈ p.support, (v ∈ c.support → v = a ∨ v = x ∨ v = b) ∧
        (v ∉ c.support → K.Reachable x v)) := by
  classical
  by_cases haxG : G.Adj a x
  · by_cases hxbG : G.Adj x b
    · refine ⟨.cons haxG hxbG.toWalk, ?_, by simp, ?_, ?_⟩
      · simp [Walk.isPath_def, Adj.toWalk, hax, hxb, hab]
      · rintro (hn | hn) <;> contradiction
      · intro v hv
        have hm : v = a ∨ v = x ∨ v = b := by simpa [Adj.toWalk] using hv
        exact ⟨fun _ => hm, fun hn => False.elim (hm.elim (fun e => hn (e ▸ ha))
          (fun h => h.elim (fun e => hn (e ▸ hx)) (fun e => hn (e ▸ hb))))⟩
    · obtain ⟨p, hp, hl, hinside, hr⟩ := outside_path hK hc hreg hx hb hxb
        (h₂.resolve_left hxbG)
      refine ⟨.cons haxG p, ?_, by simp; omega, by simp; omega, ?_⟩
      · rw [Walk.isPath_def, Walk.support_cons, 𝒲              ]
        exact ⟨fun hm => (hinside a hm ha).elim hax hab, hp.support_nodup⟩
      · intro v hv
        rcases 𝒽.mp             hv with rfl | hv
        · exact ⟨fun _ => Or.inl rfl, fun hn => (hn ha).elim⟩
        · exact ⟨fun h => Or.inr (hinside _ hv h), fun _ => hr _ hv⟩
  · by_cases hxbG : G.Adj x b
    · have hreach := h₁.resolve_left haxG
      obtain ⟨p, hp, hl, hinside, hr⟩ := outside_path hK hc hreg hx ha hax.symm hreach.symm
      refine ⟨(Walk.cons hxbG.symm p).reverse, ?_, by simp; omega, by simp; omega, ?_⟩
      · apply Walk.IsPath.reverse
        rw [Walk.isPath_def, Walk.support_cons, 𝒲              ]
        exact ⟨fun hm => (hinside b hm hb).elim hxb.symm hab.symm, hp.support_nodup⟩
      · intro v hv
        rw [Walk.support_reverse, 𝔡               , Walk.support_cons, 𝒽            ] at hv
        rcases hv with rfl | hv
        · exact ⟨fun _ => Or.inr (Or.inr rfl), fun hn => (hn hb).elim⟩
        · exact ⟨fun h => (hinside _ hv h).elim (fun e => Or.inr (Or.inl e)) Or.inl,
            fun _ => hr _ hv⟩
    · have hreach := h₁.resolve_left haxG
      obtain ⟨p, hp, hl, hinside, hr⟩ := outside_path hK hc hreg ha hb hab
        (hreach.trans (h₂.resolve_left hxbG))
      refine ⟨p, hp, by omega, ?_, fun v hv => ⟨?_, fun _ => hreach.symm.trans (hr _ hv)⟩⟩
      · rintro _ (h | h) <;> contradiction
      · exact fun h => (hinside v hv h).imp_right Or.inr

private theorem lift_through_representative {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) (hreg : G.IsRegularOfDegree 3)
    {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hr : ∀ x ∈ c.support.toFinset, K.Reachable x (r x))
    {a x b : V} (ha : a ∈ c.support) (hx : x ∈ c.support) (hb : b ∈ c.support)
    (hxA : x ∈ A) (hab : a ≠ b)
    (h₁ : (c.toSubgraph.spanningCoe ⊔ S).Adj a x)
    (h₂ : (c.toSubgraph.spanningCoe ⊔ S).Adj x b) :
    ∃ p : G.Walk a b, p.IsPath ∧ 2 ≤ p.length ∧
      ((¬ G.Adj a x ∨ ¬ G.Adj x b) → (G.Adj a x ∨ G.Adj x b) → 2 < p.length) ∧
      (∀ vertex ∈ p.support.dropLast, (vertex ∈ c.support.toFinset → vertex ∈ [a, x]) ∧
        (vertex ∉ c.support.toFinset → ∃ center ∈ [a, x], center ∈ A ∧ K.Reachable center vertex)) := by
  have liftEdge (y z : V) (h : (c.toSubgraph.spanningCoe ⊔ S).Adj y z) :
      G.Adj y z ∨ K.Reachable y z :=
    h.elim (fun hd => Or.inl (c.toSubgraph.adj_sub hd)) (fun hs => Or.inr (star_reachable hS hr hs))
  obtain ⟨p, hp, hl, hs, ht⟩ := lift_two_edges hK hc hreg ha hx hb h₁.ne h₂.ne hab
    (liftEdge _ _ h₁) (liftEdge _ _ h₂)
  refine ⟨p, hp, hl, hs, fun v hv => ⟨?_, ?_⟩⟩
  · intro hvR
    rcases (ht v (𝔀                        hv)).1 (𝒜.mp                 hvR) with e | e | e
    · simp [e]
    · simp [e]
    · exact False.elim (path_dropLast_avoids_end hp (e ▸ hv))
  · exact fun hn => ⟨x, by simp, hxA,
      (ht v (𝔀                        hv)).2 (fun h => hn (𝒜.mpr                 h))⟩

private theorem lift_auxiliary_walk {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : c.IsCycle) (hreg : G.IsRegularOfDegree 3)
    {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)
    (hr : ∀ x ∈ c.support.toFinset, K.Reachable x (r x))
    (hsep : ∀ ⦃x y⦄, x ∈ A → y ∈ A →
      K.Reachable x y → x = y)
    {a b : V} (q : (c.toSubgraph.spanningCoe ⊔ S).Walk a b)
    (ha : a ∉ A) (hb : b ∉ A) (hR : q.support ⊆ c.support) (ht : q.IsTrail)
    (hn : q.support.dropLast.Nodup) :
    ∃ p : G.Walk a b, q.length ≤ p.length ∧ p.support.dropLast.Nodup ∧
      (∀ vertex ∈ p.support.dropLast, (vertex ∈ c.support.toFinset → vertex ∈ q.support.dropLast) ∧
        (vertex ∉ c.support.toFinset → ∃ center ∈ q.support.dropLast, center ∈ A ∧ K.Reachable center vertex)) := by
  classical
  generalize hlength : q.length = n
  induction n using 𝓪                       generalizing a b
  rename_i n ih
  cases q with
  | nil => exact ⟨.nil, by rw [← hlength]; simp, by simp, by simp⟩
  | @cons a x b h₁ q =>
    by_cases hxA : x ∈ A
    · cases q with
      | nil => exact (hb hxA).elim
      | @cons _ y _ h₂ q =>
        have hR' : q.support ⊆ c.support := fun _ h =>
          hR (𝒴                    _ (𝒴                    _ h))
        have hay : a ≠ y := by
          rintro rfl
          have hne := (𝒲.mp               ht.edges_nodup).1
          exact hne (𝒽.mpr             (Or.inl (Sym2.eq_swap)))
        obtain ⟨s, hs, hlen, _, htrack⟩ := lift_through_representative hK hc hreg hS hr
          (hR (by simp)) (hR (by simp)) (hR' q.start_mem_support) hxA hay h₁ h₂
        let t := Walk.cons h₁ h₂.toWalk
        have htq : (t.append q).support.dropLast.Nodup := hn
        have hyA := auxiliary_independent hS hA h₂ hxA
        have hqN := (𝓣.mp                  ((dropLast_append_walk t q) ▸ htq)).2.1
        have hlt : q.length < n := by
          simp only [Walk.length_cons] at hlength
          omega
        obtain ⟨p, hp, hpN, hpT⟩ := ih q.length hlt q hyA hb hR'
          ht.of_cons.of_cons hqN rfl
        have hsT : (∀ vertex ∈ s.support.dropLast, (vertex ∈ c.support.toFinset → vertex ∈ t.support.dropLast) ∧
        (vertex ∉ c.support.toFinset → ∃ center ∈ t.support.dropLast, center ∈ A ∧ K.Reachable center vertex)) := by simpa [t, Adj.toWalk] using htrack
        refine ⟨s.append p, ?_, append_tracked _ _ hsep t q s p htq
          (hs.support_nodup.sublist (𝔅                     _)) hpN hsT hpT⟩
        rw [← hlength]
        simp only [Walk.length_append, Walk.length_cons]
        omega
    · have h₁G : G.Adj a x := by
        rcases h₁ with hd | hs
        · exact c.toSubgraph.adj_sub hd
        · exact (hS.mp hs).2.2.elim (fun h => (hxA h.2.2).elim) (fun h => (ha h.2.2).elim)
      have hR' : q.support ⊆ c.support := fun _ h => hR (𝒴                    _ h)
      rw [dropLast_cons_walk] at hn
      have hlt : q.length < n := by
        simp only [Walk.length_cons] at hlength
        omega
      obtain ⟨p, hp, hpN, hpT⟩ := ih q.length hlt q hxA hb hR'
        ht.of_cons (𝒲.mp               hn).2 rfl
      have hsT : (∀ vertex ∈ h₁G.toWalk.support.dropLast, (vertex ∈ c.support.toFinset → vertex ∈ h₁.toWalk.support.dropLast) ∧
        (vertex ∉ c.support.toFinset → ∃ center ∈ h₁.toWalk.support.dropLast, center ∈ A ∧ K.Reachable center vertex)) := by
        simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, 𝕭                      ,
          𝕬                      , 𝕜                 ]
        rintro _ rfl
        exact ⟨fun _ => rfl, fun hn => False.elim (hn (𝒜.mpr                 (hR (by simp))))⟩
      have htq : (h₁.toWalk.append q).support.dropLast.Nodup := by
        change (Walk.cons h₁ q).support.dropLast.Nodup
        exact dropLast_cons_walk h₁ q ▸ hn
      refine ⟨h₁G.toWalk.append p, ?_, append_tracked _ _ hsep h₁.toWalk q h₁G.toWalk p htq
        (by simp [Adj.toWalk]) hpN hsT hpT⟩
      rw [← hlength]
      simp only [Walk.length_append, Adj.toWalk, Walk.length_cons, Walk.length_nil, Nat.zero_add]
      omega

private theorem longer_cycle_of_mixed {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u}
    {K : SimpleGraph V} (hK : ∀ ⦃x y : V⦄, K.Adj x y ↔
      G.Adj x y ∧ ¬ (x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset))
    (hc : IsLongestCycle c) (hreg : G.IsRegularOfDegree 3)
    (hchord : ¬ HasChord c) {A : Finset V} {r : V → V}
    {S : SimpleGraph V} (hS : ∀ ⦃x y : V⦄, S.Adj x y ↔
      x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)))
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)
    (hr : ∀ x ∈ c.support.toFinset, K.Reachable x (r x))
    (hsep : ∀ ⦃x y⦄, x ∈ A → y ∈ A →
      K.Reachable x y → x = y)
    {v : V} {d : (c.toSubgraph.spanningCoe ⊔ S).Walk v v}
    (hd : d.IsCycle) (hds : d.support.toFinset = c.support.toFinset)
    {x y z : V} (hx : x ∈ A) (hxy : d.toSubgraph.Adj x y) (hxz : d.toSubgraph.Adj x z)
    (hry : c.toSubgraph.Adj x y) (hrz : ¬c.toSubgraph.Adj x z) :
    ∃ p : G.Walk y y, p.IsCycle ∧ c.length < p.length := by
  classical
  obtain ⟨w, hw, hws, hwe⟩ := orient_through_edge hd hxy.symm
  have hwR : w.support.toFinset = c.support.toFinset := by
    refine Eq.trans ?_ hds
    ext t
    simp only [𝒜                , ← Walk.mem_verts_toSubgraph, hwe]
  have hl : w.length = c.length := by rw [← rim_card hw, ← rim_card hc.1, hwR]
  have hwL := hw.three_le_length
  have hz : w.getVert 2 = z := by
    have hn : z ∈ w.toSubgraph.neighborSet (w.getVert 1) := by
      change w.toSubgraph.Adj w.snd z
      rw [hws, hwe]
      exact hxz
    rw [hw.neighborSet_toSubgraph_internal (i := 1) (by decide) (by omega)] at hn
    have hzy : z ≠ y := fun e => hrz (e ▸ hry)
    exact (by simpa [hzy] using hn : z = w.getVert 2).symm
  cases w with
  | nil => simp at hwL
  | @cons _ a _ h₁ q =>
    simp only [Walk.snd_cons] at hws
    subst a
    cases q with
    | nil => simp at hwL
    | @cons _ b _ h₂ q =>
      simp at hz
      subst b
      have hR : (Walk.cons h₁ (Walk.cons h₂ q)).support ⊆ c.support := fun _ ht =>
        𝒜.mp                 (hwR ▸ 𝒜.mpr                 ht)
      have hqR : q.support ⊆ c.support := fun _ ht =>
        hR (𝒴                    _ (𝒴                    _ ht))
      have hyA := auxiliary_independent hS hA h₁.symm hx
      have hzA := auxiliary_independent hS hA h₂ hx
      have hyz : y ≠ z := fun e => hrz (e ▸ hry)
      have hzG : ¬ G.Adj x z := fun h => hchord ⟨x, z, h, hR (by simp),
        hqR q.start_mem_support, fun he => hrz (Walk.adj_toSubgraph_iff_mem_edges.mpr he)⟩
      obtain ⟨s, hs, _, hsl, hsT⟩ := lift_through_representative hK hc.1 hreg hS hr
        (hR (by simp)) (hR (by simp)) (hqR q.start_mem_support) hx hyz h₁ h₂
      let t := Walk.cons h₁ h₂.toWalk
      have hn : (t.append q).support.dropLast.Nodup := hw.nodup_dropLast_support
      have hqN := (𝓣.mp                  ((dropLast_append_walk t q) ▸ hn)).2.1
      obtain ⟨p, hp, hpN, hpT⟩ := lift_auxiliary_walk hK hc.1 hreg hS hA hr hsep q hzA hyA hqR
        hw.isTrail.of_cons.of_cons hqN
      have hsT' : (∀ vertex ∈ s.support.dropLast, (vertex ∈ c.support.toFinset → vertex ∈ t.support.dropLast) ∧
        (vertex ∉ c.support.toFinset → ∃ center ∈ t.support.dropLast, center ∈ A ∧ K.Reachable center vertex)) := by simpa [t, Adj.toWalk] using hsT
      have hnodup := (append_tracked _ _ hsep t q s p hn
        (hs.support_nodup.sublist (𝔅                     _)) hpN hsT' hpT).1
      have hgain := hsl (Or.inr hzG) (Or.inl (c.toSubgraph.adj_sub hry.symm))
      have hlen : c.length < (s.append p).length := by
        rw [Walk.length_append, ← hl]
        simp only [Walk.length_cons]
        omega
      refine ⟨s.append p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, hlen⟩
      have hnonempty : ¬ (s.append p).Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
      have htail := (s.append p).tail_support_perm_dropLast_support.nodup_iff.mpr hnodup
      rw [← Walk.cons_support_tail hnonempty] at htail
      exact Walk.IsPath.mk' htail

end Lifting

theorem main : H1 → H2 → OMA.R_opg_chords_of_longest_cycles_R2_H2_R1.H1 := by
  intro transversal parity V _ _ G _ hk _ hreg u c hc hout
  classical
  by_contra hchord
  let R := c.support.toFinset
  let K : SimpleGraph V := {
    Adj x y := G.Adj x y ∧ ¬ (x ∈ R ∧ y ∈ R)
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hK : ∀ ⦃x y : V⦄, K.Adj x y ↔ G.Adj x y ∧ ¬ (x ∈ R ∧ y ∈ R) :=
    fun _ _ => Iff.rfl
  obtain ⟨A, hAR, hunique, hA⟩ := transversal V K.ConnectedComponent G u c
    K.connectedComponentMk hc.1 (fun x hx => three_in_class hk hK hc.1 hout x hx)
  let r (x : V) := if hx : x ∈ c.support then (hunique x hx).choose else x
  have hr (x : V) (hx : x ∈ R) : r x ∈ R ∧ r x ∈ A ∧ K.Reachable x (r x) := by
    have h := 𝒜.mp                 hx
    have hspec := (hunique x h).choose_spec.1
    rw [show r x = (hunique x h).choose from dif_pos h]
    exact ⟨𝒜.mpr                 (hAR _ hspec.1), hspec.1,
      ConnectedComponent.exact hspec.2.symm⟩
  have hsep : ∀ ⦃x y : V⦄, x ∈ A → y ∈ A → K.Reachable x y → x = y := by
    intro x y hx hy hxy
    have hun := (hunique x (hAR x hx)).choose_spec.2
    exact (hun x ⟨hx, rfl⟩).trans (hun y ⟨hy, ConnectedComponent.sound hxy.symm⟩).symm
  obtain ⟨a, ha, _⟩ := (hunique u c.start_mem_support).exists
  let S : SimpleGraph V := {
    Adj x y := x ∈ R ∧ y ∈ R ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A))
    symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2.2.elim (fun h => h.1 h.2.2) (fun h => h.1 h.2.2)⟩ }
  have hS : ∀ ⦃x y : V⦄, S.Adj x y ↔ x ∈ R ∧ y ∈ R ∧
      ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)) := fun _ _ => Iff.rfl
  obtain ⟨v, d, hd, hds, x, hx, y, z, hxy, hxz, hry, hrz⟩ :=
    mixed_auxiliary_cycle parity hK hc hreg A r hS a ha (hAR _ ha) hA hr
  obtain ⟨p, hp, hlen⟩ := longer_cycle_of_mixed hK hc hreg hchord hS hA
    (fun x hx => (hr x hx).2.2) hsep hd hds hx hxy hxz hry hrz
  exact (not_lt_of_ge (hc.2 y p hp)) hlen

end OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H1_R1


-- Credit: @longvvy

open scoped BigOperators
open SimpleGraph Finset

namespace OMA.P_opg_chords_H1

/-! ### Part 1: Finite-difference Combinatorial Nullstellensatz for `Fin n → Fin 3` -/

private def fdWeight : Fin 3 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -2
  | ⟨2, _⟩ => 1

private def fdOneD (k : ℕ) : ℤ :=
  ∑ r : Fin 3, fdWeight r * ((r : ℕ) : ℤ) ^ k

private lemma fdOneD_zero : fdOneD 0 = 0 := by decide
private lemma fdOneD_one : fdOneD 1 = 0 := by decide
private lemma fdOneD_two : fdOneD 2 = 2 := by decide

private lemma fd_monomial {n : ℕ} (e : Fin n → ℕ) (hsum : ∑ v : Fin n, e v = 2 * n) :
    (∑ c : Fin n → Fin 3,
      (∏ v : Fin n, fdWeight (c v)) * ∏ v : Fin n, ((c v : ℕ) : ℤ) ^ e v) =
    if (∀ v : Fin n, e v = 2) then (2 : ℤ) ^ n else 0 := by
  have hfactor :
      (∑ c : Fin n → Fin 3,
        (∏ v : Fin n, fdWeight (c v)) * ∏ v : Fin n, ((c v : ℕ) : ℤ) ^ e v) =
      ∏ v : Fin n, fdOneD (e v) := by
    simp_rw [← 𝓽                      ]
    exact (𝓳                (fun v (r : Fin 3) => fdWeight r * ((r : ℕ) : ℤ) ^ e v)).symm
  rw [hfactor]
  by_cases hall : ∀ v : Fin n, e v = 2
  · rw [if_pos hall]
    simp [hall, fdOneD_two]
  · rw [if_neg hall]
    have hex : ∃ v : Fin n, e v < 2 := by
      by_contra hge
      push Not at hge
      apply hall
      by_contra hne
      push Not at hne
      obtain ⟨v₀, hv₀⟩ := hne
      have hgt : 2 < e v₀ := lt_of_le_of_ne (hge v₀) (Ne.symm hv₀)
      have hlt : ∑ v : Fin n, 2 < ∑ v : Fin n, e v :=
        𝔳                 (fun v _ => hge v) ⟨v₀, 𝒢               v₀, hgt⟩
      simp at hlt
      omega
    obtain ⟨v₀, hv₀⟩ := hex
    apply 𝒾                   (𝒢               v₀)
    interval_cases h : e v₀
    · exact fdOneD_zero
    · exact fdOneD_one

/-! ### Part 2: 6-regular multigraphs have `4 ∣ #EO` -/

private lemma card_even_of_fixedPointFree_invol {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  classical
  induction hcard : S.card using 𝓪                       generalizing S with
  | h n ih =>
    by_cases hneS : S.Nonempty
    · obtain ⟨x, hx⟩ := hneS
      have hfx : f x ∈ S := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let S' := (S.erase x).erase (f x)
      have hsub : S'.card + 2 = S.card := by
        have hfx' : f x ∈ S.erase x := 𝒻.mpr                ⟨hne_x, hfx⟩
        have h1 : S'.card + 1 = (S.erase x).card := 𝓉                         hfx'
        have h2 : (S.erase x).card + 1 = S.card := 𝓉                         hx
        omega
      have hS' : Even S'.card := by
        apply ih S'.card (by omega) S'
        · intro y hy
          simp only [S', 𝒻               ] at hy ⊢
          refine ⟨?_, ?_, hmem y hy.2.2⟩
          · intro h; apply hy.2.1; have := congrArg f h; rwa [hinv y hy.2.2, hinv x hx] at this
          · intro h; apply hy.1; have := congrArg f h; rwa [hinv y hy.2.2] at this
        · intro y hy; exact hinv y (𝒯                       (𝒯                       hy))
        · intro y hy; exact hne y (𝒯                       (𝒯                       hy))
        · rfl
      obtain ⟨k, hk⟩ := hS'
      exact ⟨k + 1, by omega⟩
    · rw [← hcard, 𝓑.mp                                hneS, 𝔔                ]
      exact ⟨0, rfl⟩

private def mTail {V E : Type*} (u v : E → V) (O : E → Bool) (e : E) : V :=
  if O e then v e else u e

private def mOutDeg {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (O : E → Bool) (x : V) : ℕ :=
  (𝒥.filter           fun e : E => mTail u v O e = x).card

private def mCount {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (a : V → ℕ) : ℕ :=
  (𝒥.filter           fun O : E → Bool => ∀ x : V, mOutDeg u v O x = a x).card

private lemma even_mCount_of_all_odd {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [Nonempty V]
    (u v : E → V) (a : V → ℕ) (hodd : ∀ x : V, Odd (a x)) :
    Even (mCount u v a) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty V›
  let c : V → ℕ := 𝓦               a x₀ (a x₀ - 1)
  let P : Finset ((E → Bool) × E) :=
    𝒥.filter           fun p =>
      ∀ x : V, mOutDeg u v p.1 x = c x + if mTail u v p.1 p.2 = x then 1 else 0
  -- Fixed-point-free involution on P: flip bit at edge p.2
  have hP_even : Even P.card := by
    let fl : (E → Bool) × E → (E → Bool) × E := fun p => (𝓦               p.1 p.2 (!p.1 p.2), p.2)
    apply card_even_of_fixedPointFree_invol P fl
    · intro p hp
      simp only [P, 𝒞                , 𝒢              , true_and] at hp ⊢
      intro x
      have h1 := hp x
      -- Out-degree on E \ {p.2} is unchanged when updating p.1 at p.2
      have hrest : ∀ O : E → Bool,
          mOutDeg u v O x =
            ((𝒥.erase           p.2).filter fun e => mTail u v O e = x).card +
            if mTail u v O p.2 = x then 1 else 0 := by
        intro O
        unfold mOutDeg
        have hsplit : 𝒥.filter           (fun e => mTail u v O e = x) =
            (𝒥.erase           p.2).filter (fun e => mTail u v O e = x) ∪
            if mTail u v O p.2 = x then {p.2} else ∅ := by
          ext e
          by_cases he : e = p.2
          · subst he; by_cases ht : mTail u v O p.2 = x <;> simp [ht]
          · by_cases ht : mTail u v O p.2 = x <;> simp [he, ht]
        rw [hsplit, 𝓙                            ]
        · by_cases ht : mTail u v O p.2 = x <;> simp [ht]
        · by_cases ht : mTail u v O p.2 = x <;> simp [ht]
      have hsame :
          ((𝒥.erase           p.2).filter fun e => mTail u v (𝓦               p.1 p.2 (!p.1 p.2)) e = x) =
          ((𝒥.erase           p.2).filter fun e => mTail u v p.1 e = x) := by
        refine 𝕄                   fun e he => ?_
        have hne : e ≠ p.2 := (𝒻.mp                he).1
        simp [mTail, 𝓒                     hne]
      have h2 := hrest p.1
      have h3 := hrest (𝓦               p.1 p.2 (!p.1 p.2))
      rw [hsame] at h3
      simp only [fl]
      omega
    · intro p _
      rcases p with ⟨O, e₀⟩
      dsimp only [fl]
      refine Prod.ext ?_ rfl
      funext e
      by_cases he : e = e₀
      · subst he; simp
      · simp [𝓒                     he]
    · intro p _ h
      have h1 := congrFun (congrArg Prod.fst h) p.2
      simp [fl] at h1
  -- Group P by x = mTail u v p.1 p.2
  have hP_sum : P.card =
      ∑ x : V, (c x + 1) * mCount u v (fun y => c y + if x = y then 1 else 0) := by
    have h1 : P.card = ∑ x : V, (P.filter fun p => mTail u v p.1 p.2 = x).card := by
      rw [← 𝔇                  ]
      · congr 1; ext p; simp
      · intro x _ y _ hxy
        change Disjoint _ _
        rw [𝒷                   ]
        intro p hp1 hp2
        exact hxy ((𝒞.mp                 hp1).2.symm.trans (𝒞.mp                 hp2).2)
    rw [h1]
    refine 𝒬                rfl fun x _ => ?_
    let Sx := 𝒥.filter           fun O : E → Bool =>
      ∀ y : V, mOutDeg u v O y = c y + if x = y then 1 else 0
    have hfib : (P.filter fun p => mTail u v p.1 p.2 = x).card =
        ∑ O ∈ Sx, (𝒥.filter           fun e : E => mTail u v O e = x).card := by
      rw [← 𝕍                ]
      refine 𝒹               (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [P, Sx, 𝒞                , 𝒢              , true_and, 𝔙               ] at hp ⊢
        refine ⟨fun y => ?_, hp.2⟩
        have hy := hp.1 y
        rw [hp.2] at hy
        exact hy
      · intro p₁ _ p₂ _ h
        rcases p₁ with ⟨o1, e1⟩
        rcases p₂ with ⟨o2, e2⟩
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · rintro ⟨O, e⟩ hmem
        simp only [Sx, 𝔙               , 𝒞                , 𝒢              , true_and] at hmem
        refine ⟨(O, e), ?_, rfl⟩
        simp only [P, 𝒞                , 𝒢              , true_and]
        exact ⟨fun y => by rw [hmem.2]; exact hmem.1 y, hmem.2⟩
    rw [hfib]
    have hconst : ∀ O ∈ Sx, (𝒥.filter           fun e : E => mTail u v O e = x).card = c x + 1 := by
      intro O hO
      have := (𝒞.mp                 hO).2 x
      simpa [mOutDeg] using this
    rw [𝒬                rfl hconst, 𝓵               , smul_eq_mul, mul_comm]
    simp [mCount, Sx]
  -- Reduce hP_sum mod 2
  have hmod : P.card % 2 = mCount u v a % 2 := by
    rw [hP_sum]
    have hsplit : (∑ x : V, (c x + 1) * mCount u v (fun y => c y + if x = y then 1 else 0)) =
        (c x₀ + 1) * mCount u v (fun y => c y + if x₀ = y then 1 else 0) +
        ∑ x ∈ 𝒥.erase           x₀,
          (c x + 1) * mCount u v (fun y => c y + if x = y then 1 else 0) :=
      (𝓇                    _ _ (𝒢               x₀)).symm
    rw [hsplit]
    have hrest_even : Even (∑ x ∈ 𝒥.erase           x₀,
        (c x + 1) * mCount u v (fun y => c y + if x = y then 1 else 0)) := by
      apply 𝔟              
      intro x hx
      have hne : x ≠ x₀ := (𝒻.mp                hx).1
      have hcx : c x = a x := 𝓒                     hne _ _
      obtain ⟨k, hk⟩ := hodd x
      exact Even.mul_right ⟨k + 1, by omega⟩ _
    have hx0_eq : (fun y => c y + if x₀ = y then 1 else 0) = a := by
      funext y
      by_cases hy : y = x₀
      · subst hy
        obtain ⟨k, hk⟩ := hodd y
        simp [c, 𝔁                   ]; omega
      · simp [c, 𝓒                     hy, Ne.symm hy]
    have hcx0 : c x₀ + 1 = a x₀ := by
      obtain ⟨k, hk⟩ := hodd x₀
      simp [c, 𝔁                   ]; omega
    rw [hx0_eq, hcx0]
    obtain ⟨k, hk⟩ := hodd x₀
    obtain ⟨r, hr⟩ := hrest_even
    rw [hk, hr]
    have heq : (2 * k + 1) * mCount u v a + (r + r) =
        mCount u v a + 2 * (k * mCount u v a + r) := by ring
    rw [heq]
    omega
  obtain ⟨r, hr⟩ := hP_even
  rw [Nat.even_iff]
  omega

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma four_dvd_mCount_three {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (u v : E → V) (hk : 1 ≤ 𝒪            V)
    (hdeg : ∀ x : V,
      (𝒥.filter           fun e : E => u e = x).card +
      (𝒥.filter           fun e : E => v e = x).card = 6) :
    4 ∣ mCount u v (fun _ => 3) := by
  classical
  have : Nonempty V := 𝔂.mp                    (by omega)
  let OddO : Finset (E → Bool) := 𝒥.filter           fun O => ∀ x : V, Odd (mOutDeg u v O x)
  have hEcard : 𝒪            E = 3 * 𝒪            V := by
    have h1 : ∑ x : V, (𝒥.filter           fun e : E => u e = x).card = 𝒪            E := by
      simpa using (𝓀                                
        (f := u) (s := 𝒥          ) (t := 𝒥          ) (fun _ _ => 𝒢               _)).symm
    have h2 : ∑ x : V, (𝒥.filter           fun e : E => v e = x).card = 𝒪            E := by
      simpa using (𝓀                                
        (f := v) (s := 𝒥          ) (t := 𝒥          ) (fun _ _ => 𝒢               _)).symm
    have hsum : ∑ x : V, ((𝒥.filter           fun e : E => u e = x).card +
        (𝒥.filter           fun e : E => v e = x).card) = 6 * 𝒪            V := by
      simp [hdeg]; ring
    rw [𝒰                     , h1, h2] at hsum
    omega
  -- Step 1: 4 ∣ OddO.card
  have hOdd_dvd : 4 ∣ OddO.card := by
    by_cases hne : OddO.Nonempty
    · obtain ⟨O₀, hO₀⟩ := hne
      simp only [OddO, 𝒞                , 𝒢              , true_and] at hO₀
      -- Incidence linear map incMap : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)
      let incMap : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
        { toFun := fun f x =>
            (∑ e : E, if u e = x then f e else 0) + (∑ e : E, if v e = x then f e else 0)
          map_add' := fun f g => by
            funext x
            simp only [Pi.add_apply]
            have h1 : ∀ w : E → V, (∑ e : E, if w e = x then f e + g e else 0) =
                (∑ e : E, if w e = x then f e else 0) + (∑ e : E, if w e = x then g e else 0) := by
              intro w
              rw [← 𝒰                     ]
              refine 𝒬                rfl fun e _ => ?_
              split_ifs <;> simp
            rw [h1 u, h1 v]; ring
          map_smul' := fun r f => by
            funext x
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have h1 : ∀ w : E → V, (∑ e : E, if w e = x then r * f e else 0) =
                r * (∑ e : E, if w e = x then f e else 0) := by
              intro w
              rw [𝓢             ]
              refine 𝒬                rfl fun e _ => ?_
              split_ifs <;> simp
            rw [h1 u, h1 v]; ring }
      -- Bijection between OddO and ker incMap
      have hcard_ker : OddO.card = 𝒪            (LinearMap.ker incMap) := by
        rw [← 𝓶               ]
        refine 𝒹              
          (fun O hO => ⟨fun e => if O e ≠ O₀ e then (1 : ZMod 2) else 0, ?_⟩)
          (fun _ _ => 𝒢               _) ?_ ?_
        · simp only [OddO, 𝒞                , 𝒢              , true_and] at hO
          rw [LinearMap.mem_ker]
          funext x
          have hmod2 : ∀ O : E → Bool,
              ((mOutDeg u v O x : ℕ) : ZMod 2) =
              ∑ e : E, if mTail u v O e = x then (1 : ZMod 2) else 0 := by
            intro O; simp [mOutDeg]
          have hdiff : ∀ e : E,
              ((if mTail u v O e = x then (1 : ZMod 2) else 0) +
               (if mTail u v O₀ e = x then (1 : ZMod 2) else 0)) =
              (if u e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) +
              (if v e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) := by
            intro e
            simp only [mTail]
            rcases 𝒱                        (O e) with hOe | hOe <;>
              rcases 𝒱                        (O₀ e) with hO0e | hO0e <;>
              by_cases hu : u e = x <;> by_cases hv : v e = x <;>
              simp [hOe, hO0e, hu, hv] <;> decide
          have hsum_eq :
              incMap (fun e => if O e ≠ O₀ e then (1 : ZMod 2) else 0) x =
              ((mOutDeg u v O x : ℕ) : ZMod 2) + ((mOutDeg u v O₀ x : ℕ) : ZMod 2) := by
            rw [hmod2 O, hmod2 O₀, ← 𝒰                     ]
            change (∑ e : E, if u e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) +
                (∑ e : E, if v e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) = _
            rw [← 𝒰                     ]
            refine 𝒬                rfl fun e _ => (hdiff e).symm
          rw [hsum_eq]
          obtain ⟨k1, hk1⟩ := hO x
          obtain ⟨k2, hk2⟩ := hO₀ x
          rw [hk1, hk2]
          push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          simp [h2]
          exact (by decide : (1 : ZMod 2) + 1 = 0)
        · intro O₁ _ O₂ _ heq
          have hfn := congrArg Subtype.val heq
          funext e
          have he := congrFun hfn e
          cases h1 : O₁ e <;> cases h2 : O₂ e <;> cases h0 : O₀ e <;>
            simp [h1, h2, h0] at he ⊢
        · rintro ⟨f, hf⟩ _
          let O : E → Bool := fun e => if f e = 1 then !O₀ e else O₀ e
          have hf_eq : (fun e => if O e ≠ O₀ e then (1 : ZMod 2) else 0) = f := by
            funext e
            have hfe : f e = 0 ∨ f e = 1 := zmod2_cases (f e)
            rcases hfe with h0 | h1
            · simp [O, h0]
            · simp [O, h1]
          refine ⟨O, ?_, Subtype.ext hf_eq⟩
          simp only [OddO, 𝒞                , 𝒢              , true_and]
          intro x
          have hfx := congrFun (LinearMap.mem_ker.mp hf) x
          rw [← hf_eq] at hfx
          have hmod2 : ∀ O' : E → Bool,
              ((mOutDeg u v O' x : ℕ) : ZMod 2) =
              ∑ e : E, if mTail u v O' e = x then (1 : ZMod 2) else 0 := by
            intro O'; simp [mOutDeg]
          have hdiff : ∀ e : E,
              ((if mTail u v O e = x then (1 : ZMod 2) else 0) +
               (if mTail u v O₀ e = x then (1 : ZMod 2) else 0)) =
              (if u e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) +
              (if v e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) := by
            intro e
            simp only [mTail]
            rcases 𝒱                        (O e) with hOe | hOe <;>
              rcases 𝒱                        (O₀ e) with hO0e | hO0e <;>
              by_cases hu : u e = x <;> by_cases hv : v e = x <;>
              simp [hOe, hO0e, hu, hv] <;> decide
          have hsum_eq :
              ((mOutDeg u v O x : ℕ) : ZMod 2) + ((mOutDeg u v O₀ x : ℕ) : ZMod 2) = 0 := by
            rw [hmod2 O, hmod2 O₀, ← 𝒰                     ]
            have hstep : (∑ e : E, ((if mTail u v O e = x then (1 : ZMod 2) else 0) +
                (if mTail u v O₀ e = x then (1 : ZMod 2) else 0))) =
                incMap (fun e => if O e ≠ O₀ e then (1 : ZMod 2) else 0) x := by
              have h1 := 𝒬                rfl fun e (_ : e ∈ 𝒥          ) => hdiff e
              rw [h1, 𝒰                     ]
              rfl
            rw [hstep, hfx]
            rfl
          have hO0_z : ((mOutDeg u v O₀ x : ℕ) : ZMod 2) = 1 := by
            obtain ⟨k, hk⟩ := hO₀ x
            rw [hk]; push_cast
            have h2 : (2 : ZMod 2) = 0 := by decide
            simp [h2]
          rw [hO0_z] at hsum_eq
          have hO_z : ((mOutDeg u v O x : ℕ) : ZMod 2) = 1 := by
            rcases zmod2_cases ((mOutDeg u v O x : ℕ) : ZMod 2) with h0 | h1
            · rw [h0, zero_add] at hsum_eq; exact absurd hsum_eq (by decide)
            · exact h1
          rw [Nat.odd_iff]
          by_contra hev
          have h0 : mOutDeg u v O x % 2 = 0 := by omega
          have hdiv : 2 ∣ mOutDeg u v O x := Nat.dvd_of_mod_eq_zero h0
          obtain ⟨k, hk⟩ := hdiv
          rw [hk] at hO_z
          push_cast at hO_z
          have h2 : (2 : ZMod 2) = 0 := by decide
          simp [h2] at hO_z
      -- Bound finrank (ker incMap) ≥ 2 via range incMap ≤ ker sumMap
      let sumMap : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun g => ∑ x : V, g x
          map_add' := fun g₁ g₂ => by simp [𝒰                     ]
          map_smul' := fun r g => by simp [𝓢             ] }
      have hrange_le : LinearMap.range incMap ≤ LinearMap.ker sumMap := by
        rintro _ ⟨f, rfl⟩
        rw [LinearMap.mem_ker]
        change ∑ x : V, ((∑ e : E, if u e = x then f e else 0) +
            (∑ e : E, if v e = x then f e else 0)) = 0
        have hswap : ∀ w : E → V, (∑ x : V, ∑ e : E, if w e = x then f e else 0) = ∑ e : E, f e := by
          intro w; rw [𝓺              ]; refine 𝒬                rfl fun e _ => by simp
        rw [𝒰                     , hswap u, hswap v, ← two_mul]
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul]
      have hsurj : LinearMap.range sumMap = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro r
        obtain ⟨x₀⟩ := ‹Nonempty V›
        refine ⟨fun x => if x = x₀ then r else 0, ?_⟩
        change ∑ x : V, (if x = x₀ then r else 0) = r
        simp
      have hker_sum : Module.finrank (ZMod 2) (LinearMap.ker sumMap) + 1 = 𝒪            V := by
        have h := LinearMap.finrank_range_add_finrank_ker sumMap
        rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi] at h
        omega
      have hrange_le_rk : Module.finrank (ZMod 2) (LinearMap.range incMap) ≤ 𝒪            V - 1 := by
        have := Submodule.finrank_mono hrange_le
        omega
      have hrk_ker : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker incMap) := by
        have h := LinearMap.finrank_range_add_finrank_ker incMap
        rw [Module.finrank_pi] at h
        omega
      have hcard_pow : 𝒪            (LinearMap.ker incMap) =
          2 ^ Module.finrank (ZMod 2) (LinearMap.ker incMap) := by
        simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker incMap)
      rw [hcard_ker, hcard_pow]
      have : 4 = 2 ^ 2 := by decide
      rw [this]
      exact Nat.pow_dvd_pow 2 hrk_ker
    · rw [𝓑.mp                                hne, 𝔔                ]
      exact dvd_zero 4
  -- Step 2: Partition OddO by out-degree sequence a : V → Fin 7
  have hle6 : ∀ (O : E → Bool) (x : V), mOutDeg u v O x ≤ 6 := by
    intro O x
    have hsub : (𝒥.filter           fun e : E => mTail u v O e = x) ⊆
        (𝒥.filter           fun e : E => u e = x) ∪ (𝒥.filter           fun e : E => v e = x) := by
      intro e he
      simp only [𝓘               , 𝒞                , 𝒢              , true_and] at he ⊢
      simp only [mTail] at he
      rcases 𝒱                        (O e) with h | h <;> simp [h] at he <;> simp [he]
    have := (𝕏                   hsub).trans (𝕌                    _ _)
    have hd := hdeg x
    unfold mOutDeg; omega
  have hrev_deg : ∀ (O : E → Bool) (x : V),
      mOutDeg u v O x + mOutDeg u v (fun e => !O e) x = 6 := by
    intro O x
    have hsplit : ∀ e : E,
        (if mTail u v O e = x then 1 else 0) + (if mTail u v (fun e => !O e) e = x then 1 else 0) =
        (if u e = x then 1 else 0) + (if v e = x then 1 else 0) := by
      intro e; simp only [mTail]
      rcases 𝒱                        (O e) with hOe | hOe <;>
        by_cases hu : u e = x <;> by_cases hv : v e = x <;> simp [hOe, hu, hv]
    have hsum : (∑ e : E, ((if mTail u v O e = x then 1 else 0) +
        (if mTail u v (fun e => !O e) e = x then 1 else 0))) =
        ∑ e : E, ((if u e = x then 1 else 0) + (if v e = x then 1 else 0)) :=
      𝒬                rfl fun e _ => hsplit e
    simp only [𝒰                     , ← 𝒵                 ] at hsum
    have hd := hdeg x
    unfold mOutDeg; omega
  let A : Finset (V → Fin 7) := 𝒥.filter           fun a => ∀ x : V, Odd (a x).val
  let a3 : V → Fin 7 := fun _ => ⟨3, by decide⟩
  have ha3 : a3 ∈ A := by
    simp only [A, a3, 𝒞                , 𝒢              , true_and]
    intro _; exact ⟨1, rfl⟩
  have hOdd_sum : OddO.card = ∑ a ∈ A, mCount u v (fun x => (a x).val) := by
    have h := 𝓀                                
      (f := fun O : E → Bool => fun x : V => (⟨mOutDeg u v O x, by have := hle6 O x; omega⟩ : Fin 7))
      (s := OddO) (t := A) (fun O hO => by
        have hO' : O ∈ OddO := hO
        simp only [OddO, A, 𝕃             , 𝒞                , 𝒢              , true_and] at hO' ⊢
        exact fun x => hO' x)
    rw [h]
    refine 𝒬                rfl fun a ha => ?_
    congr 1
    ext O
    simp only [OddO, A, 𝒞                , 𝒢              , true_and] at ha ⊢
    constructor
    · rintro ⟨_, hEq⟩ x
      exact congrArg Fin.val (congrFun hEq x)
    · intro hEq
      refine ⟨fun x => by rw [hEq x]; exact ha x, ?_⟩
      funext x; exact Fin.ext (hEq x)
  have hnon_euler : 4 ∣ ∑ a ∈ A.erase a3, mCount u v (fun x => (a x).val) := by
    -- Pair each a ∈ A.erase a3 with rev a := fun x => 6 - a x
    let rev : (V → Fin 7) → (V → Fin 7) := fun a x => ⟨6 - (a x).val, by omega⟩
    have hrev_mem : ∀ a ∈ A.erase a3, rev a ∈ A.erase a3 := by
      intro a ha
      simp only [A, 𝒻               , 𝒞                , 𝒢              , true_and] at ha ⊢
      refine ⟨?_, fun x => ?_⟩
      · intro h; apply ha.1; funext x
        have hlt := (a x).isLt
        have hx := congrArg Fin.val (congrFun h x)
        simp only [rev, a3] at hx
        exact Fin.ext (by change (a x).val = 3; omega)
      · have hlt := (a x).isLt
        obtain ⟨k, hk⟩ := ha.2 x
        exact ⟨2 - k, by change 6 - (a x).val = _; omega⟩
    have hrev_inv : ∀ a ∈ A.erase a3, rev (rev a) = a := by
      intro a _; funext x; ext; change 6 - (6 - (a x).val) = (a x).val; omega
    have hrev_ne : ∀ a ∈ A.erase a3, rev a ≠ a := by
      intro a ha h
      apply (𝒻.mp                ha).1
      funext x
      have hx := congrArg Fin.val (congrFun h x)
      simp only [rev] at hx
      exact Fin.ext (by change (a x).val = 3; omega)
    have hrev_cnt : ∀ a ∈ A.erase a3,
        mCount u v (fun x => (rev a x).val) = mCount u v (fun x => (a x).val) := by
      intro a _
      refine 𝒹               (fun O _ => fun e => !O e) ?_ ?_ ?_
      · intro O hO
        simp only [𝒞                , 𝒢              , true_and] at hO ⊢
        intro x
        have h1 := hO x
        have h2 := hrev_deg O x
        change mOutDeg u v (fun e => !O e) x = (a x).val
        simp only [rev] at h1
        omega
      · intro O₁ _ O₂ _ h
        funext e
        have := congrFun h e
        cases h1 : O₁ e <;> cases h2 : O₂ e <;> simp_all
      · intro O hO
        simp only [𝒞                , 𝒢              , true_and] at hO
        refine ⟨fun e => !O e, ?_, by funext e; simp⟩
        simp only [𝒞                , 𝒢              , true_and]
        intro x
        have h1 := hO x
        have h2 := hrev_deg O x
        change mOutDeg u v (fun e => !O e) x = 6 - (a x).val
        omega
    -- Every term in the sum is even by Louvre Lemma, and pairing with rev gives another factor of 2!
    have h2sum : ∀ S : Finset (V → Fin 7),
        (∀ a ∈ S, rev a ∈ S) → (∀ a ∈ S, rev a ≠ a) →
        (∀ a ∈ S, Even (mCount u v (fun x => (a x).val))) →
        (∀ a ∈ S, mCount u v (fun x => (rev a x).val) = mCount u v (fun x => (a x).val)) →
        4 ∣ ∑ a ∈ S, mCount u v (fun x => (a x).val) := by
      intro S
      induction hcard : S.card using 𝓪                       generalizing S with
      | h n ih =>
        intro hmem hne hev hcnt
        by_cases hS : S.Nonempty
        · obtain ⟨a, ha⟩ := hS
          let S' := (S.erase a).erase (rev a)
          have hra : rev a ∈ S := hmem a ha
          have hnea : rev a ≠ a := hne a ha
          have hsub : S'.card < n := by
            have h1 : S'.card + 1 = (S.erase a).card :=
              𝓉                         (𝒻.mpr                ⟨hnea, hra⟩)
            have h2 : (S.erase a).card + 1 = S.card := 𝓉                         ha
            omega
          have hsum_split : (∑ x ∈ S, mCount u v (fun y => (x y).val)) =
              mCount u v (fun y => (a y).val) + mCount u v (fun y => (rev a y).val) +
              ∑ x ∈ S', mCount u v (fun y => (x y).val) := by
            rw [← 𝓇                    _ _ ha,
              ← 𝓇                    _ _ (𝒻.mpr                ⟨hnea, hra⟩)]
            ring
          rw [hsum_split, hcnt a ha]
          obtain ⟨k, hk⟩ := hev a ha
          have hpair : 4 ∣ mCount u v (fun y => (a y).val) + mCount u v (fun y => (a y).val) := by
            exact ⟨k, by omega⟩
          have hrest : 4 ∣ ∑ x ∈ S', mCount u v (fun y => (x y).val) := by
            refine ih S'.card hsub S' rfl ?_ ?_ ?_ ?_
            · intro x hx
              simp only [S', 𝒻               ] at hx ⊢
              refine ⟨?_, ?_, hmem x hx.2.2⟩
              · intro h; apply hx.2.1; funext z
                have hlt1 := (x z).isLt; have hlt2 := (a z).isLt
                have := congrArg (fun g => (g z).val) h
                simp only [rev] at this; exact Fin.ext (by omega)
              · intro h; apply hx.1; funext z
                have hlt1 := (x z).isLt; have hlt2 := (a z).isLt
                have := congrArg (fun g => (g z).val) h
                simp only [rev] at this
                exact Fin.ext (by change (x z).val = 6 - (a z).val; omega)
            · intro x hx; exact hne x (𝒯                       (𝒯                       hx))
            · intro x hx; exact hev x (𝒯                       (𝒯                       hx))
            · intro x hx; exact hcnt x (𝒯                       (𝒯                       hx))
          exact dvd_add hpair hrest
        · rw [𝓑.mp                                hS, 𝔷               ]
          exact dvd_zero 4
    apply h2sum (A.erase a3) hrev_mem hrev_ne _ hrev_cnt
    intro a ha
    exact even_mCount_of_all_odd u v _ (𝒞.mp                 (𝒯                       ha)).2
  rw [← 𝓇                    _ _ ha3] at hOdd_sum
  have h4 : 4 ∣ mCount u v (fun x => (a3 x).val) +
      ∑ a ∈ A.erase a3, mCount u v (fun x => (a x).val) := hOdd_sum ▸ hOdd_dvd
  exact (Nat.dvd_add_left hnon_euler).mp h4

/-! ### Part 3: Cycle-plus-triangles graph `D` has `#EO(D) ≡ 2 (mod 4)` and a proper 3-coloring -/

private def nextFin {n : ℕ} (hn : 0 < n) (k : Fin n) : Fin n :=
  ⟨(k.val + 1) % n, 𝓥          _ hn⟩

private def prevFin {n : ℕ} (hn : 0 < n) (k : Fin n) : Fin n :=
  ⟨(k.val + n - 1) % n, 𝓥          _ hn⟩

private lemma prevFin_nextFin {n : ℕ} (hn : 0 < n) (k : Fin n) :
    prevFin hn (nextFin hn k) = k := by
  ext
  simp only [prevFin, nextFin]
  by_cases h : k.val + 1 < n
  · rw [𝒩                h]
    have : k.val + 1 + n - 1 = k.val + n := by omega
    rw [this, 𝓗                , 𝒩                k.isLt]
  · have hk : k.val + 1 = n := by omega
    rw [hk, 𝓬           ]
    have : 0 + n - 1 = k.val := by omega
    rw [this, 𝒩                k.isLt]

private lemma nextFin_prevFin {n : ℕ} (hn : 0 < n) (k : Fin n) :
    nextFin hn (prevFin hn k) = k := by
  ext
  simp only [prevFin, nextFin]
  have hklt := k.isLt
  by_cases h : k.val = 0
  · have h1 : k.val + n - 1 = n - 1 := by omega
    have h2 : (n - 1) % n = n - 1 := 𝒩                (by omega)
    rw [h1, h2, show n - 1 + 1 = n by omega, 𝓬           , h]
  · have h1 : k.val + n - 1 = (k.val - 1) + n := by omega
    have h2 : (k.val - 1) % n = k.val - 1 := 𝒩                (by omega)
    rw [h1, 𝓗                , h2, show k.val - 1 + 1 = k.val by omega, 𝒩                hklt]

private def triEquiv (m : ℕ) : Fin m × Fin 3 ≃ Fin (3 * m) where
  toFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 3, by omega⟩, ⟨k.val % 3, 𝓥          _ (by decide)⟩)
  left_inv p := by
    ext
    · change (3 * p.1.val + p.2.val) / 3 = p.1.val; omega
    · change (3 * p.1.val + p.2.val) % 3 = p.2.val; omega
  right_inv k := by
    ext; change 3 * (k.val / 3) + k.val % 3 = k.val; omega

private def T {m : ℕ} (σ : Equiv.Perm (Fin (3 * m))) (i : Fin m) (r : Fin 3) : Fin (3 * m) :=
  σ (triEquiv m (i, r))

private def decode {m : ℕ} (σ : Equiv.Perm (Fin (3 * m))) (v : Fin (3 * m)) : Fin m × Fin 3 :=
  (triEquiv m).symm (σ.symm v)

private lemma T_decode {m : ℕ} (σ : Equiv.Perm (Fin (3 * m))) (v : Fin (3 * m)) :
    T σ (decode σ v).1 (decode σ v).2 = v := by simp [T, decode]

private lemma decode_T {m : ℕ} (σ : Equiv.Perm (Fin (3 * m))) (i : Fin m) (r : Fin 3) :
    decode σ (T σ i r) = (i, r) := by simp [T, decode]

private def cptU {m : ℕ} (σ : Equiv.Perm (Fin (3 * m))) :
    Fin (3 * m) ⊕ (Fin m × Fin 3) → Fin (3 * m)
  | .inl k => k
  | .inr (i, r) => T σ i r

private def cptV {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin (3 * m))) :
    Fin (3 * m) ⊕ (Fin m × Fin 3) → Fin (3 * m)
  | .inl k => nextFin (by omega) k
  | .inr (i, r) => T σ i (nextFin (by decide) r)

private lemma cpt_deg {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin (3 * m))) (x : Fin (3 * m)) :
    (𝒥.filter           fun e => cptU σ e = x).card +
    (𝒥.filter           fun e => cptV hm σ e = x).card = 4 := by
  have hU : (𝒥.filter           fun e => cptU σ e = x).card = 2 := by
    have hset : (𝒥.filter           fun e => cptU σ e = x) =
        {Sum.inl x, Sum.inr (decode σ x)} := by
      ext e
      simp only [𝒞                , 𝒢              , true_and,
        𝓐                , 𝓆                   ]
      rcases e with k | ⟨i, r⟩
      · simp [cptU]
      · simp only [cptU, Sum.inr.injEq, reduceCtorEq, false_or]
        constructor
        · intro h; rw [← h, decode_T]
        · intro h
          have ht := congrArg (fun p => T σ p.1 p.2) h
          exact ht.trans (T_decode σ x)
    rw [hset, 𝓷                (by simp)]
  have hV : (𝒥.filter           fun e => cptV hm σ e = x).card = 2 := by
    have hset : (𝒥.filter           fun e => cptV hm σ e = x) =
        {Sum.inl (prevFin (by omega) x),
         Sum.inr ((decode σ x).1, prevFin (by decide) (decode σ x).2)} := by
      ext e
      simp only [𝒞                , 𝒢              , true_and,
        𝓐                , 𝓆                   ]
      rcases e with k | ⟨i, r⟩
      · simp only [cptV, Sum.inl.injEq, reduceCtorEq, or_false]
        constructor
        · intro h; rw [← h, prevFin_nextFin]
        · intro h; rw [h, nextFin_prevFin]
      · simp only [cptV, Sum.inr.injEq, reduceCtorEq, false_or]
        constructor
        · intro h
          have hd := congrArg (decode σ) h
          simp only [decode_T] at hd
          rcases Prod.mk.inj hd with ⟨hi, hr⟩
          exact Prod.ext hi (by
            have h1 := congrArg (prevFin (by decide)) hr
            rwa [prevFin_nextFin] at h1)
        · intro h
          rcases Prod.mk.inj h with ⟨hi, hr⟩
          rw [hi, hr, nextFin_prevFin, T_decode]
    rw [hset, 𝓷                (by simp)]
  omega

private def cycOut {n : ℕ} (hn : 0 < n) (O : Fin n → Bool) (v : Fin n) : ℕ :=
  (if O v = false then 1 else 0) + (if O (prevFin hn v) = true then 1 else 0)

private lemma tri_ext_count (a b c : Fin 3) :
    (𝒥.filter           fun t : Fin 3 → Bool =>
      a.val + (if t 0 = false then 1 else 0) + (if t 2 = true then 1 else 0) = 2 ∧
      b.val + (if t 1 = false then 1 else 0) + (if t 0 = true then 1 else 0) = 2 ∧
      c.val + (if t 2 = false then 1 else 0) + (if t 1 = true then 1 else 0) = 2).card =
    (if a.val + b.val + c.val = 3 then 1 else 0) +
    (if a.val = 1 ∧ b.val = 1 ∧ c.val = 1 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma cpt_eo_mod_four {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin (3 * m))) :
    mCount (cptU σ) (cptV hm σ) (fun _ => 2) % 4 = 2 := by
  classical
  have hn : 0 < 3 * m := by omega
  -- Split orientation O : Fin (3*m) ⊕ (Fin m × Fin 3) → Bool into (OC, OT)
  have hsplit_eo : mCount (cptU σ) (cptV hm σ) (fun _ => 2) =
      ∑ OC : Fin (3 * m) → Bool,
        ∏ i : Fin m,
          ((if cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3
            then 1 else 0) +
           (if cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1
            then 1 else 0)) := by
    let Φ : (Fin (3 * m) ⊕ (Fin m × Fin 3) → Bool) ≃
        (Fin (3 * m) → Bool) × (Fin m → Fin 3 → Bool) :=
      { toFun := fun O => (fun k => O (.inl k), fun i r => O (.inr (i, r)))
        invFun := fun p e => match e with | .inl k => p.1 k | .inr (i, r) => p.2 i r
        left_inv := fun O => by funext e; cases e <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hdeg_split : ∀ (O : Fin (3 * m) ⊕ (Fin m × Fin 3) → Bool) (i : Fin m) (r : Fin 3),
        mOutDeg (cptU σ) (cptV hm σ) O (T σ i r) =
        cycOut hn (Φ O).1 (T σ i r) +
          (if (Φ O).2 i r = false then 1 else 0) +
          (if (Φ O).2 i (prevFin (by decide) r) = true then 1 else 0) := by
      intro O i r
      unfold mOutDeg
      let x := T σ i r
      have hset : (𝒥.filter           fun e => mTail (cptU σ) (cptV hm σ) O e = x) =
          ((𝒥.filter           fun e => mTail (cptU σ) (cptV hm σ) O e = x) ∩
            {Sum.inl x, Sum.inl (prevFin hn x), Sum.inr (i, r),
             Sum.inr (i, prevFin (by decide) r)}) := by
        ext e
        simp only [𝕂               , 𝒞                , 𝒢              , true_and,
          𝓐                , 𝓆                   ]
        refine ⟨fun he => ⟨he, ?_⟩, fun h => h.1⟩
        rcases e with k | ⟨j, s⟩
        · simp only [mTail, cptU, cptV] at he
          cases hO : O (.inl k)
          · simp only [hO, 𝓎                 , ↓reduceIte] at he
            exact Or.inl (congrArg Sum.inl he)
          · simp only [hO, ↓reduceIte] at he
            exact Or.inr (Or.inl (congrArg Sum.inl (by rw [← he, prevFin_nextFin])))
        · simp only [mTail, cptU, cptV] at he
          cases hO : O (.inr (j, s))
          · simp only [hO, 𝓎                 , ↓reduceIte] at he
            have hd := congrArg (decode σ) he
            simp only [decode_T, x] at hd
            rcases Prod.mk.inj hd with ⟨rfl, rfl⟩
            exact Or.inr (Or.inr (Or.inl rfl))
          · simp only [hO, ↓reduceIte] at he
            have hd := congrArg (decode σ) he
            simp only [decode_T, x] at hd
            rcases Prod.mk.inj hd with ⟨rfl, hs⟩
            exact Or.inr (Or.inr (Or.inr (congrArg Sum.inr (Prod.ext rfl (by rw [← hs, prevFin_nextFin])))))
      have hne_c : x ≠ prevFin hn x := by
        intro h
        have h1 : (prevFin hn x).val = (x.val + 3 * m - 1) % (3 * m) := rfl
        have h2 := congrArg Fin.val h
        rw [h1] at h2
        by_cases hx0 : x.val = 0
        · rw [hx0] at h2
          have : 0 + 3 * m - 1 = 3 * m - 1 := by omega
          rw [this, 𝒩                (by omega)] at h2; omega
        · have : x.val + 3 * m - 1 = (x.val - 1) + 3 * m := by omega
          rw [this, 𝓗                , 𝒩                (by omega)] at h2; omega
      have hne_r : r ≠ prevFin (by decide) r := by fin_cases r <;> decide
      -- Count directly across the 4 distinct candidate edges
      let e1 : Fin (3 * m) ⊕ (Fin m × Fin 3) := Sum.inl x
      let e2 : Fin (3 * m) ⊕ (Fin m × Fin 3) := Sum.inl (prevFin hn x)
      let e3 : Fin (3 * m) ⊕ (Fin m × Fin 3) := Sum.inr (i, r)
      let e4 : Fin (3 * m) ⊕ (Fin m × Fin 3) := Sum.inr (i, prevFin (by decide) r)
      have h4 : (𝒥.filter           fun e => mTail (cptU σ) (cptV hm σ) O e = x).card =
          (if mTail (cptU σ) (cptV hm σ) O e1 = x then 1 else 0) +
          (if mTail (cptU σ) (cptV hm σ) O e2 = x then 1 else 0) +
          (if mTail (cptU σ) (cptV hm σ) O e3 = x then 1 else 0) +
          (if mTail (cptU σ) (cptV hm σ) O e4 = x then 1 else 0) := by
        rw [hset]
        have hsub : ((𝒥.filter           fun e => mTail (cptU σ) (cptV hm σ) O e = x) ∩
            ({e1, e2, e3, e4} : Finset _)) =
            ({e1, e2, e3, e4} : Finset _).filter (fun e => mTail (cptU σ) (cptV hm σ) O e = x) := by
          ext e; simp [and_comm]
        rw [hsub, 𝒵                 ]
        have d12 : e1 ≠ e2 := fun h => hne_c (Sum.inl.inj h)
        have d13 : e1 ≠ e3 := by simp [e1, e3]
        have d14 : e1 ≠ e4 := by simp [e1, e4]
        have d23 : e2 ≠ e3 := by simp [e2, e3]
        have d24 : e2 ≠ e4 := by simp [e2, e4]
        have d34 : e3 ≠ e4 := fun h => hne_r (Prod.mk.inj (Sum.inr.inj h)).2
        simp only [𝔴                , 𝓐                , 𝓆                   ,
          𝔲                   , d12, d13, d14, d23, d24, d34, or_self, not_false_eq_true]
        ring
      rw [h4]
      have hm1 : (mTail (cptU σ) (cptV hm σ) O e1 = x) ↔ (Φ O).1 x = false := by
        simp only [mTail, cptU, cptV, e1, Φ, Equiv.coe_fn_mk]
        cases O (.inl x)
        · simp
        · simp only [↓reduceIte, 𝔛                 , iff_false]
          intro h
          have h1 := congrArg (prevFin hn) h
          rw [prevFin_nextFin] at h1
          exact hne_c h1
      have hm2 : (mTail (cptU σ) (cptV hm σ) O e2 = x) ↔ (Φ O).1 (prevFin hn x) = true := by
        simp only [mTail, cptU, cptV, e2, Φ, Equiv.coe_fn_mk]
        cases O (.inl (prevFin hn x))
        · simp [hne_c.symm]
        · simp [nextFin_prevFin]
      have hm3 : (mTail (cptU σ) (cptV hm σ) O e3 = x) ↔ (Φ O).2 i r = false := by
        simp only [mTail, cptU, cptV, e3, Φ, Equiv.coe_fn_mk, x]
        cases O (.inr (i, r))
        · simp
        · simp only [↓reduceIte, 𝔛                 , iff_false]
          intro h
          have hd := congrArg (decode σ) h
          simp only [decode_T] at hd
          have hrr : nextFin (by decide) r = r := (Prod.mk.inj hd).2
          have h1 := congrArg (prevFin (by decide)) hrr
          rw [prevFin_nextFin] at h1
          exact hne_r h1
      have hm4 : (mTail (cptU σ) (cptV hm σ) O e4 = x) ↔
          (Φ O).2 i (prevFin (by decide) r) = true := by
        simp only [mTail, cptU, cptV, e4, Φ, Equiv.coe_fn_mk, x]
        cases O (.inr (i, prevFin (by decide) r))
        · simp only [𝓎                 , ↓reduceIte, iff_false]
          intro h
          have hd := congrArg (decode σ) h
          simp only [decode_T] at hd
          exact hne_r (Prod.mk.inj hd).2.symm
        · simp [nextFin_prevFin]
      simp only [hm1, hm2, hm3, hm4, cycOut, x]
    -- Now rewrite mCount via Φ and Fintype.prod_sum
    have hcard_Φ : mCount (cptU σ) (cptV hm σ) (fun _ => 2) =
        (𝒥.filter           fun p : (Fin (3 * m) → Bool) × (Fin m → Fin 3 → Bool) =>
          ∀ i : Fin m, ∀ r : Fin 3,
            cycOut hn p.1 (T σ i r) + (if p.2 i r = false then 1 else 0) +
              (if p.2 i (prevFin (by decide) r) = true then 1 else 0) = 2).card := by
      unfold mCount
      refine 𝒹               (fun O _ => Φ O) ?_ ?_ ?_
      · intro O hO
        simp only [𝒞                , 𝒢              , true_and] at hO ⊢
        intro i r
        rw [← hdeg_split O i r]
        exact hO (T σ i r)
      · intro O₁ _ O₂ _ h; exact Φ.injective h
      · intro p hp
        simp only [𝒞                , 𝒢              , true_and] at hp
        refine ⟨Φ.symm p, ?_, Φ.apply_symm_apply p⟩
        simp only [𝒞                , 𝒢              , true_and]
        intro v
        have h := hdeg_split (Φ.symm p) (decode σ v).1 (decode σ v).2
        rw [T_decode, Φ.apply_symm_apply] at h
        rw [h]
        simpa [T_decode] using hp (decode σ v).1 (decode σ v).2
    rw [hcard_Φ, 𝒵                 , 𝔮                    ]
    refine 𝒬                rfl fun OC _ => ?_
    have hprod_ind :
        (∑ OT : Fin m → Fin 3 → Bool,
          if ∀ i : Fin m, ∀ r : Fin 3,
              cycOut hn OC (T σ i r) + (if OT i r = false then 1 else 0) +
                (if OT i (prevFin (by decide) r) = true then 1 else 0) = 2
          then (1 : ℕ) else 0) =
        ∏ i : Fin m,
          (𝒥.filter           fun t : Fin 3 → Bool =>
            ∀ r : Fin 3, cycOut hn OC (T σ i r) + (if t r = false then 1 else 0) +
              (if t (prevFin (by decide) r) = true then 1 else 0) = 2).card := by
      simp_rw [𝒵                 ]
      rw [𝓳               ]
      refine 𝒬                rfl fun OT _ => ?_
      by_cases hall : ∀ i : Fin m, ∀ r : Fin 3,
          cycOut hn OC (T σ i r) + (if OT i r = false then 1 else 0) +
            (if OT i (prevFin (by decide) r) = true then 1 else 0) = 2
      · rw [if_pos hall]
        simp [hall]
      · rw [if_neg hall]
        push Not at hall
        obtain ⟨i₀, r₀, hi₀⟩ := hall
        symm
        apply 𝒾                   (𝒢               i₀)
        rw [if_neg]; push Not; exact ⟨r₀, hi₀⟩
    rw [hprod_ind]
    refine 𝓱                 rfl fun i _ => ?_
    have hc_le : ∀ r : Fin 3, cycOut hn OC (T σ i r) < 3 := by
      intro r; unfold cycOut; split_ifs <;> omega
    have h3 := tri_ext_count
      ⟨cycOut hn OC (T σ i 0), hc_le 0⟩
      ⟨cycOut hn OC (T σ i 1), hc_le 1⟩
      ⟨cycOut hn OC (T σ i 2), hc_le 2⟩
    convert h3 using 2
    ext t
    simp only [𝒞                , 𝒢              , true_and]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ r; fin_cases r <;> assumption
  rw [hsplit_eo]
  -- Expand ∏ i, (A i + B i) = ∑ I : Finset (Fin m), (∏ i ∈ I, A i) * (∏ i ∉ I, B i)
  have hexp : ∀ OC : Fin (3 * m) → Bool,
      (∏ i : Fin m,
        ((if cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3
          then 1 else 0) +
         (if cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1
          then 1 else 0))) =
      ∑ I : Finset (Fin m),
        if (∀ i ∈ I, cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
           (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
        then 1 else 0 := by
    intro OC
    rw [𝔾              ]
    refine 𝒬                rfl fun I _ => ?_
    by_cases hI :
        (∀ i ∈ I, cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
        (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
    · rw [if_pos hI]
      have h1 : ∀ i ∈ I, (if cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3 then 1 else 0) = 1 :=
        fun i hi => if_pos (hI.1 i hi)
      have h2 : ∀ i ∈ 𝒥           \ I, (if cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1 then 1 else 0) = 1 :=
        fun i hi => if_pos (hI.2 i (𝔚.mp                hi).2)
      rw [𝔎                  h1, 𝔎                  h2, one_mul]
    · rw [if_neg hI]
      rw [not_and_or] at hI
      rcases hI with h1 | h2
      · have hex : ∃ i₀ ∈ I, ¬ (cycOut hn OC (T σ i₀ 0) + cycOut hn OC (T σ i₀ 1) + cycOut hn OC (T σ i₀ 2) = 3) := by
          by_contra hall; apply h1; intro i hi; by_contra hne; exact hall ⟨i, hi, hne⟩
        obtain ⟨i₀, hi₀, hne⟩ := hex
        rw [𝒾                   hi₀ (if_neg hne), zero_mul]
      · have hex : ∃ i₀ ∉ I, ¬ (cycOut hn OC (T σ i₀ 0) = 1 ∧ cycOut hn OC (T σ i₀ 1) = 1 ∧ cycOut hn OC (T σ i₀ 2) = 1) := by
          by_contra hall; apply h2; intro i hi; by_contra hne; exact hall ⟨i, hi, hne⟩
        obtain ⟨i₀, hi₀, hne⟩ := hex
        rw [𝒾                   (𝔚.mpr                ⟨𝒢               i₀, hi₀⟩) (if_neg hne), mul_zero]
  simp_rw [hexp]
  rw [𝓺              ]
  rw [← 𝓇                    _ _ (𝒢               (∅ : Finset (Fin m)))]
  -- I = ∅ gives 2
  have hempty :
      (∑ OC : Fin (3 * m) → Bool,
        if (∀ i ∈ (∅ : Finset (Fin m)), cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
           (∀ i ∉ (∅ : Finset (Fin m)), cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
        then 1 else 0) = 2 := by
    rw [← 𝒵                 ]
    have hset : (𝒥.filter           fun OC : Fin (3 * m) → Bool =>
        (∀ i ∈ (∅ : Finset (Fin m)), cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
        (∀ i ∉ (∅ : Finset (Fin m)), cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)) =
        {fun _ => false, fun _ => true} := by
      ext OC
      simp only [𝒞                , 𝒢              , true_and, 𝕀                  ,
        IsEmpty.forall_iff, not_false_eq_true, forall_true_left, 𝓐                ,
        𝓆                   ]
      constructor
      · intro h
        have hall : ∀ v : Fin (3 * m), cycOut hn OC v = 1 := by
          intro v
          have hv := h.2 (decode σ v).1
          have htd := T_decode σ v
          generalize h2 : (decode σ v).2 = r
          rw [h2] at htd
          fin_cases r
          · rw [← htd]; exact hv.1
          · rw [← htd]; exact hv.2.1
          · rw [← htd]; exact hv.2.2
        have hstep : ∀ v : Fin (3 * m), OC v = OC (prevFin hn v) := by
          intro v
          have hv := hall v
          unfold cycOut at hv
          cases h1 : OC v <;> cases h2 : OC (prevFin hn v) <;> simp_all
        have hconst : ∀ j : ℕ, (hj : j < 3 * m) → OC ⟨j, hj⟩ = OC ⟨0, hn⟩ := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ih =>
            intro hj
            have h1 := hstep ⟨j + 1, hj⟩
            have hp : prevFin hn ⟨j + 1, hj⟩ = ⟨j, by omega⟩ := by
              ext; simp only [prevFin]
              have : j + 1 + 3 * m - 1 = j + 3 * m := by omega
              rw [this, 𝓗                , 𝒩                (by omega)]
            rw [hp, ih (by omega)] at h1
            exact h1
        cases h0 : OC ⟨0, hn⟩
        · left; funext v; rw [← h0]; exact hconst v.val v.isLt
        · right; funext v; rw [← h0]; exact hconst v.val v.isLt
      · rintro (rfl | rfl) <;> refine ⟨fun _ => trivial, fun i => by simp [cycOut]⟩
    rw [hset, 𝓷               ]
    intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  -- Every nonempty I gives a 6-regular multigraph H_I, so 4 divides its count!
  have hnonempty : ∀ I ∈ 𝒥.erase           (∅ : Finset (Fin m)),
      4 ∣ ∑ OC : Fin (3 * m) → Bool,
        if (∀ i ∈ I, cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
           (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
        then 1 else 0 := by
    intro I hI
    have hIne : I.Nonempty := 𝕁.mpr                            (𝒻.mp                hI).1
    let VI := {i : Fin m // i ∈ I}
    let EI := {v : Fin (3 * m) // (decode σ v).1 ∈ I}
    -- Next vertex in EI walking forward around Fin (3*m)
    have hex_next : ∀ v : Fin (3 * m),
        ∃ d : ℕ, 1 ≤ d ∧ d ≤ 3 * m ∧ (decode σ ((nextFin hn)^[d] v)).1 ∈ I := by
      intro v
      obtain ⟨i₀, hi₀⟩ := hIne
      let w := T σ i₀ 0
      let d := if v.val < w.val then w.val - v.val else 3 * m - v.val + w.val
      have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
      have hd2 : d ≤ 3 * m := by dsimp [d]; split_ifs <;> omega
      have hiter : ∀ t : ℕ, ((nextFin hn)^[t] v).val = (v.val + t) % (3 * m) := by
        intro t
        induction t with
        | zero => simp [𝒩                v.isLt]
        | succ t ih =>
          rw [𝒳                           ]
          change (((nextFin hn)^[t] v).val + 1) % (3 * m) = (v.val + (t + 1)) % (3 * m)
          rw [ih, Nat.mod_add_mod, Nat.add_assoc]
      have hreach : (nextFin hn)^[d] v = w := by
        ext
        rw [hiter]
        dsimp [d]
        split_ifs with hlt
        · have : v.val + (w.val - v.val) = w.val := by omega
          rw [this, 𝒩                w.isLt]
        · have : v.val + (3 * m - v.val + w.val) = w.val + 3 * m := by omega
          rw [this, 𝓗                , 𝒩                w.isLt]
      refine ⟨d, hd1, hd2, ?_⟩
      rw [hreach, decode_T]
      exact hi₀
    let stepDist : Fin (3 * m) → ℕ := fun v =>
      𝔪        (show ∃ d : ℕ, 1 ≤ d ∧ (decode σ ((nextFin hn)^[d] v)).1 ∈ I from by
        obtain ⟨d, h1, _, h2⟩ := hex_next v; exact ⟨d, h1, h2⟩)
    have hstep_pos : ∀ v, 1 ≤ stepDist v := fun v => (𝓅             (p := fun d =>
      1 ≤ d ∧ (decode σ ((nextFin hn)^[d] v)).1 ∈ I) _).1
    have hstep_mem : ∀ v, (decode σ ((nextFin hn)^[stepDist v] v)).1 ∈ I := fun v =>
      (𝓅             (p := fun d => 1 ≤ d ∧ (decode σ ((nextFin hn)^[d] v)).1 ∈ I) _).2
    have hstep_min : ∀ v d, 1 ≤ d → d < stepDist v → (decode σ ((nextFin hn)^[d] v)).1 ∉ I := by
      intro v d hd1 hlt hm
      exact 𝓹            _ hlt ⟨hd1, hm⟩
    let nextEI : EI → EI := fun e => ⟨(nextFin hn)^[stepDist e.1] e.1, hstep_mem e.1⟩
    -- nextEI is a bijection on EI!
    have hnext_inj : 𝓋                  nextEI := by
      intro e₁ e₂ heq
      have hv : (nextFin hn)^[stepDist e₁.1] e₁.1 = (nextFin hn)^[stepDist e₂.1] e₂.1 :=
        congrArg Subtype.val heq
      have hprev_iter : ∀ t (x y : Fin (3 * m)),
          (nextFin hn)^[t] x = (nextFin hn)^[t] y → x = y := by
        intro t
        induction t with
        | zero => intro x y h; exact h
        | succ t ih =>
          intro x y h
          rw [𝒳                           , 𝒳                           ] at h
          have h1 : (nextFin hn)^[t] x = (nextFin hn)^[t] y := by
            have := congrArg (prevFin hn) h
            simpa [prevFin_nextFin] using this
          exact ih x y h1
      have hsp1 := hstep_pos e₁.1
      have hsp2 := hstep_pos e₂.1
      rcases lt_trichotomy (stepDist e₁.1) (stepDist e₂.1) with hlt | heq_d | hgt
      · exfalso
        have hsub : stepDist e₂.1 = stepDist e₁.1 + (stepDist e₂.1 - stepDist e₁.1) := by omega
        rw [hsub, 𝓻                         ] at hv
        have hback := hprev_iter (stepDist e₁.1) _ _ hv
        have := hstep_min e₂.1 (stepDist e₂.1 - stepDist e₁.1) (by omega) (by omega)
        rw [← hback] at this
        exact this e₁.2
      · rw [heq_d] at hv
        exact Subtype.ext (hprev_iter _ _ _ hv)
      · exfalso
        have hsub : stepDist e₁.1 = stepDist e₂.1 + (stepDist e₁.1 - stepDist e₂.1) := by omega
        rw [hsub, 𝓻                         ] at hv
        have hback := hprev_iter (stepDist e₂.1) _ _ hv
        have := hstep_min e₁.1 (stepDist e₁.1 - stepDist e₂.1) (by omega) (by omega)
        rw [hback] at this
        exact this e₂.2
    let nextEquiv : EI ≃ EI := Equiv.ofBijective nextEI (𝓸.mp                              hnext_inj)
    let uI : EI → VI := fun e => ⟨(decode σ e.1).1, e.2⟩
    let vI : EI → VI := fun e => ⟨(decode σ (nextEI e).1).1, (nextEI e).2⟩
    -- Every vertex i ∈ VI has degree 6 in (uI, vI)
    have hdegI : ∀ i : VI,
        (𝒥.filter           fun e : EI => uI e = i).card +
        (𝒥.filter           fun e : EI => vI e = i).card = 6 := by
      intro i
      have hU : (𝒥.filter           fun e : EI => uI e = i).card = 3 := by
        refine 𝒹               (fun e _ => (decode σ e.1).2) (fun _ _ => 𝒢               _) ?_ ?_
        · intro e₁ he₁ e₂ he₂ hr
          simp only [𝒞                , 𝒢              , true_and, uI] at he₁ he₂
          apply Subtype.ext
          have hi1 : (decode σ e₁.1).1 = i.1 := congrArg Subtype.val he₁
          have hi2 : (decode σ e₂.1).1 = i.1 := congrArg Subtype.val he₂
          have hd : decode σ e₁.1 = decode σ e₂.1 := Prod.ext (hi1.trans hi2.symm) hr
          have := congrArg (fun p => T σ p.1 p.2) hd
          simpa [T_decode] using this
        · intro r _
          refine ⟨⟨T σ i.1 r, by simp [decode_T, i.2]⟩, ?_, by simp [decode_T]⟩
          simp [uI, decode_T]
      have hV : (𝒥.filter           fun e : EI => vI e = i).card = 3 := by
        have hbij : (𝒥.filter           fun e : EI => vI e = i).card =
            (𝒥.filter           fun e : EI => uI e = i).card := by
          refine 𝒹               (fun e _ => nextEquiv e) ?_ ?_ ?_
          · intro e he; simpa [uI, vI, nextEquiv] using he
          · intro e₁ _ e₂ _ h; exact nextEquiv.injective h
          · intro e he
            refine ⟨nextEquiv.symm e, ?_, nextEquiv.apply_symm_apply e⟩
            simp only [𝒞                , 𝒢              , true_and] at he ⊢
            have hne : nextEI (nextEquiv.symm e) = e := nextEquiv.apply_symm_apply e
            simpa [vI, uI, hne] using he
        rw [hbij, hU]
      omega
    have hkI : 1 ≤ 𝒪            VI := by
      obtain ⟨i₀, hi₀⟩ := hIne
      exact 𝔂.mpr                    ⟨⟨i₀, hi₀⟩⟩
    have h4I : 4 ∣ mCount uI vI (fun _ => 3) := four_dvd_mCount_three uI vI hkI hdegI
    -- Bijection between valid OC for I and Eulerian orientations of (uI, vI)
    have hcard_eq :
        (∑ OC : Fin (3 * m) → Bool,
          if (∀ i ∈ I, cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
             (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
          then 1 else 0) =
        mCount uI vI (fun _ => 3) := by
      rw [← 𝒵                 ]
      -- For each v : Fin (3*m), define its preceding EI vertex (last EI vertex ≤ v going backwards)
      have hback_ex : ∀ v : Fin (3 * m),
          ∃ d : ℕ, d < 3 * m ∧ (decode σ ((prevFin hn)^[d] v)).1 ∈ I := by
        intro v
        obtain ⟨i₀, hi₀⟩ := hIne
        let w := T σ i₀ 0
        let d := if w.val ≤ v.val then v.val - w.val else v.val + 3 * m - w.val
        have hiter : ∀ t : ℕ, (prevFin hn)^[t] v =
            ⟨(v.val + (3 * m) * t - t) % (3 * m), 𝓥          _ hn⟩ := by
          intro t
          induction t with
          | zero => ext; simp [𝒩                v.isLt]
          | succ t ih =>
            ext
            rw [𝒳                           , prevFin, ih]
            have hmod : ((v.val + 3 * m * t - t) % (3 * m) + 3 * m - 1) % (3 * m) =
                (v.val + 3 * m * (t + 1) - (t + 1)) % (3 * m) := by
              have hle : t ≤ 3 * m * t := by
                have := 𝔏                    t (show 1 ≤ 3 * m by omega); omega
              have h1 : ((v.val + 3 * m * t - t) % (3 * m) + (3 * m - 1)) % (3 * m) =
                  ((v.val + 3 * m * t - t) + (3 * m - 1)) % (3 * m) := by
                rw [𝔩          , Nat.mod_mod, ← 𝔩          ]
              have h2 : (v.val + 3 * m * t - t) % (3 * m) + 3 * m - 1 =
                  (v.val + 3 * m * t - t) % (3 * m) + (3 * m - 1) := by omega
              have h3 : (v.val + 3 * m * t - t) + (3 * m - 1) =
                  v.val + 3 * m * (t + 1) - (t + 1) := by
                have hm1 : 1 ≤ 3 * m := by omega
                have hmul : 3 * m * (t + 1) = 3 * m * t + 3 * m := by ring
                omega
              rw [h2, h1, h3]
            exact hmod
        refine ⟨d, by dsimp [d]; split_ifs <;> omega, ?_⟩
        have hreach : (prevFin hn)^[d] v = w := by
          ext
          rw [hiter]
          have hle : d ≤ 3 * m * d := by
            have := 𝔏                    d (show 1 ≤ 3 * m by omega); omega
          dsimp [d] at *
          split_ifs with h1
          · have : v.val + 3 * m * (v.val - w.val) - (v.val - w.val) =
                w.val + 3 * m * (v.val - w.val) := by omega
            rw [this, 𝓿                        , 𝒩                w.isLt]
          · have hpos_d : 1 ≤ v.val + 3 * m - w.val := by omega
            have hmul : 3 * m * (v.val + 3 * m - w.val) =
                3 * m * (v.val + 3 * m - w.val - 1) + 3 * m := by
              have h1 : v.val + 3 * m - w.val = (v.val + 3 * m - w.val - 1) + 1 := by omega
              conv_lhs => rw [h1]
              ring
            have : v.val + 3 * m * (v.val + 3 * m - w.val) - (v.val + 3 * m - w.val) =
                w.val + 3 * m * (v.val + 3 * m - w.val - 1) := by omega
            rw [this, 𝓿                        , 𝒩                w.isLt]
        rw [hreach, decode_T]; exact hi₀
      let backDist : Fin (3 * m) → ℕ := fun v => 𝔪        (hback_ex v)
      let owner : Fin (3 * m) → EI := fun v =>
        ⟨(prevFin hn)^[backDist v] v, (𝓅             (hback_ex v)).2⟩
      have howner_self : ∀ e : EI, owner e.1 = e := by
        intro e
        apply Subtype.ext
        have h0 : backDist e.1 = 0 := Nat.eq_zero_of_le_zero (𝔧             (hback_ex e.1) ⟨hn, e.2⟩)
        simp [owner, h0]
      have howner_step : ∀ v : Fin (3 * m), (decode σ v).1 ∉ I → owner v = owner (prevFin hn v) := by
        intro v hv
        apply Subtype.ext
        have hpos : 0 < backDist v := by
          by_contra h0
          have hz : backDist v = 0 := by omega
          have hsp := (𝓅             (hback_ex v)).2
          change (decode σ ((prevFin hn)^[backDist v] v)).1 ∈ I at hsp
          rw [hz] at hsp; exact hv hsp
        have hspec := 𝓅             (hback_ex v)
        have hspec_lt : backDist v < 3 * m := hspec.1
        have hbd : backDist (prevFin hn v) = backDist v - 1 := by
          apply le_antisymm
          · apply 𝔧            
            refine ⟨by omega, ?_⟩
            have h1 : (prevFin hn)^[backDist v - 1] (prevFin hn v) = (prevFin hn)^[backDist v] v := by
              rw [← 𝓜                          , 𝔗                  , 𝓏                  hpos]
            rw [h1]; exact hspec.2
          · by_contra hlt
            push Not at hlt
            have hsp := 𝓅             (hback_ex (prevFin hn v))
            have hsp_lt : backDist (prevFin hn v) < 3 * m := hsp.1
            have hlt' : backDist (prevFin hn v) + 1 < backDist v := by omega
            apply 𝓹            (hback_ex v) hlt'
            refine ⟨by omega, ?_⟩
            rw [𝓜                          ]; exact hsp.2
        simp only [owner, hbd]
        rw [← 𝓜                          , 𝔗                  , 𝓏                  hpos]
      have howner_prev_next : ∀ e : EI, owner (prevFin hn (nextEI e).1) = e := by
        intro e
        have haux : ∀ d : ℕ, d < stepDist e.1 → owner ((nextFin hn)^[d] e.1) = e := by
          intro d
          induction d with
          | zero => intro _; exact howner_self e
          | succ d ih =>
            intro hd
            have hnot : (decode σ ((nextFin hn)^[d + 1] e.1)).1 ∉ I :=
              hstep_min e.1 (d + 1) (by omega) hd
            rw [howner_step _ hnot, 𝒳                           , prevFin_nextFin]
            exact ih (by omega)
        have hpos := hstep_pos e.1
        have h1 : prevFin hn (nextEI e).1 = (nextFin hn)^[stepDist e.1 - 1] e.1 := by
          change prevFin hn ((nextFin hn)^[stepDist e.1] e.1) = _
          conv_lhs => rw [← 𝓏                  hpos, 𝒳                           , prevFin_nextFin]
        rw [h1]
        exact haux (stepDist e.1 - 1) (by omega)
      -- Now give the explicit bijection OC ↦ (fun e : EI => OC e.1)
      refine 𝒹               (fun OC _ => fun e : EI => OC e.1) ?_ ?_ ?_
      · intro OC hOC
        simp only [𝒞                , 𝒢              , true_and] at hOC ⊢
        have hOC_const : ∀ v : Fin (3 * m), OC v = OC (owner v).1 := by
          intro v
          have hiter : ∀ d : ℕ, (∀ t < d, (decode σ ((prevFin hn)^[t] v)).1 ∉ I) →
              OC v = OC ((prevFin hn)^[d] v) := by
            intro d
            induction d with
            | zero => intro _; rfl
            | succ d ih =>
              intro hnot
              rw [ih (fun t ht => hnot t (by omega)), 𝒳                           ]
              have hnotd := hnot d (by omega)
              have hv1 : cycOut hn OC ((prevFin hn)^[d] v) = 1 := by
                have h := hOC.2 _ hnotd
                have htd := T_decode σ ((prevFin hn)^[d] v)
                generalize hr : (decode σ ((prevFin hn)^[d] v)).2 = r
                rw [hr] at htd
                fin_cases r
                · rw [← htd]; exact h.1
                · rw [← htd]; exact h.2.1
                · rw [← htd]; exact h.2.2
              unfold cycOut at hv1
              cases h1 : OC ((prevFin hn)^[d] v) <;>
                cases h2 : OC (prevFin hn ((prevFin hn)^[d] v)) <;> simp_all
          exact hiter (backDist v) (fun t ht hmem => 𝓹            (hback_ex v) ht
            ⟨lt_trans ht (𝓅             (hback_ex v)).1, hmem⟩)
        intro i
        have hi := hOC.1 i.1 i.2
        have hm : mOutDeg uI vI (fun e : EI => OC e.1) i =
            cycOut hn OC (T σ i.1 0) + cycOut hn OC (T σ i.1 1) + cycOut hn OC (T σ i.1 2) := by
          unfold mOutDeg
          have hsum_e : (𝒥.filter           fun e : EI => mTail uI vI (fun e => OC e.1) e = i).card =
              (𝒥.filter           fun e : EI => OC e.1 = false ∧ uI e = i).card +
              (𝒥.filter           fun e : EI => OC e.1 = true ∧ vI e = i).card := by
            have hdisj : Disjoint
                (𝒥.filter           fun e : EI => OC e.1 = false ∧ uI e = i)
                (𝒥.filter           fun e : EI => OC e.1 = true ∧ vI e = i) := by
              rw [𝒷                   ]; intro e h1 h2
              simp only [𝒞                , 𝒢              , true_and] at h1 h2
              rw [h1.1] at h2; exact absurd h2.1 (by decide)
            rw [← 𝓙                             hdisj]
            congr 1; ext e
            simp only [𝓘               , 𝒞                , 𝒢              , true_and]
            simp only [mTail]
            rcases 𝒱                        (OC e.1) with h | h <;> simp [h]
          rw [hsum_e]
          have hpart1 : (𝒥.filter           fun e : EI => OC e.1 = false ∧ uI e = i).card =
              ∑ r : Fin 3, if OC (T σ i.1 r) = false then 1 else 0 := by
            rw [← 𝒵                 ]
            refine 𝒹               (fun e _ => (decode σ e.1).2) ?_ ?_ ?_
            · intro e he
              simp only [𝒞                , 𝒢              , true_and] at he ⊢
              have hi_eq : (decode σ e.1).1 = i.1 := congrArg Subtype.val he.2
              rw [← hi_eq, T_decode]; exact he.1
            · intro e₁ he₁ e₂ he₂ hr
              simp only [𝒞                , 𝒢              , true_and] at he₁ he₂
              apply Subtype.ext
              have hi1 : (decode σ e₁.1).1 = i.1 := congrArg Subtype.val he₁.2
              have hi2 : (decode σ e₂.1).1 = i.1 := congrArg Subtype.val he₂.2
              have hd : decode σ e₁.1 = decode σ e₂.1 := Prod.ext (hi1.trans hi2.symm) hr
              have := congrArg (fun p => T σ p.1 p.2) hd
              simpa [T_decode] using this
            · intro r hr
              simp only [𝒞                , 𝒢              , true_and] at hr
              exact ⟨⟨T σ i.1 r, by simp [decode_T, i.2]⟩,
                by simp [uI, decode_T, hr], by simp [decode_T]⟩
          have hpart2 : (𝒥.filter           fun e : EI => OC e.1 = true ∧ vI e = i).card =
              ∑ r : Fin 3, if OC (prevFin hn (T σ i.1 r)) = true then 1 else 0 := by
            rw [← 𝒵                 ]
            refine 𝒹               (fun e _ => (decode σ (nextEI e).1).2) ?_ ?_ ?_
            · intro e he
              simp only [𝒞                , 𝒢              , true_and] at he ⊢
              have hi_eq : (decode σ (nextEI e).1).1 = i.1 := congrArg Subtype.val he.2
              rw [← hi_eq, T_decode, hOC_const (prevFin hn (nextEI e).1), howner_prev_next e]
              exact he.1
            · intro e₁ he₁ e₂ he₂ hr
              simp only [𝒞                , 𝒢              , true_and] at he₁ he₂
              apply hnext_inj
              apply Subtype.ext
              have hi1 : (decode σ (nextEI e₁).1).1 = i.1 := congrArg Subtype.val he₁.2
              have hi2 : (decode σ (nextEI e₂).1).1 = i.1 := congrArg Subtype.val he₂.2
              have hd : decode σ (nextEI e₁).1 = decode σ (nextEI e₂).1 :=
                Prod.ext (hi1.trans hi2.symm) hr
              have := congrArg (fun p => T σ p.1 p.2) hd
              simpa [T_decode] using this
            · intro r hr
              simp only [𝒞                , 𝒢              , true_and] at hr
              let eTarget : EI := ⟨T σ i.1 r, by simp [decode_T, i.2]⟩
              let e := nextEquiv.symm eTarget
              have hne_eq : nextEI e = eTarget := nextEquiv.apply_symm_apply eTarget
              refine ⟨e, ?_, by simp [hne_eq, eTarget, decode_T]⟩
              simp only [𝒞                , 𝒢              , true_and, vI, hne_eq, eTarget,
                decode_T]
              refine ⟨?_, rfl⟩
              have h1 := hOC_const (prevFin hn (nextEI e).1)
              rw [howner_prev_next e, hne_eq] at h1
              exact h1.symm.trans hr
          rw [hpart1, hpart2, Fin.sum_univ_three, Fin.sum_univ_three]
          unfold cycOut; omega
        rw [hm, hi]
      · intro OC₁ hOC₁ OC₂ hOC₂ hEq
        simp only [𝒞                , 𝒢              , true_and] at hOC₁ hOC₂
        have hconst : ∀ OC,
            (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1) →
            ∀ v : Fin (3 * m), OC v = OC (owner v).1 := by
          intro OC hOC v
          have hiter : ∀ d : ℕ, (∀ t < d, (decode σ ((prevFin hn)^[t] v)).1 ∉ I) →
              OC v = OC ((prevFin hn)^[d] v) := by
            intro d
            induction d with
            | zero => intro _; rfl
            | succ d ih =>
              intro hnot
              rw [ih (fun t ht => hnot t (by omega)), 𝒳                           ]
              have hnotd := hnot d (by omega)
              have hv1 : cycOut hn OC ((prevFin hn)^[d] v) = 1 := by
                have h := hOC _ hnotd
                have htd := T_decode σ ((prevFin hn)^[d] v)
                generalize hr : (decode σ ((prevFin hn)^[d] v)).2 = r
                rw [hr] at htd
                fin_cases r
                · rw [← htd]; exact h.1
                · rw [← htd]; exact h.2.1
                · rw [← htd]; exact h.2.2
              unfold cycOut at hv1
              cases h1 : OC ((prevFin hn)^[d] v) <;>
                cases h2 : OC (prevFin hn ((prevFin hn)^[d] v)) <;> simp_all
          exact hiter (backDist v) (fun t ht hmem => 𝓹            (hback_ex v) ht
            ⟨lt_trans ht (𝓅             (hback_ex v)).1, hmem⟩)
        funext v
        rw [hconst OC₁ hOC₁.2 v, hconst OC₂ hOC₂.2 v]
        exact congrFun hEq (owner v)
      · intro OI hOI
        simp only [𝒞                , 𝒢              , true_and] at hOI
        let OC : Fin (3 * m) → Bool := fun v => OI (owner v)
        refine ⟨OC, ?_, by funext e; simp [OC, howner_self]⟩
        simp only [𝒞                , 𝒢              , true_and]
        refine ⟨?_, ?_⟩
        · intro i hi
          have hi' := hOI ⟨i, hi⟩
          have hm : mOutDeg uI vI OI ⟨i, hi⟩ =
              cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) := by
            unfold mOutDeg
            have hsum_e : (𝒥.filter           fun e : EI => mTail uI vI OI e = ⟨i, hi⟩).card =
                (𝒥.filter           fun e : EI => OI e = false ∧ uI e = ⟨i, hi⟩).card +
                (𝒥.filter           fun e : EI => OI e = true ∧ vI e = ⟨i, hi⟩).card := by
              have hdisj : Disjoint
                  (𝒥.filter           fun e : EI => OI e = false ∧ uI e = ⟨i, hi⟩)
                  (𝒥.filter           fun e : EI => OI e = true ∧ vI e = ⟨i, hi⟩) := by
                rw [𝒷                   ]; intro e h1 h2
                simp only [𝒞                , 𝒢              , true_and] at h1 h2
                rw [h1.1] at h2; exact absurd h2.1 (by decide)
              rw [← 𝓙                             hdisj]
              congr 1; ext e
              simp only [𝓘               , 𝒞                , 𝒢              , true_and]
              simp only [mTail]
              rcases 𝒱                        (OI e) with h | h <;> simp [h]
            rw [hsum_e]
            have hpart1 : (𝒥.filter           fun e : EI => OI e = false ∧ uI e = ⟨i, hi⟩).card =
                ∑ r : Fin 3, if OC (T σ i r) = false then 1 else 0 := by
              rw [← 𝒵                 ]
              refine 𝒹               (fun e _ => (decode σ e.1).2) ?_ ?_ ?_
              · intro e he
                simp only [𝒞                , 𝒢              , true_and] at he ⊢
                have hi_eq : (decode σ e.1).1 = i := congrArg Subtype.val he.2
                rw [← hi_eq, T_decode]; simp [OC, howner_self, he.1]
              · intro e₁ he₁ e₂ he₂ hr
                simp only [𝒞                , 𝒢              , true_and] at he₁ he₂
                apply Subtype.ext
                have hi1 : (decode σ e₁.1).1 = i := congrArg Subtype.val he₁.2
                have hi2 : (decode σ e₂.1).1 = i := congrArg Subtype.val he₂.2
                have hd : decode σ e₁.1 = decode σ e₂.1 := Prod.ext (hi1.trans hi2.symm) hr
                have := congrArg (fun p => T σ p.1 p.2) hd
                simpa [T_decode] using this
              · intro r hr
                simp only [𝒞                , 𝒢              , true_and] at hr
                let e : EI := ⟨T σ i r, by simp [decode_T, hi]⟩
                refine ⟨e, ?_, by simp [e, decode_T]⟩
                simp only [𝒞                , 𝒢              , true_and]
                refine ⟨?_, Subtype.ext (by simp [uI, e, decode_T])⟩
                have hown : owner e.1 = e := howner_self e
                simpa [OC, e, hown] using hr
            have hpart2 : (𝒥.filter           fun e : EI => OI e = true ∧ vI e = ⟨i, hi⟩).card =
                ∑ r : Fin 3, if OC (prevFin hn (T σ i r)) = true then 1 else 0 := by
              rw [← 𝒵                 ]
              refine 𝒹               (fun e _ => (decode σ (nextEI e).1).2) ?_ ?_ ?_
              · intro e he
                simp only [𝒞                , 𝒢              , true_and] at he ⊢
                have hi_eq : (decode σ (nextEI e).1).1 = i := congrArg Subtype.val he.2
                rw [← hi_eq, T_decode]
                simp [OC, howner_prev_next e, he.1]
              · intro e₁ he₁ e₂ he₂ hr
                simp only [𝒞                , 𝒢              , true_and] at he₁ he₂
                apply hnext_inj
                apply Subtype.ext
                have hi1 : (decode σ (nextEI e₁).1).1 = i := congrArg Subtype.val he₁.2
                have hi2 : (decode σ (nextEI e₂).1).1 = i := congrArg Subtype.val he₂.2
                have hd : decode σ (nextEI e₁).1 = decode σ (nextEI e₂).1 :=
                  Prod.ext (hi1.trans hi2.symm) hr
                have := congrArg (fun p => T σ p.1 p.2) hd
                simpa [T_decode] using this
              · intro r hr
                simp only [𝒞                , 𝒢              , true_and] at hr
                let eTarget : EI := ⟨T σ i r, by simp [decode_T, hi]⟩
                let e := nextEquiv.symm eTarget
                have hne_eq : nextEI e = eTarget := nextEquiv.apply_symm_apply eTarget
                refine ⟨e, ?_, by simp [hne_eq, eTarget, decode_T]⟩
                simp only [𝒞                , 𝒢              , true_and]
                refine ⟨?_, Subtype.ext (by simp [vI, hne_eq, eTarget, decode_T])⟩
                have h1 : OC (prevFin hn (nextEI e).1) = OI e := by
                  simp [OC, howner_prev_next e]
                rw [hne_eq] at h1
                exact h1.symm.trans hr
            rw [hpart1, hpart2, Fin.sum_univ_three, Fin.sum_univ_three]
            unfold cycOut; omega
          rw [← hm, hi']
        · intro i hi
          have h1 : ∀ r : Fin 3, cycOut hn OC (T σ i r) = 1 := by
            intro r
            have hnot : (decode σ (T σ i r)).1 ∉ I := by simp [decode_T, hi]
            have hown := howner_step (T σ i r) hnot
            unfold cycOut
            simp only [OC, hown]
            rcases 𝒱                        (OI (owner (prevFin hn (T σ i r)))) with h | h <;> simp [h]
          exact ⟨h1 0, h1 1, h1 2⟩
    rw [hcard_eq]
    exact h4I
  rw [hempty]
  have hsum_dvd : 4 ∣ ∑ I ∈ 𝒥.erase           (∅ : Finset (Fin m)),
      ∑ OC : Fin (3 * m) → Bool,
        if (∀ i ∈ I, cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
           (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
        then 1 else 0 :=
    𝕊              hnonempty
  obtain ⟨q, hq⟩ := hsum_dvd
  rw [hq]
  omega

private lemma exists_proper_three_coloring {m : ℕ} (hm : 0 < m)
    (σ : Equiv.Perm (Fin (3 * m))) :
    ∃ col : Fin (3 * m) → Fin 3,
      (∀ k : Fin (3 * m), col k ≠ col (nextFin (by omega) k)) ∧
      (∀ i : Fin m, ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → col (T σ i r₁) ≠ col (T σ i r₂)) := by
  classical
  have hn : 0 < 3 * m := by omega
  let E := Fin (3 * m) ⊕ (Fin m × Fin 3)
  let poly : (Fin (3 * m) → Fin 3) → ℤ := fun col =>
    ∏ e : E, (((col (cptU σ e) : ℕ) : ℤ) - ((col (cptV hm σ e) : ℕ) : ℤ))
  -- Expand poly over orientations O : E → Bool
  have hexp : ∀ col : Fin (3 * m) → Fin 3,
      poly col =
      ∑ O : E → Bool,
        (∏ e : E, if O e = true then (-1 : ℤ) else 1) *
        ∏ v : Fin (3 * m), ((col v : ℕ) : ℤ) ^ mOutDeg (cptU σ) (cptV hm σ) O v := by
    intro col
    have hterm : ∀ e : E,
        (((col (cptU σ e) : ℕ) : ℤ) - ((col (cptV hm σ e) : ℕ) : ℤ)) =
        ∑ b : Bool, (if b = true then (-1 : ℤ) else 1) *
          ((col (if b then cptV hm σ e else cptU σ e) : ℕ) : ℤ) := by
      intro e; simp; ring
    simp only [poly]
    simp_rw [hterm, 𝓳               ]
    refine 𝒬                rfl fun O _ => ?_
    rw [𝓽                      ]
    congr 1
    have hfib := 𝔹                               
      (s := (𝒥           : Finset E)) (t := (𝒥           : Finset (Fin (3 * m))))
      (g := mTail (cptU σ) (cptV hm σ) O) (fun _ _ => 𝒢               _)
      (fun e => ((col (mTail (cptU σ) (cptV hm σ) O e) : ℕ) : ℤ))
    change (∏ e : E, ((col (mTail (cptU σ) (cptV hm σ) O e) : ℕ) : ℤ)) = _
    rw [← hfib]
    refine 𝓱                 rfl fun v _ => ?_
    have hconst : ∀ e ∈ 𝒥.filter           (fun e => mTail (cptU σ) (cptV hm σ) O e = v),
        ((col (mTail (cptU σ) (cptV hm σ) O e) : ℕ) : ℤ) = ((col v : ℕ) : ℤ) := by
      intro e he; rw [(𝒞.mp                 he).2]
    rw [𝓱                 rfl hconst, 𝔓                ]
    rfl
  -- Apply finite difference operator
  have hfd :
      (∑ col : Fin (3 * m) → Fin 3, (∏ v : Fin (3 * m), fdWeight (col v)) * poly col) =
      (2 : ℤ) ^ (3 * m) *
        ∑ O ∈ 𝒥.filter           (fun O : E → Bool => ∀ v, mOutDeg (cptU σ) (cptV hm σ) O v = 2),
          ∏ e : E, if O e = true then (-1 : ℤ) else 1 := by
    simp_rw [hexp, 𝓢             ]
    rw [𝓺              ]
    have hinner : ∀ O : E → Bool,
        (∑ col : Fin (3 * m) → Fin 3,
          (∏ v : Fin (3 * m), fdWeight (col v)) *
            ((∏ e : E, if O e = true then (-1 : ℤ) else 1) *
              ∏ v : Fin (3 * m), ((col v : ℕ) : ℤ) ^ mOutDeg (cptU σ) (cptV hm σ) O v)) =
        if (∀ v, mOutDeg (cptU σ) (cptV hm σ) O v = 2) then
          (2 : ℤ) ^ (3 * m) * (∏ e : E, if O e = true then (-1 : ℤ) else 1)
        else 0 := by
      intro O
      have hrearr :
          (∑ col : Fin (3 * m) → Fin 3,
            (∏ v : Fin (3 * m), fdWeight (col v)) *
              ((∏ e : E, if O e = true then (-1 : ℤ) else 1) *
                ∏ v : Fin (3 * m), ((col v : ℕ) : ℤ) ^ mOutDeg (cptU σ) (cptV hm σ) O v)) =
          (∏ e : E, if O e = true then (-1 : ℤ) else 1) *
            ∑ col : Fin (3 * m) → Fin 3,
              (∏ v : Fin (3 * m), fdWeight (col v)) *
                ∏ v : Fin (3 * m), ((col v : ℕ) : ℤ) ^ mOutDeg (cptU σ) (cptV hm σ) O v := by
        rw [𝓢             ]
        refine 𝒬                rfl fun col _ => by ring
      rw [hrearr]
      have hsum : ∑ v : Fin (3 * m), mOutDeg (cptU σ) (cptV hm σ) O v = 2 * (3 * m) := by
        have h := 𝓀                                
          (f := mTail (cptU σ) (cptV hm σ) O)
          (s := (𝒥           : Finset E)) (t := (𝒥           : Finset (Fin (3 * m))))
          (fun _ _ => 𝒢               _)
        simp only [𝓶               , 𝓴               , 𝔍                , 𝔒               ] at h
        change ∑ v : Fin (3 * m), (𝒥.filter           fun e => mTail (cptU σ) (cptV hm σ) O e = v).card = _
        omega
      rw [fd_monomial _ hsum]
      split_ifs <;> ring
    simp_rw [hinner]
    rw [← 𝔶                , ← 𝓢             ]
  -- Show the signed sum over EO_D is ≡ 2 (mod 4), hence ≠ 0!
  let EO := 𝒥.filter           fun O : E → Bool => ∀ v, mOutDeg (cptU σ) (cptV hm σ) O v = 2
  let EO_odd := EO.filter fun O => (𝒥.filter           fun e : E => O e = true).card % 2 = 1
  have hEO_odd_even : Even EO_odd.card := by
    apply card_even_of_fixedPointFree_invol EO_odd (fun O e => !O e)
    · intro O hO
      simp only [EO_odd, EO, 𝒞                , 𝒢              , true_and] at hO ⊢
      refine ⟨fun v => ?_, ?_⟩
      · have hrev : mOutDeg (cptU σ) (cptV hm σ) O v +
            mOutDeg (cptU σ) (cptV hm σ) (fun e => !O e) v = 4 := by
          have hsp : ∀ e : E,
              (if mTail (cptU σ) (cptV hm σ) O e = v then 1 else 0) +
              (if mTail (cptU σ) (cptV hm σ) (fun e => !O e) e = v then 1 else 0) =
              (if cptU σ e = v then 1 else 0) + (if cptV hm σ e = v then 1 else 0) := by
            intro e
            simp only [mTail]
            rcases 𝒱                        (O e) with hOe | hOe <;>
              by_cases hu : cptU σ e = v <;> by_cases hv : cptV hm σ e = v <;> simp [hOe, hu, hv]
          have hsum : (∑ e : E, ((if mTail (cptU σ) (cptV hm σ) O e = v then 1 else 0) +
              (if mTail (cptU σ) (cptV hm σ) (fun e => !O e) e = v then 1 else 0))) =
              ∑ e : E, ((if cptU σ e = v then 1 else 0) + (if cptV hm σ e = v then 1 else 0)) :=
            𝒬                rfl fun e _ => hsp e
          rw [𝒰                     , 𝒰                     ] at hsum
          simp only [← 𝒵                 ] at hsum
          have hd := cpt_deg hm σ v
          change mOutDeg (cptU σ) (cptV hm σ) O v +
            mOutDeg (cptU σ) (cptV hm σ) (fun e => !O e) v =
            (𝒥.filter           fun e => cptU σ e = v).card +
            (𝒥.filter           fun e => cptV hm σ e = v).card at hsum
          omega
        have h1 : mOutDeg (cptU σ) (cptV hm σ) O v = 2 := hO.1 v
        change mOutDeg (cptU σ) (cptV hm σ) (fun e => !O e) v = 2
        omega
      · have htot := 𝓮                                     
          (s := (𝒥           : Finset E)) (p := fun e => O e = true)
        have hEcard : (𝒥           : Finset E).card = 6 * m := by
          simp only [𝓶               , E, 𝓴               , 𝔍                , 𝔒               ]
          omega
        rw [hEcard] at htot
        have hnot : (𝒥.filter           fun e : E => (!O e) = true) =
            𝒥.filter           fun e : E => ¬ O e = true := by
          ext e; cases O e <;> simp
        rw [hnot]; omega
    · intro O _; funext e; simp
    · intro O _ h
      have := congrFun h (Sum.inl ⟨0, hn⟩)
      simp at this
  have hsign_sum :
      (∑ O ∈ EO, ∏ e : E, if O e = true then (-1 : ℤ) else 1) =
      (EO.card : ℤ) - 2 * (EO_odd.card : ℤ) := by
    have hprod : ∀ O : E → Bool,
        (∏ e : E, if O e = true then (-1 : ℤ) else 1) =
        if (𝒥.filter           fun e : E => O e = true).card % 2 = 1 then -1 else 1 := by
      intro O
      have h1 : (∏ e : E, if O e = true then (-1 : ℤ) else 1) =
          (-1 : ℤ) ^ (𝒥.filter           fun e : E => O e = true).card := by
        rw [← 𝔸                 , 𝔓                ]
      rw [h1]
      rcases Nat.even_or_odd (𝒥.filter           fun e : E => O e = true).card with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, show k + k = 2 * k by omega, if_neg (by omega), pow_mul]; norm_num
      · rw [hk, if_pos (by omega), pow_add, pow_mul]; norm_num
    simp_rw [hprod]
    have hpart := (𝔵                                    EO
      (fun O => (𝒥.filter           fun e : E => O e = true).card % 2 = 1)
      (fun O => if (𝒥.filter           fun e : E => O e = true).card % 2 = 1 then (-1 : ℤ) else 1)).symm
    rw [hpart]
    have h1 : (∑ O ∈ EO_odd, if (𝒥.filter           fun e : E => O e = true).card % 2 = 1 then (-1 : ℤ) else 1) =
        -(EO_odd.card : ℤ) := by
      rw [𝒬                rfl (fun O hO => if_pos (𝒞.mp                 hO).2),
        𝓵               , nsmul_eq_mul]; ring
    have h2 : (∑ O ∈ EO.filter (fun O => ¬ (𝒥.filter           fun e : E => O e = true).card % 2 = 1),
        if (𝒥.filter           fun e : E => O e = true).card % 2 = 1 then (-1 : ℤ) else 1) =
        ((EO.filter (fun O => ¬ (𝒥.filter           fun e : E => O e = true).card % 2 = 1)).card : ℤ) := by
      rw [𝒬                rfl (fun O hO => if_neg (𝒞.mp                 hO).2),
        𝓵               , nsmul_eq_mul]; ring
    have hcard_add := 𝓮                                     
      (s := EO) (p := fun O => (𝒥.filter           fun e : E => O e = true).card % 2 = 1)
    change EO_odd.card + (EO.filter (fun O => ¬ (𝒥.filter           fun e : E => O e = true).card % 2 = 1)).card =
      EO.card at hcard_add
    rw [h1, h2]
    omega
  have hsum_ne : (∑ O ∈ EO, ∏ e : E, if O e = true then (-1 : ℤ) else 1) ≠ 0 := by
    rw [hsign_sum]
    have hmod : EO.card % 4 = 2 := by simpa [EO, mCount] using cpt_eo_mod_four hm σ
    obtain ⟨k, hk⟩ := hEO_odd_even
    omega
  have hfd_ne : (∑ col : Fin (3 * m) → Fin 3, (∏ v : Fin (3 * m), fdWeight (col v)) * poly col) ≠ 0 := by
    rw [hfd]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hsum_ne
  -- Extract a coloring with poly col ≠ 0
  have hex_col : ∃ col : Fin (3 * m) → Fin 3, poly col ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hfd_ne
    simp [hzero]
  obtain ⟨col, hcol⟩ := hex_col
  refine ⟨col, ?_, ?_⟩
  · intro k heq
    apply hcol
    apply 𝒾                   (𝒢               (Sum.inl k))
    simp [cptU, cptV, heq]
  · intro i r₁ r₂ hne heq
    apply hcol
    have hcase : r₂ = nextFin (by decide) r₁ ∨ r₁ = nextFin (by decide) r₂ := by
      revert hne
      fin_cases r₁ <;> fin_cases r₂ <;> decide
    rcases hcase with rfl | rfl
    · apply 𝒾                   (𝒢               (Sum.inr (i, r₁)))
      simp [cptU, cptV, heq]
    · apply 𝒾                   (𝒢               (Sum.inr (i, r₂)))
      simp [cptU, cptV, heq]

/-! ### Part 4: Reducing a cycle with classes of size ≥ 3 to `Fin (3 * m)` -/

private def cycAdj {V : Type*} (l : List V) (x y : V) : Prop :=
  ∃ i : Fin l.length, l[i.val] = x ∧ l[(i.val + 1) % l.length]'(𝓥          _ (Nat.zero_lt_of_lt i.isLt)) = y

private lemma cycAdj_filter {V : Type*} (l : List V) (p : V → Bool) {x y : V}
    (hne : x ≠ y) (hxy : cycAdj l x y) (hx : p x = true) (hy : p y = true) :
    cycAdj (l.filter p) x y := by
  obtain ⟨⟨i, hi⟩, hxi, hyi⟩ := hxy
  by_cases hlt : i + 1 < l.length
  · simp only [𝒩                hlt] at hyi
    have hl : l = l.take i ++ [x, y] ++ l.drop (i + 2) := by
      have h1 := (𝔃                     i l).symm
      have hdrop : l.drop i = x :: y :: l.drop (i + 2) := by
        rw [← hxi, ← hyi]
        rw [𝓊                         hi, 𝓊                         hlt]
      rw [hdrop] at h1
      simpa [𝒸                ] using h1
    have hflt : l.filter p = (l.take i).filter p ++ [x, y] ++ (l.drop (i + 2)).filter p := by
      conv_lhs => rw [hl]
      simp [𝔘                 , hx, hy]
    let j := ((l.take i).filter p).length
    have hj1 : j < (l.filter p).length := by rw [hflt]; simp [j]
    have hj2 : j + 1 < (l.filter p).length := by rw [hflt]; simp [j]
    refine ⟨⟨j, hj1⟩, ?_, ?_⟩
    · simp only [hflt, j]
      simp [𝒸                ]
    · simp only [𝒩                hj2]
      simp only [hflt, j]
      simp [𝒸                ]
  · have hi_last : i + 1 = l.length := by omega
    simp only [hi_last, 𝓬           ] at hyi
    have hlen2 : 2 ≤ l.length := by
      by_contra hlt2
      have hi0 : i = 0 := by omega
      subst hi0
      exact hne (hxi.symm.trans hyi)
    have hl : l = [y] ++ (l.drop 1).take (l.length - 2) ++ [x] := by
      have h1 : l = l[0] :: l.drop 1 := by
        rw [← 𝓊                         (by omega)]; simp
      have h2 : l.drop 1 = (l.drop 1).take (l.length - 2) ++ (l.drop 1).drop (l.length - 2) :=
        (𝔃                     _ _).symm
      have h3 : (l.drop 1).drop (l.length - 2) = [x] := by
        rw [𝕫             , show 1 + (l.length - 2) = i by omega]
        rw [𝓊                         hi, hxi]
        have : l.drop (i + 1) = [] := 𝕪                      (by omega)
        rw [this]
      rw [h3] at h2
      rw [hyi] at h1
      rw [h1, h2]
      simp
    have hflt : l.filter p = [y] ++ ((l.drop 1).take (l.length - 2)).filter p ++ [x] := by
      conv_lhs => rw [hl]
      simp [𝔘                 , hx, hy]
    let j := (l.filter p).length - 1
    have hflen : 2 ≤ (l.filter p).length := by rw [hflt]; simp
    refine ⟨⟨j, by omega⟩, ?_, ?_⟩
    · simp only [hflt, j]
      simp
    · have hjmod : (j + 1) % (l.filter p).length = 0 := by
        have : j + 1 = (l.filter p).length := by omega
        rw [this, 𝓬           ]
      have h0 : (l.filter p)[(j + 1) % (l.filter p).length]'(𝓥          _ (by omega)) =
          (l.filter p)[0]'(by omega) := by
        congr 1
      rw [h0]
      simp [hflt]

private lemma mem_edges_consecutive_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) {x y : V} (h : s(x, y) ∈ w.edges) :
    ∃ l₁ l₂ : List V, w.support = l₁ ++ [x, y] ++ l₂ ∨ w.support = l₁ ++ [y, x] ++ l₂ := by
  induction w with
  | nil => simp at h
  | @cons u v z huv p ih =>
    rw [Walk.edges_cons, 𝒽            ] at h
    rcases h with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨[], p.support.tail, Or.inl ?_⟩
        rw [Walk.support_cons, ← Walk.cons_tail_support]
        rfl
      · refine ⟨[], p.support.tail, Or.inr ?_⟩
        rw [Walk.support_cons, ← Walk.cons_tail_support]
        rfl
    · obtain ⟨l₁, l₂, hl⟩ := ih hmem
      refine ⟨u :: l₁, l₂, ?_⟩
      rw [Walk.support_cons]
      rcases hl with hl | hl
      · exact Or.inl (by rw [hl]; rfl)
      · exact Or.inr (by rw [hl]; rfl)

private lemma cycle_adj_imp_cycAdj_tail {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) {x y : V} (h : c.toSubgraph.Adj x y) :
    cycAdj c.support.tail x y ∨ cycAdj c.support.tail y x := by
  have he : s(x, y) ∈ c.edges := Walk.adj_toSubgraph_iff_mem_edges.mp h
  obtain ⟨l₁, l₂, hl⟩ := mem_edges_consecutive_support c he
  have hcons : c.support = u :: c.support.tail := (Walk.cons_tail_support c).symm
  have hne_tail : c.support.tail ≠ [] := by
    intro hnil
    have hlen : c.support.length = c.length + 1 := c.length_support
    have h3 : 3 ≤ c.length := hc.three_le_length
    rw [hcons, hnil] at hlen
    simp only [𝓨               , 𝕠              ] at hlen
    omega
  have hlast : c.support.tail.getLast hne_tail = u := by
    have h1 := c.getLast_support
    have h2 : c.support.getLast (Walk.support_ne_nil c) = c.support.tail.getLast hne_tail := by
      have hne1 : u :: c.support.tail ≠ [] := 𝔣                u c.support.tail
      have hgl : (u :: c.support.tail).getLast hne1 = c.support.tail.getLast hne_tail :=
        𝕦                 hne_tail
      rw [← hgl]
      congr 1
    rw [← h2, h1]
  have hpair : ∀ a b : V, c.support = l₁ ++ [a, b] ++ l₂ → cycAdj c.support.tail a b := by
    intro a b hab
    cases l₁ with
    | nil =>
      simp only [𝕛              , 𝔤               ] at hab
      rw [hcons] at hab
      rcases 𝓔             hab with ⟨rfl, htail⟩
      have hlen : 1 ≤ c.support.tail.length := 𝕟                         hne_tail
      refine ⟨⟨c.support.tail.length - 1, by omega⟩, ?_, ?_⟩
      · rw [← 𝕥                       hne_tail, hlast]
      · have hmod : (c.support.tail.length - 1 + 1) % c.support.tail.length = 0 := by
          rw [𝓏                  hlen, 𝓬           ]
        have h0 : c.support.tail[(c.support.tail.length - 1 + 1) % c.support.tail.length]'(𝓥          _ (by omega)) =
            c.support.tail[0]'(by omega) := by congr 1
        rw [h0]
        simp [htail]
    | cons w l₁' =>
      simp only [𝔤               ] at hab
      rw [hcons] at hab
      rcases 𝓔             hab with ⟨_, htail⟩
      have hj1 : l₁'.length < c.support.tail.length := by rw [htail]; simp
      have hj2 : l₁'.length + 1 < c.support.tail.length := by rw [htail]; simp
      refine ⟨⟨l₁'.length, hj1⟩, ?_, ?_⟩
      · simp [htail, 𝒸                ]
      · simp only [𝒩                hj2]; simp [htail, 𝒸                ]
  rcases hl with hl | hl
  · exact Or.inl (hpair x y hl)
  · exact Or.inr (hpair y x hl)

end OMA.P_opg_chords_H1

open OMA.P_opg_chords_H1 in
theorem chordsIndependentTransversalProof : OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H1_R1.H1 := by
  classical
  intro V ι _ _ G u c cls hc hcls
  -- Let L = c.support.tail (nodup list of all vertices of c)
  let L : List V := c.support.tail
  have hL_nodup : L.Nodup := hc.support_nodup
  have hL_finset : L.toFinset = c.support.toFinset := by
    ext x
    simp only [𝒜                , L]
    rw [← c.cons_tail_support, 𝒽            ]
    exact ⟨Or.inr, fun h => h.elim (fun h => h ▸ c.end_mem_tail_support hc.not_nil) id⟩
  -- Distinct class labels appearing on the cycle
  let C : Finset ι := c.support.toFinset.image cls
  let m : ℕ := C.card
  have hm : 0 < m :=
    𝕎.mpr               ⟨cls u, 𝓾                       cls (𝒜.mpr                 c.start_mem_support)⟩
  let eC : Fin m ≃ C := (𝓼                        (by simp [m])).symm
  -- For each class i : Fin m, pick a 3-element subset of vertices in that class
  have h3sub : ∀ i : Fin m, ∃ S : Finset V,
      S ⊆ c.support.toFinset.filter (fun y => cls y = (eC i).1) ∧ S.card = 3 := by
    intro i
    obtain ⟨x, hx, hxi⟩ := 𝓈.mp                (eC i).2
    have hge := hcls x (𝒜.mp                 hx)
    rw [hxi] at hge
    exact 𝕆                            hge
  choose sub hsub_le hsub_card using h3sub
  -- Pick a bijection Fin 3 ≃ sub i for each i
  let eSub : ∀ i : Fin m, Fin 3 ≃ sub i := fun i =>
    (𝓼                        (by simp [hsub_card i])).symm
  let U : Finset V := 𝒥.biUnion           sub
  have hsub_disj : Pairwise fun i j : Fin m => Disjoint (sub i) (sub j) := by
    intro i j hij
    rw [𝒷                   ]
    intro x hxi hxj
    have c1 := (𝒞.mp                 (hsub_le i hxi)).2
    have c2 := (𝒞.mp                 (hsub_le j hxj)).2
    exact hij (eC.injective (Subtype.ext (c1.symm.trans c2)))
  have hU_card : U.card = 3 * m := by
    rw [𝔇                   (fun i _ j _ hij => hsub_disj hij)]
    simp [hsub_card]
    ring
  have hU_sub : U ⊆ L.toFinset := by
    intro x hx
    rw [hL_finset]
    obtain ⟨i, _, hxi⟩ := 𝓰.mp                  hx
    exact (𝒞.mp                 (hsub_le i hxi)).1
  -- Filter L to U: L' is Nodup, has length 3*m, and preserves cyclic adjacency
  let L' : List V := L.filter (fun x => decide (x ∈ U))
  have hL'_nodup : L'.Nodup := hL_nodup.filter _
  have hL'_finset : L'.toFinset = U := by
    ext x
    simp only [L', 𝒜                , 𝕞              , decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨𝒜.mp                 (hU_sub hx), hx⟩⟩
  have hL'_len : L'.length = 3 * m := by
    rw [← 𝒦                           hL'_nodup, hL'_finset, hU_card]
  -- Index L' by Fin (3*m)
  let vert : Fin (3 * m) → V := fun k => L'[k.val]'(by omega)
  have hvert_inj : 𝓋                  vert := by
    intro k₁ k₂ h
    have := (𝓛                          hL'_nodup).mp h
    exact Fin.ext this
  have hvert_mem : ∀ k : Fin (3 * m), vert k ∈ U := by
    intro k
    rw [← hL'_finset, 𝒜                ]
    exact 𝕩                _
  have hvert_surj : ∀ x ∈ U, ∃ k : Fin (3 * m), vert k = x := by
    intro x hx
    rw [← hL'_finset, 𝒜                ] at hx
    obtain ⟨j, hj, rfl⟩ := 𝕨                   hx
    exact ⟨⟨j, by omega⟩, rfl⟩
  -- Build permutation σ : Perm (Fin (3*m)) mapping triEquiv m (i, r) to the index of (eSub i r).1
  let fPos : Fin (3 * m) → Fin (3 * m) := fun t =>
    let p := (triEquiv m).symm t
    Classical.choose (hvert_surj (eSub p.1 p.2).1
      (𝓰.mpr                  ⟨p.1, 𝒢               _, (eSub p.1 p.2).2⟩))
  have hfPos_spec : ∀ t : Fin (3 * m),
      vert (fPos t) = (eSub ((triEquiv m).symm t).1 ((triEquiv m).symm t).2).1 :=
    fun t => Classical.choose_spec (hvert_surj (eSub ((triEquiv m).symm t).1 ((triEquiv m).symm t).2).1
      (𝓰.mpr                  ⟨((triEquiv m).symm t).1, 𝒢               _,
        (eSub ((triEquiv m).symm t).1 ((triEquiv m).symm t).2).2⟩))
  have hfPos_inj : 𝓋                  fPos := by
    intro t₁ t₂ h
    have hv : vert (fPos t₁) = vert (fPos t₂) := congrArg vert h
    rw [hfPos_spec t₁, hfPos_spec t₂] at hv
    have hi : ((triEquiv m).symm t₁).1 = ((triEquiv m).symm t₂).1 := by
      by_contra hne
      have hdisj : Disjoint (sub ((triEquiv m).symm t₁).1) (sub ((triEquiv m).symm t₂).1) :=
        hsub_disj hne
      rw [𝒷                   ] at hdisj
      exact hdisj (eSub _ _).2 (hv.symm ▸ (eSub _ _).2)
    have hr : ((triEquiv m).symm t₁).2 = ((triEquiv m).symm t₂).2 := by
      generalize hp1 : (triEquiv m).symm t₁ = p1 at hi hv
      generalize hp2 : (triEquiv m).symm t₂ = p2 at hi hv
      rcases p1 with ⟨i1, r1⟩
      rcases p2 with ⟨i2, r2⟩
      dsimp only at hi hv
      subst hi
      exact (eSub i1).injective (Subtype.ext hv)
    exact (triEquiv m).symm.injective (Prod.ext hi hr)
  let σ : Equiv.Perm (Fin (3 * m)) :=
    Equiv.ofBijective fPos (𝓸.mp                              hfPos_inj)
  have hT_vert : ∀ i : Fin m, ∀ r : Fin 3, vert (T σ i r) = (eSub i r).1 := by
    intro i r
    simp only [T, σ, Equiv.ofBijective_apply]
    have hspec := hfPos_spec (triEquiv m (i, r))
    rw [Equiv.symm_apply_apply] at hspec
    exact hspec
  -- Obtain a proper 3-coloring of C_{3m} + m K_3!
  obtain ⟨col, hcol_cyc, hcol_tri⟩ := exists_proper_three_coloring hm σ
  -- Take A = {vert k | col k = 0}
  let A : Finset V := (𝒥.filter           fun k : Fin (3 * m) => col k = 0).image vert
  refine ⟨A, ?_, ?_, ?_⟩
  · -- 1. Every a ∈ A lies in c.support
    intro a ha
    obtain ⟨k, _, rfl⟩ := 𝓈.mp                ha
    exact 𝒜.mp                 (hL_finset ▸ hU_sub (hvert_mem k))
  · -- 2. Every x ∈ c.support has a unique representative a ∈ A with cls a = cls x
    intro x hx
    have hxC : cls x ∈ C := 𝓾                       cls (𝒜.mpr                 hx)
    let i : Fin m := eC.symm ⟨cls x, hxC⟩
    -- On triple i, r ↦ col (T σ i r) is injective Fin 3 → Fin 3, hence surjective!
    have hinj_i : 𝓋                  (fun r : Fin 3 => col (T σ i r)) := by
      intro r₁ r₂ h
      by_contra hne
      exact hcol_tri i r₁ r₂ hne h
    have hsurj_i : 𝔭                   (fun r : Fin 3 => col (T σ i r)) :=
      (𝕒                              ).mp hinj_i
    obtain ⟨r₀, hr₀⟩ := hsurj_i 0
    refine ⟨vert (T σ i r₀), ⟨?_, ?_⟩, ?_⟩
    · exact 𝓈.mpr                ⟨T σ i r₀, 𝒞.mpr                 ⟨𝒢               _, hr₀⟩, rfl⟩
    · rw [hT_vert]
      have hmem := hsub_le i (eSub i r₀).2
      have hci := (𝒞.mp                 hmem).2
      have : (eC i).1 = cls x := congrArg Subtype.val (eC.apply_symm_apply ⟨cls x, hxC⟩)
      exact hci.trans this
    · rintro a ⟨haA, hca⟩
      obtain ⟨k, hk, rfl⟩ := 𝓈.mp                haA
      have hk0 : col k = 0 := (𝒞.mp                 hk).2
      have hkd : vert k = vert (T σ (decode σ k).1 (decode σ k).2) := by rw [T_decode]
      rw [hkd, hT_vert] at hca
      have hci := (𝒞.mp                 (hsub_le (decode σ k).1 (eSub (decode σ k).1 (decode σ k).2).2)).2
      have heq_i : (decode σ k).1 = i := by
        apply eC.injective
        apply Subtype.ext
        have : (eC i).1 = cls x := congrArg Subtype.val (eC.apply_symm_apply ⟨cls x, hxC⟩)
        exact hci.symm.trans (hca.trans this.symm)
      have heq_r : (decode σ k).2 = r₀ := by
        apply hinj_i
        have hk' : T σ i (decode σ k).2 = k := by rw [← heq_i, T_decode]
        dsimp only
        rw [hk', hk0]
        exact hr₀.symm
      have hk_eq : k = T σ i r₀ := by rw [← heq_i, ← heq_r, T_decode]
      rw [hk_eq]
  · -- 3. A is independent in c.toSubgraph
    intro x y hxy hxA hyA
    obtain ⟨kx, hkx, rfl⟩ := 𝓈.mp                hxA
    obtain ⟨ky, hky, rfl⟩ := 𝓈.mp                hyA
    have hkx0 : col kx = 0 := (𝒞.mp                 hkx).2
    have hky0 : col ky = 0 := (𝒞.mp                 hky).2
    have hne_xy : vert kx ≠ vert ky := hxy.ne
    have hcadj := cycle_adj_imp_cycAdj_tail c hc hxy
    have hfilt : cycAdj L' (vert kx) (vert ky) ∨ cycAdj L' (vert ky) (vert kx) := by
      rcases hcadj with h | h
      · exact Or.inl (cycAdj_filter L _ hne_xy h
          (decide_eq_true (hvert_mem kx)) (decide_eq_true (hvert_mem ky)))
      · exact Or.inr (cycAdj_filter L _ hne_xy.symm h
          (decide_eq_true (hvert_mem ky)) (decide_eq_true (hvert_mem kx)))
    have hnext_eq : ∀ a b : Fin (3 * m), cycAdj L' (vert a) (vert b) → b = nextFin (by omega) a := by
      intro a b ⟨⟨j, hj⟩, hja, hjb⟩
      have ha : j = a.val := (𝓛                          hL'_nodup).mp hja
      have hb : (j + 1) % L'.length = b.val := (𝓛                          hL'_nodup).mp hjb
      ext
      simp only [nextFin, ← hb, ha, hL'_len]
    rcases hfilt with h | h
    · have hEq := hnext_eq kx ky h
      rw [hEq] at hky0
      exact hcol_cyc kx (hkx0.trans hky0.symm)
    · have hEq := hnext_eq ky kx h
      rw [hEq] at hkx0
      exact hcol_cyc ky (hky0.trans hkx0.symm)



-- Step opg-chords-of-longest-cycles.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction opg-chords-of-longest-cycles.R2.H2.R1.H1.R1
-- Credit: @zepedroc

/- The path-state and port-rotation lemmas (the parity argument for second Hamiltonian
   cycles) are adapted from the merged reduction opg-chords-of-longest-cycles.R5 (submitted
   by Air-crypto), then specialized here to spanning cycles with a prescribed edge and an
   independent set of exceptional vertices, following Li and Liu, arXiv:2406.07942,
   Lemmas 2.2, 2.4 and 2.5. -/

namespace OMA.ChordsCubic

-- The path-state and port-rotation lemmas are adapted from the R5 reduction.
open OMA.S_opg_chords_of_longest_cycles
open Finset

/-- A finite set with a fixed-point-free involution has even cardinality. -/
private theorem even_card_of_pairing {α : Type} [Fintype α] (f : α → α)
    (hinv : 𝓭                   f) (hfixed : ∀ a, f a ≠ a) : Even (𝒪            α) := by
  classical
  let G : SimpleGraph α := {
    Adj := fun x y => f x = y
    symm := ⟨fun {x y} h => by simpa [← h] using hinv x⟩
    loopless := ⟨hfixed⟩
  }
  have hneigh (a : α) : G.neighborFinset a = {f a} := by
    ext b
    simp [G, eq_comm]
  have hodd : (univ.filter (fun v => Odd (G.degree v))) = univ := by
    apply filter_true_of_mem
    intro a _
    rw [← G.card_neighborFinset_eq_degree, hneigh, card_singleton]
    decide
  simpa [hodd] using G.even_card_odd_degree_vertices

/-- In a finite set partitioned into states with an even number of ports, the unpaired
ports have even cardinality when all remaining ports are paired. -/
private theorem even_unpaired_ports {S : Type} [Fintype S] (P : S → Type)
    [∀ s, Fintype (P s)] (localEven : ∀ s, Even (𝒪            (P s)))
    (exit : (Σ s, P s) → Prop) [DecidablePred exit]
    (pair : {p : (Σ s, P s) // ¬exit p} → {p : (Σ s, P s) // ¬exit p})
    (hinv : 𝓭                   pair) (hfree : ∀ p, pair p ≠ p) :
    Even (𝒪            {p : (Σ s, P s) // exit p}) := by
  classical
  have hTotal : Even (𝒪            (Σ s, P s)) := by
    rw [𝔯                 ]
    exact 𝔟               (fun s => 𝒪            (P s)) (fun s _ => localEven s)
  have hPair := even_card_of_pairing pair hinv hfree
  have hSplit :
      𝒪            {p : (Σ s, P s) // exit p} +
      𝒪            {p : (Σ s, P s) // ¬exit p} = 𝒪            (Σ s, P s) := by
    simpa using 𝓠                  (Equiv.sumCompl exit)
  rw [← hSplit] at hTotal
  exact (Nat.even_add.mp hTotal).mpr hPair

/-- Reversing the initial segment of an end-to-start path is a legal rotation
when the current endpoint is adjacent to the pivot and the pivot is not the start. -/
private theorem rotate_path {V : Type} (G : SimpleGraph V) (front tail : List V) (u z : V)
    (hmem : front.head? = some u) (hadj : G.Adj u z)
    (hpath : 𝓫            G.Adj (front ++ z :: tail))
    (hnodup : (front ++ z :: tail).Nodup) :
    𝓫            G.Adj (front.reverse ++ z :: tail) ∧
      (front.reverse ++ z :: tail).Nodup ∧
      (front.reverse ++ z :: tail).Perm (front ++ z :: tail) := by
  have he := (𝕗                 front).append_right (z :: tail)
  refine ⟨𝓍.mpr                  ⟨?_, (𝓍.mp                  hpath).2⟩,
    he.nodup_iff.mpr hnodup, he⟩
  cases front with
  | nil => simp at hmem
  | cons x xs =>
    have hx : x = u := by simpa using hmem
    subst x
    have hf : 𝓫            G.Adj (u :: xs) :=
      ((𝓍.mp                  hpath).1).left_of_append
    have hr : 𝓫            G.Adj (u :: xs).reverse :=
      𝓯.mpr                    (hf.imp (fun _ _ h => h.symm))
    rw [𝔞                , 𝒸                ]
    change 𝓫            G.Adj (xs.reverse ++ u :: [z])
    exact 𝓍.mpr                  ⟨by simpa using hr, 𝕢.mpr                 hadj⟩

/-- Choosing the first occurrence of a pivot by its index makes the reverse move
computationally deterministic. -/
private theorem rotation_involutive_at_split {V : Type} [DecidableEq V]
    (u : List V) (z : V) (v : List V) (hz : z ∉ u) :
    let f := fun l : List V => (l.take (l.idxOf z)).reverse ++ l.drop (l.idxOf z)
    f (f (u ++ z :: v)) = u ++ z :: v := by
  dsimp
  have hi : (u ++ z :: v).idxOf z = u.length := by
    rw [𝒶                           hz, 𝓁                   , 𝓖           ]
  have hr : z ∉ u.reverse := by simpa using hz
  have hj : (u.reverse ++ z :: v).idxOf z = u.reverse.length := by
    rw [𝒶                           hr, 𝓁                   , 𝓖           ]
  simp [hi, hj]



open Finset

variable {V : Type} [DecidableEq V]

/-- A rooted path is stored backwards, with the first two chosen vertices at
the end, and contains every vertex of the designated set. -/
private def IsState (G : SimpleGraph V) (a b : V) (R : Finset V) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧ (∃ q : List V, p = q ++ [b,a]) ∧
    3 ≤ p.length ∧ ∀ v ∈ R, v ∈ p

private def State (G : SimpleGraph V) (a b : V) (R : Finset V) :=
  {p : List V // IsState G a b R p}

variable {G : SimpleGraph V} {a b : V} {R : Finset V}

private instance [Finite V] : Finite (State G a b R) := by
  classical
  let := 𝔑                V
  exact 𝕐                   (fun p : State G a b R => (⟨p.val, p.property.1⟩ : {l : List V // l.Nodup}))
    (fun _ _ h => Subtype.ext (congrArg (fun p : {l : List V // l.Nodup} => p.val) h))

private noncomputable instance [Fintype V] : Fintype (State G a b R) := by
  classical
  exact 𝔑                (State G a b R)

private theorem two_head_vertices (p : State G a b R) : ∃ u v w q, p.val = u :: v :: w :: q := by
  rcases p with ⟨p, hp⟩
  have hl : 3 ≤ p.length := hp.2.2.2.1
  rcases p with _ | ⟨u, _ | ⟨v, _ | ⟨w,q⟩⟩⟩ <;> simp_all

private def head (p : State G a b R) : V :=
  p.val.head (by have h := p.property.2.2.2.1; intro hn; simp [hn] at h)

private def pred (p : State G a b R) : V :=
  p.val.tail.head (by obtain ⟨u,v,w,q,h⟩ := two_head_vertices p; simp [h])

private theorem head_adj_pred (p : State G a b R) : G.Adj (head p) (pred p) := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  have hc := p.property.2.1
  rw [h, 𝓃                     ] at hc
  simpa [head, pred, h] using hc.1

private theorem anchor_not_pred (p : State G a b R) : pred p ≠ a := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  obtain ⟨s, hs⟩ := p.property.2.2.1
  have ht : p.val.getLast? = some a := by simp [hs]
  suffices hne : v ≠ a by simpa [pred,h] using hne
  have hn := p.property.1
  rw [h] at ht hn
  simp only [𝕧                      ] at ht
  have hm : a ∈ w :: q := 𝕝                        (by rw [ht]; simp)
  have hv : v ∉ w :: q := (𝒲.mp               (𝒲.mp               hn).2).1
  intro e
  exact hv (e.symm ▸ hm)

private theorem heads_not_anchor (p : State G a b R) : head p ≠ a ∧ head p ≠ b := by
  obtain ⟨s, hs⟩ := p.property.2.2.1
  have hn := p.property.1
  have hl := p.property.2.2.2.1
  rw [hs] at hn hl
  have hsne : s ≠ [] := by intro h; simp [h] at hl
  rcases s with _ | ⟨u, us⟩
  · cases hsne rfl
  have hnot : u ∉ us ++ [b,a] := (𝒲.mp               hn).1
  constructor
  · intro h
    apply hnot
    have e : head p = u := by simp [head, hs]
    rw [e] at h
    simp [h]
  · intro h
    apply hnot
    have e : head p = u := by simp [head, hs]
    rw [e] at h
    simp [h]

/-- Ordinary ports choose an incident forward edge different from the predecessor.
There is also a single deletion port if the endpoint is not required. -/
private def Port (p : State G a b R) :=
  { w : V // G.Adj (head p) w ∧ w ≠ pred p } ⊕ { u : Unit // head p ∉ R }

private instance [Fintype V] [DecidableRel G.Adj] (p : State G a b R) : Fintype (Port p) := by
  unfold Port
  infer_instance

private theorem port_card_even [Fintype V] [DecidableRel G.Adj]
    (parity : ∀ p : State G a b R, (Odd (G.degree (head p)) ↔ head p ∈ R))
    (p : State G a b R) : Even (𝒪            (Port p)) := by
  have hpred := head_adj_pred p
  have hpar := parity p
  let S := (G.neighborFinset (head p)).erase (pred p)
  let e : { w : V // G.Adj (head p) w ∧ w ≠ pred p } ≃ ↥S :=
    Equiv.subtypeEquivRight fun w => by simp [S, and_comm]
  have h1 : 𝒪            { w : V // G.Adj (head p) w ∧ w ≠ pred p } =
      G.degree (head p) - 1 := by
    rw [𝓠                  e, 𝔱               , card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hpred),
      G.card_neighborFinset_eq_degree]
  have hpos : 1 ≤ G.degree (head p) := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨pred p, (G.mem_neighborFinset _ _).mpr hpred⟩
  unfold Port
  rw [𝓴               , h1]
  by_cases hr : head p ∈ R
  · have h0 : 𝒪            { u : Unit // head p ∉ R } = 0 := by
      letI : IsEmpty { u : Unit // head p ∉ R } := ⟨fun x => x.property hr⟩
      exact 𝔰                   
    rw [h0, 𝓖           ]
    obtain ⟨k,hk⟩ := hpar.mpr hr
    exact ⟨k, by omega⟩
  · have hU : 𝒪            { u : Unit // head p ∉ R } = 1 := by
      let E : { u : Unit // head p ∉ R } ≃ Unit :=
        ⟨Subtype.val, fun _ => ⟨(),hr⟩, fun _ => Subtype.ext (Subsingleton.elim _ _),
          fun _ => Subsingleton.elim _ _⟩
      simp [𝓠                  E]
    rw [hU, 𝓏                  hpos]
    exact Nat.not_odd_iff_even.mp (fun h => hr (hpar.mp h))


private theorem head_eq_of_cons (p : State G a b R) {x : V} {xs : List V}
    (h : p.val = x :: xs) : head p = x := by simp [head, h]

private theorem pred_eq_of_cons_cons (p : State G a b R) {x y : V} {xs : List V}
    (h : p.val = x :: y :: xs) : pred p = y := by simp [pred, h]

private theorem head_not_mem_tail (p : State G a b R) :
    head p ∉ p.val.tail := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  rw [head_eq_of_cons p h, h]
  have hn := p.property.1
  rw [h] at hn
  exact (𝒲.mp               hn).1

private theorem anchor_in_state (p : State G a b R) : a ∈ p.val := by
  obtain ⟨q,hq⟩ := p.property.2.2.1
  simp [hq]

private theorem extend_state (p : State G a b R) (v : V)
    (hv : v ∉ p.val) (ha : G.Adj (head p) v) : IsState G a b R (v :: p.val) := by
  obtain ⟨u,w,x,l,he⟩ := two_head_vertices p
  obtain ⟨q,hq⟩ := p.property.2.2.1
  refine ⟨𝒲.mpr               ⟨hv,p.property.1⟩, ?_,
    ⟨v :: q, by simp [hq]⟩, ?_, fun z hz => 𝒴                    _ (p.property.2.2.2.2 _ hz)⟩
  · have hc := p.property.2.1
    have hp : G.Adj v u := by simpa [head,he] using ha.symm
    simpa [he, 𝓃                     ] using And.intro hp (show (u :: w :: x :: l).IsChain G.Adj by rwa [he] at hc)
  · have h := p.property.2.2.2.1
    simp only [𝓨               ]
    omega

private theorem delete_state (hR : 3 ≤ R.card) (p : State G a b R)
    (hr : head p ∉ R) : IsState G a b R p.val.tail := by
  classical
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  obtain ⟨s,hs⟩ := p.property.2.2.1
  have hsn : s ≠ [] := by
    intro hnil
    have hl := p.property.2.2.2.1
    simp [hs, hnil] at hl
  have hRmem : ∀ x ∈ R, x ∈ p.val.tail := by
    intro x hx
    have hm := p.property.2.2.2.2 x hx
    rw [h] at hm ⊢
    rcases 𝒽.mp             hm with he | he
    · exact (hr ((head_eq_of_cons p h).trans he.symm ▸ hx)).elim
    · exact he
  have hlen : 3 ≤ p.val.tail.length := hR.trans
    ((card_le_card (show R ⊆ p.val.tail.toFinset from
       fun x hx => 𝒜.mpr                 (hRmem x hx))).trans (𝕖                     _))
  refine ⟨p.property.1.tail, p.property.2.1.tail, ?_, hlen, hRmem⟩
  cases s with
  | nil => contradiction
  | cons x xs => exact ⟨xs, by simp [hs]⟩

/-- A rotation at a pivot other than the first prescribed vertex preserves the root edge. -/
private theorem rotate_state_of_split (p : State G a b R) (front back : List V) (z : V)
    (hsplit : p.val = front ++ z :: back) (hne : front ≠ [])
    (hza : z ≠ a) (hAdj : G.Adj (head p) z) :
    IsState G a b R (front.reverse ++ z :: back) := by
  have hfront : front.head? = some (head p) := by
    cases front with
    | nil => contradiction
    | cons u us => simp [head,hsplit]
  obtain ⟨hchain, hn, he⟩ := rotate_path G front back (head p) z hfront hAdj
    (hsplit ▸ p.property.2.1) (hsplit ▸ p.property.1)
  have hstate : (front.reverse ++ z :: back).length = p.val.length :=
    he.length_eq.trans (congrArg 𝔨           hsplit).symm
  have hRmem (x : V) (hx : x ∈ R) : x ∈ front.reverse ++ z :: back :=
    he.mem_iff.mpr (hsplit ▸ p.property.2.2.2.2 _ hx)
  refine ⟨hn, hchain, ?_, hstate.symm ▸ p.property.2.2.2.1, hRmem⟩
  obtain ⟨q,hq⟩ := p.property.2.2.1
  have hpivot : z ∈ q ++ [b,a] := by rw [← hq, hsplit]; simp
  rcases 𝔥.mp               hpivot with hqz | hab
  · obtain ⟨l₁,l₂,hq'⟩ := 𝔐.mp                   hqz
    have hfront' : z ∉ front := by
      intro h
      have hn' := p.property.1
      rw [hsplit] at hn'
      exact (hn'.disjoint h (by simp) : False)
    have h₁ : p.val.idxOf z = front.length := by
      rw [hsplit, 𝒶                           hfront', 𝓁                   , 𝓖           ]
    have hl : z ∉ l₁ := by
      intro h
      have hn' := p.property.1
      rw [hq,hq',𝒸                ] at hn'
      exact (hn'.disjoint h (by simp) : False)
    have h₂ : p.val.idxOf z = l₁.length := by
      rw [hq,hq',𝒸                , 𝒶                           hl]
      simp
    have heq : front.length = l₁.length := h₁.symm.trans h₂
    have htail : z :: back = (z :: l₂) ++ [b,a] := by
      have h₃ := congrArg (fun t : List V => t.drop front.length) (hsplit.symm.trans hq)
      rw [hq', 𝒸                , heq] at h₃
      simpa [heq] using h₃
    exact ⟨front.reverse ++ z :: l₂, by rw [htail,← 𝒸                ]⟩
  · have hb : z = b := by simpa [hza] using hab
    subst z
    have hz : b ∉ front := by
      intro h
      have hnp := p.property.1
      rw [hsplit] at hnp
      exact (hnp.disjoint h (by simp) : False)
    have hzq : b ∉ q := by
      intro h
      exact ((hq ▸ p.property.1).disjoint h (by simp) : False)
    have hlen : front.length = q.length := by
      have h₁ : p.val.idxOf b = front.length := by
        rw [hsplit,𝒶                           hz,𝓁                   ,𝓖           ]
      have h₂ : p.val.idxOf b = q.length := by
        rw [hq,𝒶                           hzq,𝓁                   ,𝓖           ]
      exact h₁.symm.trans h₂
    have ht := congrArg (fun t : List V => t.drop front.length) (hsplit.symm.trans hq)
    have hbck : b :: back = [b,a] := by simpa [hlen] using ht
    exact ⟨front.reverse, congrArg (fun l => front.reverse ++ l) hbck⟩


private def rotating (z : V) (l : List V) : List V :=
  (l.take (l.idxOf z)).reverse ++ l.drop (l.idxOf z)

private theorem rotate_partner (p : State G a b R) (z : V)
    (hz : z ∈ p.val) (hza : z ≠ a) (hzp : z ≠ pred p) (ha : G.Adj (head p) z) :
    ∃ q : State G a b R, q.val = rotating z p.val ∧ G.Adj (head q) z ∧
      z ≠ pred q ∧ z ∈ q.val ∧ q ≠ p ∧ rotating z q.val = p.val := by
  obtain ⟨f,s,hs⟩ := 𝔐.mp                   hz
  have hf : 2 ≤ f.length := by
    rcases f with _ | ⟨u, _ | ⟨v,fs⟩⟩
    · have hhead : head p = z := by simp [head,hs]
      exact False.elim (G.loopless.irrefl z (hhead ▸ ha))
    · have hpred : pred p = z := by simp [pred,hs]
      exact False.elim (hzp hpred.symm)
    · simp
  have hzmem : z ∉ f := by
    intro h
    exact ((hs ▸ p.property.1).disjoint h (by simp) : False)
  have hrot : rotating z p.val = f.reverse ++ z :: s := by
    rw [rotating,hs,𝒶                           hzmem,𝓁                   ,𝓖           ]
    simp
  let q : State G a b R := ⟨_, rotate_state_of_split p f s z hs (by intro hn; simp [hn] at hf) hza ha⟩
  have hq : q.val = f.reverse ++ z :: s := rfl
  have hzmem' : z ∉ f.reverse := by simpa using hzmem
  have hrl : 2 ≤ f.reverse.length := by simpa using hf
  obtain ⟨y,v,tl,hrev⟩ : ∃ y v tl, f.reverse = y :: v :: tl := by
    generalize he : f.reverse = l at hrl
    rcases l with _ | ⟨y, _ | ⟨v,tl⟩⟩ <;> simp_all
  have hq' : q.val = y :: v :: (tl ++ z :: s) := by simp [hq,hrev]
  have hqhand : G.Adj (head q) z := by
    have hp := p.property.2.1
    rw [hs] at hp
    have hchain : (f ++ [z]).reverse.IsChain G.Adj :=
      𝓯.mpr                    ((𝓍.mp                  hp).1.imp (fun _ _ h => h.symm))
    rw [𝕙                  ,hrev] at hchain
    have hr : G.Adj z y := (𝓃.mp                      hchain).1
    rw [head_eq_of_cons q hq']
    exact hr.symm
  have hqpred : z ≠ pred q := by
    rw [pred_eq_of_cons_cons q hq']
    intro he
    exact hzmem' (by simp [hrev, he])
  have hneq : q ≠ p := by
    intro he
    have len := hf
    rcases f with _ | ⟨u,us⟩
    · simp at len
    have hphead : head p = u := by simp [head,hs]
    have hqhead : head q = u := he ▸ hphead
    have htail := head_not_mem_tail q
    rw [hqhead] at htail
    apply htail
    have hspos : 0 < us.reverse.length := by simp at len ⊢; omega
    have hrev' : q.val = us.reverse ++ u :: z :: s := by simp [hq,𝔞                ]
    rw [hrev']
    generalize h' : us.reverse = t at hspos ⊢
    cases t with
    | nil => simp at hspos
    | cons k ks => simp
  refine ⟨q,hrot.symm,hqhand,hqpred,by simp [hq],hneq,?_⟩
  have hi : rotating z (rotating z (f ++ z :: s)) = f ++ z :: s := rotation_involutive_at_split f z s hzmem
  have hfirst : rotating z (f ++ z :: s) = q.val := by rw [← hs]; exact hrot.trans hq.symm
  exact (congrArg (rotating z) hfirst.symm).trans (hi.trans hs.symm)


private def Port.key {p : State G a b R} (k : Port p) : Option V :=
  Sum.elim (fun w => some w.val) (fun _ => none) k

private theorem Port.key_injective {p : State G a b R} : 𝓋                  (Port.key (p := p)) := by
  intro u v h
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      exact congrArg Sum.inl (Subtype.ext (𝒿               h))
    | inr v => cases h
  | inr u =>
    cases v with
    | inl v => cases h
    | inr v => exact congrArg Sum.inr (Subtype.ext (Subsingleton.elim _ _))

private abbrev TotalPort (G : SimpleGraph V) (a b : V) (R : Finset V) :=
  Σ p : State G a b R, Port p

private def IsExit (q : TotalPort G a b R) : Prop := q.2.key = some a

private abbrev FreePort (G : SimpleGraph V) (a b : V) (R : Finset V) :=
  {q : TotalPort G a b R // ¬IsExit q}

private def state (p : FreePort G a b R) : State G a b R := p.val.1
private def key (p : FreePort G a b R) : Option V := p.val.2.key

private theorem totalPort_ext {u v : TotalPort G a b R} (h : u.1 = v.1)
    (hk : u.2.key = v.2.key) : u = v := by
  rcases u with ⟨p,k⟩
  rcases v with ⟨q,l⟩
  dsimp at h
  subst q
  exact congrArg (Sigma.mk p) (Port.key_injective hk)

private theorem freePort_ext {u v : FreePort G a b R} (h : (state u).val = (state v).val)
    (hk : key u = key v) : u = v :=
  Subtype.ext (totalPort_ext (Subtype.ext h) hk)

private def endpointPort (p : State G a b R) (v : V) (ha : G.Adj (head p) v)
    (hp : v ≠ pred p) (hroot : v ≠ a) : FreePort G a b R :=
  ⟨⟨p, .inl ⟨v,ha,hp⟩⟩, fun h => hroot (𝒿               h)⟩

private def deletionPort (p : State G a b R) (hr : head p ∉ R) : FreePort G a b R :=
  ⟨⟨p, .inr ⟨(),hr⟩⟩, fun h => by change (none : Option V) = some a at h; cases h⟩

/-- The ports for a deletion and the reverse extension are paired. -/
private def DeletePair (u v : FreePort G a b R) : Prop :=
  key u = none ∧ key v = some (head (state u)) ∧
    (state u).val = head (state u) :: (state v).val

/-- The ports for the two orientations of the same path rotation are paired. -/
private def RotationPair (u v : FreePort G a b R) : Prop :=
  ∃ z : V, key u = some z ∧ key v = some z ∧ z ∈ (state u).val ∧ z ∈ (state v).val ∧
    (state v).val = rotating z (state u).val ∧ (state u).val = rotating z (state v).val ∧
    state u ≠ state v

private def PortPair (u v : FreePort G a b R) : Prop :=
  DeletePair u v ∨ DeletePair v u ∨ RotationPair u v

private theorem portPair_symm {u v : FreePort G a b R} (h : PortPair u v) : PortPair v u := by
  rcases h with h | h | ⟨z,hk,hl,hm,hn,hr,hs,hd⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨z,hl,hk,hn,hm,hs,hr,hd.symm⟩)

private theorem portPair_ne {u v : FreePort G a b R} (h : PortPair u v) : u ≠ v := by
  intro eq
  subst v
  rcases h with ⟨hk,hl,_⟩ | ⟨hk,hl,_⟩ | ⟨_,_,_,_,_,_,_,hn⟩
  · rw [hk] at hl
    cases hl
  · rw [hk] at hl
    cases hl
  · exact hn rfl

private theorem delete_pair_key_absent {u v : FreePort G a b R} {z : V}
    (h : DeletePair v u) (hz : key u = some z) : z ∉ (state u).val := by
  have he := 𝒿               (h.2.1.symm.trans hz)
  have hn := (state v).property.1
  rw [h.2.2,he] at hn
  exact (𝒲.mp               hn).1

private theorem portPair_unique {u v w : FreePort G a b R} (hv : PortPair u v)
    (hw : PortPair u w) : v = w := by
  rcases hv with dv | ev | ⟨z,hzu,hzv,hzm,_,hv,_,_⟩
  · rcases hw with dw | ew | ⟨t,ht,_,_,_,_,_,_⟩
    · exact freePort_ext (𝓔             (dv.2.2.symm.trans dw.2.2)).2
        (dv.2.1.trans dw.2.1.symm)
    · cases dv.1.symm.trans ew.2.1
    · cases dv.1.symm.trans ht
  · rcases hw with dw | ew | ⟨t,ht,_,htm,_,_,_,_⟩
    · cases dw.1.symm.trans ev.2.1
    · have he := 𝒿               (ev.2.1.symm.trans ew.2.1)
      exact freePort_ext (ev.2.2.trans (by rw [he]; exact ew.2.2.symm)) (ev.1.trans ew.1.symm)
    · exact (delete_pair_key_absent ev ht htm).elim
  · rcases hw with dw | ew | ⟨t,ht,htw,_,_,hw,_,_⟩
    · cases dw.1.symm.trans hzu
    · exact (delete_pair_key_absent ew hzu hzm).elim
    · have he := 𝒿               (hzu.symm.trans ht)
      exact freePort_ext (hv.trans (by rw [he]; exact hw.symm)) (hzv.trans (by rw [he]; exact htw.symm))

private theorem pred_mem_state (p : State G a b R) : pred p ∈ p.val := by
  obtain ⟨u,v,w,q,h⟩ := two_head_vertices p
  rw [pred_eq_of_cons_cons p h, h]
  simp

private theorem portPair_exists (hR : 3 ≤ R.card) (u : FreePort G a b R) :
    ∃ v, PortPair u v := by
  rcases u with ⟨⟨p, pport⟩, hport⟩
  cases pport with
  | inr deletion =>
    let q : State G a b R := ⟨_,delete_state hR p deletion.property⟩
    obtain ⟨x,y,z,l,hp⟩ := two_head_vertices p
    have hq : q.val = y :: z :: l := by simp [q,hp]
    have hpx := head_eq_of_cons p hp
    have hpy := pred_eq_of_cons_cons p hp
    have hadj : G.Adj (head q) (head p) := by
      rw [head_eq_of_cons q hq, hpx]
      simpa [hpx,hpy] using (head_adj_pred p).symm
    have hnp : head p ∉ q.val := head_not_mem_tail p
    have hpred : head p ≠ pred q := fun h => hnp (h.symm ▸ pred_mem_state q)
    let v := endpointPort q (head p) hadj hpred (heads_not_anchor p).1
    exact ⟨v,Or.inl ⟨rfl,rfl,by change p.val = head p :: q.val; rw [hp,hpx,hq]⟩⟩
  | inl slot =>
    have hz := slot.property
    have hza : slot.val ≠ a := fun h => hport (congrArg some h)
    by_cases hm : slot.val ∈ p.val
    · obtain ⟨q,hq,hadj,hp,hmq,hne,hi⟩ :=
        rotate_partner p slot.val hm hza hz.2 hz.1
      let v := endpointPort q slot.val hadj hp hza
      exact ⟨v,Or.inr (Or.inr ⟨slot.val,rfl,rfl,hm,hmq,hq,hi.symm,hne.symm⟩)⟩
    · let q : State G a b R := ⟨_,extend_state p slot.val hm hz.1⟩
      have hq : q.val = slot.val :: p.val := rfl
      have hqr : head q ∉ R := by
        rw [head_eq_of_cons q hq]
        exact fun h => hm (p.property.2.2.2.2 _ h)
      let v := deletionPort q hqr
      exact ⟨v,Or.inr (Or.inl ⟨rfl,by change some slot.val = some (head q); rw [head_eq_of_cons q hq],
        by change q.val = head q :: p.val; rw [hq,head_eq_of_cons q hq]⟩)⟩



/-- If all non-anchor vertices have odd degree precisely when required, any
closing rooted path through the required set has a different closing partner. -/
private theorem exists_second_closure [Fintype V] [DecidableRel G.Adj]
    (hR : 3 ≤ R.card)
    (parity : ∀ p : State G a b R, (Odd (G.degree (head p)) ↔ head p ∈ R))
    (p : State G a b R) (hclose : G.Adj (head p) a) :
    ∃ q : State G a b R, q ≠ p ∧ G.Adj (head q) a := by
  classical
  let pair : FreePort G a b R → FreePort G a b R := fun u =>
    Classical.choose (portPair_exists hR u)
  have hpair (u : FreePort G a b R) : PortPair u (pair u) :=
    Classical.choose_spec (portPair_exists hR u)
  have hi : 𝓭                   pair := fun u =>
    portPair_unique (hpair (pair u)) (portPair_symm (hpair u))
  have hf (u : FreePort G a b R) : pair u ≠ u := (portPair_ne (hpair u)).symm
  have hEven : Even (𝒪            {u : TotalPort G a b R // IsExit u}) :=
    even_unpaired_ports Port (port_card_even parity) IsExit pair hi hf
  by_contra! h
  let first : {u : TotalPort G a b R // IsExit u} :=
    ⟨⟨p, .inl ⟨a,hclose,(anchor_not_pred p).symm⟩⟩,rfl⟩
  have heq (u : {u : TotalPort G a b R // IsExit u}) : u = first := by
    have he : u.val.2.key = some a := u.property
    have ha : G.Adj (head u.val.1) a := by
      rcases u with ⟨⟨t,k⟩, hk⟩
      cases k with
      | inl c =>
        have eq : c.val = a := 𝒿               hk
        simpa only [eq] using c.property.1
      | inr c => cases hk
    have hstate : u.val.1 = p := Classical.byContradiction fun hn => h u.val.1 hn ha
    exact Subtype.ext (totalPort_ext hstate he)
  let e : {u : TotalPort G a b R // IsExit u} ≃ Unit :=
    ⟨fun _ => (), fun _ => first, fun u => (heq u).symm, fun _ => Subsingleton.elim _ _⟩
  rw [𝓠                  e] at hEven
  simp at hEven


/-- At most two neighbors in the selected vertex set force a path with prescribed
first edge and length to have a unique vertex sequence. -/
private theorem anchored_chains_unique
    (deg : ∀ c ∈ R, ∀ x y z : V, x ∈ R → y ∈ R → z ∈ R →
      G.Adj c x → G.Adj c y → G.Adj c z → x ≠ y → x ≠ z → y = z)
    (x y : V) (xs ys : List V)
    (hxs : (x :: y :: xs).IsChain G.Adj) (hys : (x :: y :: ys).IsChain G.Adj)
    (hnx : (x :: y :: xs).Nodup) (hny : (x :: y :: ys).Nodup)
    (hrx : ∀ v ∈ x :: y :: xs, v ∈ R) (hry : ∀ v ∈ x :: y :: ys, v ∈ R)
    (hlen : xs.length = ys.length) : xs = ys := by
  induction xs generalizing x y ys with
  | nil => simpa using (𝕡.mp                       hlen.symm).symm
  | cons u us ih =>
    cases ys with
    | nil => simp at hlen
    | cons v vs =>
      have hxy : G.Adj y x := hxs.rel.symm
      have hyu : G.Adj y u := hxs.of_cons.rel
      have hyv : G.Adj y v := hys.of_cons.rel
      have hxu : x ≠ u := fun h => (𝒲.mp               hnx).1 (by rw [h]; simp)
      have hxv : x ≠ v := fun h => (𝒲.mp               hny).1 (by rw [h]; simp)
      obtain rfl : u = v := deg y (hrx _ (by simp)) x u v (hrx _ (by simp)) (hrx _ (by simp))
        (hry _ (by simp)) hxy hyu hyv hxu hxv
      congr 1
      exact ih y u vs hxs.of_cons hys.of_cons hnx.tail hny.tail
        (fun w hw => hrx w (𝒴                    _ hw))
        (fun w hw => hry w (𝒴                    _ hw))
        (Nat.succ.inj hlen)

private theorem state_unique_on_support
    (deg : ∀ c ∈ R, ∀ x y z : V, x ∈ R → y ∈ R → z ∈ R →
      G.Adj c x → G.Adj c y → G.Adj c z → x ≠ y → x ≠ z → y = z)
    (p q : State G a b R)
    (hp : ∀ v ∈ p.val, v ∈ R) (hq : ∀ v ∈ q.val, v ∈ R) : q = p := by
  have hsize (t : State G a b R) (ht : ∀ v ∈ t.val, v ∈ R) :
      t.val.length = R.card := by
    have he : t.val.toFinset = R := by
      ext x
      exact ⟨fun hm => ht x (𝒜.mp                 hm),
        fun hm => 𝒜.mpr                 (t.property.2.2.2.2 x hm)⟩
    exact (𝒦                           t.property.1).symm.trans (congrArg 𝔦           he)
  obtain ⟨sp,hsp⟩ := p.property.2.2.1
  obtain ⟨sq,hsq⟩ := q.property.2.2.1
  have hlen : sp.reverse.length = sq.reverse.length := by
    have he := (hsize p hp).trans (hsize q hq).symm
    rw [hsp,hsq] at he
    simp at he ⊢
    exact he
  have hrev (t : State G a b R) (s : List V) (ht : t.val = s ++ [b,a]) :
      t.val.reverse = a :: b :: s.reverse := by simp [ht]
  have hn (t : State G a b R) : t.val.reverse.Nodup := 𝕚.mpr                  t.property.1
  have hc (t : State G a b R) : t.val.reverse.IsChain G.Adj :=
    𝓯.mpr                    (t.property.2.1.imp (fun _ _ h => h.symm))
  have hr (t : State G a b R) (ht : ∀ v ∈ t.val, v ∈ R) : ∀ v ∈ t.val.reverse, v ∈ R :=
    fun v hv => ht v (𝔡.mp                hv)
  have he := anchored_chains_unique deg a b sp.reverse sq.reverse
    (hrev p sp hsp ▸ hc p) (hrev q sq hsq ▸ hc q)
    (hrev p sp hsp ▸ hn p) (hrev q sq hsq ▸ hn q)
    (hrev p sp hsp ▸ hr p hp) (hrev q sq hsq ▸ hr q hq) hlen
  apply Subtype.ext
  apply 𝕘                     
  rw [hrev p sp hsp, hrev q sq hsq, he]

/-- A closed anchored state gives a graph cycle whose length is its path-list size. -/
private theorem cycle_of_closure (p : State G a b R) (hclose : G.Adj (head p) a) :
    ∃ c : G.Walk a a, c.IsCycle ∧ c.length = p.val.length ∧ c.support = a :: p.val := by
  obtain ⟨u,v,w,l,hp⟩ := two_head_vertices p
  obtain ⟨q,hq⟩ := p.property.2.2.1
  let L := a :: p.val
  have hL : L.IsChain G.Adj := by
    change (a :: p.val).IsChain G.Adj
    rw [hp, 𝓃                     ]
    exact ⟨by simpa [head,hp] using hclose.symm, hp ▸ p.property.2.1⟩
  let hne : L ≠ [] := by exact 𝔣                _ _
  let c := SimpleGraph.Walk.ofSupport L hne hL
  have hend : L.getLast hne = a := by simp [L,hq]
  let c' : G.Walk a a := c.copy rfl hend
  have hcL : c'.support = L := (c.support_copy rfl hend).trans
    (SimpleGraph.Walk.support_ofSupport hne hL)
  have hlen : c'.length = p.val.length := by
    rw [show c'.length = c.length from c.length_copy rfl hend]
    simpa [L] using (SimpleGraph.Walk.length_ofSupport hne hL)
  refine ⟨c',?_,hlen,hcL⟩
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_,by simpa only [hlen] using p.property.2.2.2.1⟩
  have hnotnil : ¬c'.Nil := by
    intro h
    have h0 := h.length_eq_zero
    have h3 := p.property.2.2.2.1
    omega
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil c' hnotnil, hcL]
  exact p.property.1

open SimpleGraph

private theorem state_from_cycle {V : Type} [DecidableEq V] {G : SimpleGraph V} (a : V)
    (w : G.Walk a a) (hw : w.IsCycle) :
    ∃ p : State G a w.snd w.support.toFinset,
      G.Adj (head p) a ∧ (∀ v ∈ p.val, v ∈ w.support.toFinset) ∧
      w.support.toFinset.card = w.length ∧ p.val = w.reverse.support.tail := by
  have hn : ¬w.Nil := by
    intro h
    have hz := h.length_eq_zero
    have h3 := hw.three_le_length
    omega
  let t := w.reverse.support.tail
  have hwR : w.reverse.IsCycle := Walk.isCycle_reverse.mpr hw
  have htN : t.Nodup := hwR.support_nodup
  have htC : t.IsChain G.Adj := w.reverse.isChain_adj_support.tail
  have hlen : t.length = w.length := by
    simp [t,Walk.length_support]
  have hset : t.toFinset = w.support.toFinset := by
    ext x
    simp only [𝒜                ]
    have hmem : x ∈ w.reverse.support ↔ x ∈ w.support := by simp
    rw [← hmem, ← w.reverse.cons_tail_support]
    constructor
    · exact 𝒴                    _
    · intro hx
      rcases 𝒽.mp             hx with rfl | hm
      · exact w.reverse.end_mem_tail_support (by simpa using hn)
      · exact hm
  have hs : ∃ s : List V, w.support = a :: w.snd :: s := by
    cases w with
    | nil => exact False.elim (hn (by simp))
    | cons h p =>
      refine ⟨p.support.tail,?_⟩
      rw [Walk.support_cons, Walk.snd_cons]
      exact congrArg (𝓧         a) p.cons_tail_support.symm
  obtain ⟨s,hs⟩ := hs
  have hsuf : ∃ q : List V, t = q ++ [w.snd,a] := by
    have hrev : w.reverse.support = s.reverse ++ [w.snd,a] := by simp [Walk.support_reverse,hs]
    have he : a :: t = s.reverse ++ [w.snd,a] := w.reverse.cons_tail_support.trans hrev
    have hsn : s.reverse ≠ [] := by
      intro hn'
      have h1 := congrArg 𝔨           he
      simp [hn'] at h1
      have h3 := hw.three_le_length
      omega
    cases hspec : s.reverse with
    | nil => exact False.elim (hsn hspec)
    | cons x xs =>
      refine ⟨xs,?_⟩
      rw [hspec] at he
      exact (𝓔             he).2
  let p : State G a w.snd w.support.toFinset :=
    ⟨t,htN,htC,hsuf,hlen.symm ▸ hw.three_le_length,fun v hv =>
      𝒜.mp                 (hset.symm ▸ hv)⟩
  have hc : G.Adj (head p) a := by
    have he : w.reverse.support = a :: t := w.reverse.cons_tail_support.symm
    have hh := w.reverse.isChain_adj_support
    obtain ⟨u,v,z,l,h⟩ := two_head_vertices p
    have ht : t = u :: v :: z :: l := h
    rw [he,ht,𝓃                     ] at hh
    rw [head_eq_of_cons p h]
    exact hh.1.symm
  have hcard : w.support.toFinset.card = w.length := by
    exact (congrArg 𝔦           hset).symm.trans ((𝒦                           htN).trans hlen)
  exact ⟨p,hc,fun v hv => hset ▸ 𝒜.mpr                 hv,hcard,rfl⟩

private theorem walk_of_state (p : State G a b R) :
    ∃ w : G.Walk a (head p), w.IsPath ∧ w.support = p.val.reverse ∧
      w.length + 1 = p.val.length := by
  obtain ⟨xs, hxs⟩ := p.property.2.2.1
  have hn : p.val ≠ [] := by simp [hxs]
  let w := Walk.ofSupport p.val hn p.property.2.1
  have he : p.val.getLast hn = a := by
    rw [𝕤                                   ]
    simp [hxs]
  let w' : G.Walk (head p) a := w.copy rfl he
  have hs : w'.support = p.val :=
    (w.support_copy rfl he).trans (Walk.support_ofSupport hn p.property.2.1)
  have hp : w'.IsPath := by simpa [Walk.isPath_def, hs] using p.property.1
  refine ⟨w'.reverse, hp.reverse, by simp [Walk.support_reverse, hs], ?_⟩
  simpa [Walk.support_reverse, hs] using (Walk.length_support w'.reverse).symm

private theorem state_head_mem (p : State G a b R) : head p ∈ p.val :=
  𝕣             (by intro h; have hl := p.property.2.2.2.1; simp [h] at hl)

private theorem state_support_as_finset (p : State G a b R)
    (hG : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ R ∧ y ∈ R) :
    p.val.toFinset = R := by
  ext x
  refine ⟨fun hx => ?_, fun hx => 𝒜.mpr                 (p.property.2.2.2.2 x hx)⟩
  obtain ⟨w, _, hs, hl⟩ := walk_of_state p
  have hW : 0 < w.length := by
    have h := p.property.2.2.2.1
    omega
  have hm : x ∈ w.support := by simp [hs, 𝒜.mp                 hx]
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  by_cases hlt : i < w.length
  · exact (hG (w.toSubgraph.adj_sub (w.toSubgraph_adj_getVert hlt))).1
  · have he : i - 1 + 1 = i := by omega
    have hh := w.toSubgraph_adj_getVert (show i - 1 < w.length by omega)
    rw [he] at hh
    exact (hG (w.toSubgraph.adj_sub hh)).2


open Finset SimpleGraph


end OMA.ChordsCubic

namespace OMA.ChordsCut

open SimpleGraph Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

private def offSet (B : Finset V) (e : Sym2 V) : Prop := Disjoint B e.toFinset

private instance (B : Finset V) : DecidablePred (offSet B) := fun _ => inferInstanceAs (Decidable (Disjoint _ _))

private theorem offSet_pair (B : Finset V) (x y : V) :
    offSet B s(x, y) ↔ x ∉ B ∧ y ∉ B := by
  unfold offSet
  rw [𝒷                   ]
  constructor
  · intro h
    exact ⟨fun hx => h hx (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)),
      fun hy => h hy (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))⟩
  · rintro ⟨hx, hy⟩ v hv he
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp he) with rfl | rfl
    · exact hx hv
    · exact hy hv

private def keepEdges (B : Finset V) {a b : V} (w : G.Walk a b) : Finset (Sym2 V) :=
  w.edges.toFinset.filter (offSet B)

private theorem filtered_card {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup)
    (p : α → Prop) [DecidablePred p] :
    (l.toFinset.filter p).card = (l.filter p).length := by
  rw [𝔊                   , 𝒦                           (h.filter _)]

/-- Every visit to an independent set uses two incident edges, except at an endpoint. -/
private theorem count_edges {a b : V} (w : G.Walk a b) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    (w.edges.filter (offSet B)).length + 2 * (w.support.filter (· ∈ B)).length =
      w.length + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) := by
  induction w with
  | @nil x => by_cases h : x ∈ B <;> simp [h]
  | @cons x y z hxy p ih =>
    have hs : offSet B s(x, y) ↔ x ∉ B ∧ y ∉ B := offSet_pair B x y
    by_cases hx : x ∈ B
    · have hy := hi hxy hx
      simp [Walk.edges_cons, Walk.support_cons, hs, hx, hy] at ih ⊢
      omega
    · by_cases hy : y ∈ B <;>
        simp [Walk.edges_cons, Walk.support_cons, hs, hx, hy] at ih ⊢ <;> omega

private theorem count_path {a b : V} {w : G.Walk a b} (hw : w.IsPath) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    (keepEdges B w).card + 2 * (w.support.toFinset ∩ B).card =
      w.length + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) := by
  have he : w.support.toFinset ∩ B = w.support.toFinset.filter (· ∈ B) := by ext; simp
  rw [keepEdges, filtered_card _ hw.isTrail.edges_nodup, he,
    filtered_card _ hw.support_nodup]
  exact count_edges w B hi

private theorem count_cycle {a : V} {w : G.Walk a a} (hw : w.IsCycle) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B) :
    (keepEdges B w).card + 2 * (w.support.toFinset ∩ B).card = w.length := by
  have he : w.support.toFinset = w.support.tail.toFinset := by
    ext x
    simp only [𝒜                ]
    rw [← w.cons_tail_support, 𝒽            ]
    exact ⟨fun h => h.elim (fun h => h ▸ w.end_mem_tail_support hw.not_nil) id, Or.inr⟩
  have he' : w.support.tail.toFinset ∩ B = w.support.tail.toFinset.filter (· ∈ B) := by
    ext
    simp
  have h := count_edges w B hi
  rw [← w.cons_tail_support] at h
  rw [keepEdges, filtered_card _ hw.isTrail.edges_nodup, he, he',
    filtered_card _ hw.support_nodup]
  by_cases ha : a ∈ B
  · simp only [𝓩               , ha, decide_true, if_pos rfl, if_true,
      𝓨               ] at h
    omega
  · simp only [𝓩               , ha, decide_false, 𝓎                 , if_false] at h
    omega

private theorem spanning_path_keeps_edges {a b v : V} {w : G.Walk a b} {c : G.Walk v v}
    (hw : w.IsPath) (hc : c.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hs : w.support.toFinset = c.support.toFinset) (hl : w.length + 1 = c.length)
    (he : keepEdges B w ⊆ keepEdges B c) :
    b ∉ B ∧ keepEdges B w = keepEdges B c := by
  have hp := count_path hw B hi
  have hc' := count_cycle hc B hi
  have hle := card_le_card he
  rw [hs, if_pos ha] at hp
  have hb : b ∉ B := by
    intro hb
    rw [if_pos hb] at hp
    omega
  rw [if_neg hb] at hp
  exact ⟨hb, eq_of_subset_of_card_le he (by omega)⟩

private theorem spanning_cycle_keeps_edges {a v : V} {w : G.Walk a a} {c : G.Walk v v}
    (hw : w.IsCycle) (hc : c.IsCycle) (B : Finset V)
    (hi : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hs : w.support.toFinset = c.support.toFinset) (hl : w.length = c.length)
    (he : keepEdges B w ⊆ keepEdges B c) : keepEdges B w = keepEdges B c := by
  have hp := count_cycle hw B hi
  have hc' := count_cycle hc B hi
  rw [hs, hl] at hp
  exact eq_of_subset_of_card_le he (by omega)

end OMA.ChordsCut

namespace OMA.ChordsCubic

open SimpleGraph Finset
open OMA.ChordsCut

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

private theorem keptEdges_sub (B : Finset V) {a b u : V}
    (w : G.Walk a b) (c : G.Walk u u)
    (hbase : ∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y) :
    keepEdges B w ⊆ keepEdges B c := by
  intro e
  induction e using Sym2.ind with
  | h x y =>
    simp only [keepEdges, mem_filter, 𝒜                , offSet_pair,
      ← Walk.adj_toSubgraph_iff_mem_edges]
    rintro ⟨hw, hx, hy⟩
    exact ⟨hbase (w.toSubgraph.adj_sub hw) hx hy, hx, hy⟩

private theorem odd_state_endpoint [DecidableRel G.Adj] {a b : V} {c : G.Walk a a}
    (hc : c.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hB : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hG : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset)
    (hbase : ∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, G.Adj x y) → Odd (G.degree x))
    (p : State G a b c.support.toFinset) :
    Odd (G.degree (head p)) ↔ head p ∈ c.support.toFinset := by
  have hr := state_support_as_finset p hG
  have hpr : head p ∈ c.support.toFinset :=
    (congrArg (fun s : Finset V => head p ∈ s) hr).mp
      (𝒜.mpr                 (state_head_mem p))
  refine ⟨fun _ => hpr, fun _ => ?_⟩
  obtain ⟨w, hw, hs, hl⟩ := walk_of_state p
  have hs' : w.support.toFinset = c.support.toFinset := by
    rw [hs, 𝕔                    , hr]
  have he := (state_from_cycle a c hc).choose_spec.2.2.1
  have hcard := 𝒦                           p.property.1
  rw [hr, he] at hcard
  obtain ⟨hz, hk⟩ := spanning_path_keeps_edges hw hc B ha hB hs' (hl.trans hcard.symm)
    (keptEdges_sub B w c hbase)
  apply hodd _ hz
  by_contra! hnone
  have hnot : ¬w.Nil := by
    have hlen := p.property.2.2.2.1
    exact Walk.not_nil_iff_lt_length.mpr (by omega)
  have hsub : c.toSubgraph.neighborSet (head p) ⊆ w.toSubgraph.neighborSet (head p) := by
    intro y hy
    change c.toSubgraph.Adj (head p) y at hy
    have hyB : y ∉ B := fun hyB => hnone y hyB (c.toSubgraph.adj_sub hy)
    have he' : s(head p, y) ∈ keepEdges B c :=
      mem_filter.mpr ⟨𝒜.mpr                 (Walk.adj_toSubgraph_iff_mem_edges.mp hy),
        (offSet_pair B _ _).mpr ⟨hz, hyB⟩⟩
    rw [← hk] at he'
    exact Walk.adj_toSubgraph_iff_mem_edges.mpr (𝒜.mp                 (mem_filter.mp he').1)
  have hle := 𝓲                  hsub
  rw [hc.ncard_neighborSet_toSubgraph_eq_two (𝒜.mp                 hpr),
    hw.neighborSet_toSubgraph_endpoint hnot, Set.ncard_singleton] at hle
  omega

private theorem chain_in_cycle {a : V} (c : G.Walk a a) :
    c.support.IsChain c.toSubgraph.spanningCoe.Adj := by
  let D := c.toSubgraph.spanningCoe
  have hE : ∀ e ∈ c.edges, e ∈ D.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      exact D.mem_edgeSet.mpr (Walk.adj_toSubgraph_iff_mem_edges.mpr he)
  let w := c.transfer D (fun e he => hE e he)
  have hs : w.support = c.support := Walk.support_transfer _ _
  exact hs ▸ w.isChain_adj_support

private theorem rim_at_most_two {a : V} {c : G.Walk a a} (hc : c.IsCycle)
    {x y z v : V} (hv : v ∈ c.support)
    (hx : c.toSubgraph.Adj v x) (hy : c.toSubgraph.Adj v y) (hz : c.toSubgraph.Adj v z)
    (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  classical
  let D := c.toSubgraph.spanningCoe
  by_contra hyz
  have hsub : ({x,y,z} : Finset V) ⊆ D.neighborFinset v := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact D.mem_neighborFinset _ _ |>.mpr hx
    · exact D.mem_neighborFinset _ _ |>.mpr hy
    · exact D.mem_neighborFinset _ _ |>.mpr hz
  have hn := card_le_card hsub
  have hcard : D.degree v = 2 := by
    rw [← D.card_neighborSet_eq_degree, ← 𝓂                       ]
    exact hc.ncard_neighborSet_toSubgraph_eq_two hv
  rw [D.card_neighborFinset_eq_degree, hcard] at hn
  simpa [hxy, hxz, hyz] using hn

private theorem snd_from_support {a u v : V} {w : G.Walk a a} {xs : List V}
    (h : w.support = u :: v :: xs) : w.snd = v := by
  cases w with
  | nil => simp at h
  | @cons _ y _ hadj p =>
    rw [Walk.support_cons, ← p.cons_tail_support] at h
    simpa [Walk.snd_cons] using (𝓔             (𝓔             h).2).1

/-- In the spanning case, the two distinct closing states give distinct cycles through the fixed edge. -/
private theorem second_cycle [DecidableRel G.Adj] {a : V} {c : G.Walk a a}
    (hc : c.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hB : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hG : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset)
    (hbase : ∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, G.Adj x y) → Odd (G.degree x)) :
    ∃ d : G.Walk a a, d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a c.snd ∧ d.toSubgraph ≠ c.toSubgraph := by
  classical
  let R := c.support.toFinset
  obtain ⟨p, hp, hpR, hcard, hpVal⟩ := state_from_cycle a c hc
  have hr : 3 ≤ R.card := hcard.symm ▸ hc.three_le_length
  obtain ⟨q, hqp, hq⟩ := exists_second_closure hr
    (odd_state_endpoint hc B ha hB hG hbase hodd) p hp
  obtain ⟨d, hd, _, hdS⟩ := cycle_of_closure q hq
  have hqR := state_support_as_finset q hG
  have hds : d.support.toFinset = R := by
    rw [hdS, 𝕕                 , hqR, insert_eq_of_mem]
    exact hqR ▸ 𝒜.mpr                 (anchor_in_state q)
  obtain ⟨xs, hxs⟩ := q.property.2.2.1
  have hrev : d.reverse.support = a :: c.snd :: (xs.reverse ++ [a]) := by
    simp [Walk.support_reverse, hdS, hxs]
  have hfix := d.reverse.toSubgraph_adj_snd hd.reverse.not_nil
  rw [snd_from_support hrev, Walk.toSubgraph_reverse] at hfix
  refine ⟨d, hd, hds, hfix, ?_⟩
  intro heq
  let D := c.toSubgraph.spanningCoe
  have hpC : p.val.IsChain D.Adj := by
    rw [hpVal]
    simpa only [D, Walk.toSubgraph_reverse] using (chain_in_cycle c.reverse).tail
  have hqC : q.val.IsChain D.Adj := by
    have h := chain_in_cycle d
    rw [heq, hdS] at h
    exact h.tail
  let P : State D a c.snd R := ⟨p.val,p.property.1,hpC,p.property.2.2⟩
  let Q : State D a c.snd R := ⟨q.val,q.property.1,hqC,q.property.2.2⟩
  have hdeg v (hv : v ∈ R) x y z (_ : x ∈ R) (_ : y ∈ R) (_ : z ∈ R)
      (hx : D.Adj v x) (hy : D.Adj v y) (hz : D.Adj v z) (hxy : x ≠ y) (hxz : x ≠ z) :
      y = z := rim_at_most_two hc (𝒜.mp                 hv) hx hy hz hxy hxz
  have hPQ : Q = P := state_unique_on_support hdeg P Q hpR
    (fun v hv => hqR ▸ 𝒜.mpr                 hv)
  exact hqp (Subtype.ext (congrArg (fun t : State D a c.snd R => t.val) hPQ))

end OMA.ChordsCubic

namespace OMA.ChordsAttachments

open SimpleGraph Finset OMA.S_opg_chords_of_longest_cycles

variable {V : Type} [Fintype V] [DecidableEq V]

private def attachment (G : SimpleGraph V) (R : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ (x ∈ R ∧ y ∈ R)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem attachment_le (G : SimpleGraph V) (R : Finset V) : attachment G R ≤ G :=
  fun _ _ h => h.1

private def rim {G : SimpleGraph V} {u : V} (c : G.Walk u u) : SimpleGraph V :=
  c.toSubgraph.spanningCoe

private theorem rim_degree {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    {x : V} (hx : x ∈ c.support) [DecidableRel (rim c).Adj] : (rim c).degree x = 2 := by
  rw [← (rim c).card_neighborSet_eq_degree, ← 𝓂                       ]
  exact hc.ncard_neighborSet_toSubgraph_eq_two hx

private theorem rim_card {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.toFinset.card = c.length := by
  have he : c.support.tail.toFinset = c.support.toFinset := by
    ext x
    simp only [𝒜                ]
    rw [← c.cons_tail_support, 𝒽            ]
    exact ⟨Or.inr, fun h => h.elim (fun h => h ▸ c.end_mem_tail_support hc.not_nil) id⟩
  rw [← he, 𝒦                           hc.support_nodup, 𝔢               , Walk.length_support]
  omega

private theorem attachment_degree {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hreg : G.IsRegularOfDegree 3)
    {x : V} (hx : x ∈ c.support) [DecidableRel (attachment G c.support.toFinset).Adj] :
    (attachment G c.support.toFinset).degree x ≤ 1 := by
  classical
  let D := rim c
  let A := attachment G c.support.toFinset
  have hd : D ≤ G := c.toSubgraph.spanningCoe_le
  have ha : A ≤ G := attachment_le G _
  have hdis : Disjoint (D.neighborFinset x) (A.neighborFinset x) := by
    refine 𝒷.mpr                    fun y hy hz => ?_
    have hy' : c.toSubgraph.Adj x y := (D.mem_neighborFinset x y).mp hy
    exact ((A.mem_neighborFinset x y).mp hz).2
      ⟨𝒜.mpr                 hx, 𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph hy'.symm)⟩
  have hsub : D.neighborFinset x ∪ A.neighborFinset x ⊆ G.neighborFinset x := by
    intro y hy
    simp only [𝓘               , mem_neighborFinset] at hy ⊢
    exact hy.elim (fun h => hd h) (fun h => ha h)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis, D.card_neighborFinset_eq_degree,
    A.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree,
    rim_degree hc hx, hreg x] at hcard
  change A.degree x ≤ 1
  omega

/-- Every component with an outside vertex has at least three attachments to the cycle. -/
private theorem three_attachments {G : SimpleGraph V} (hk : IsKConnected G 3)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) {x : V} (hx : x ∉ c.support)
    [DecidablePred fun v => (attachment G c.support.toFinset).Reachable x v] :
    3 ≤ (c.support.toFinset.filter fun v => (attachment G c.support.toFinset).Reachable x v).card := by
  classical
  let R := c.support.toFinset
  let A := attachment G R
  let T := R.filter fun v => A.Reachable x v
  change 3 ≤ T.card
  by_contra! hT
  have hR : 3 ≤ R.card := (rim_card hc).symm ▸ hc.three_le_length
  obtain ⟨z, hzR, hzT⟩ : ∃ z ∈ R, z ∉ T := by
    by_contra! hall
    have hle : R.card ≤ T.card := card_le_card hall
    omega
  have hxT : x ∉ T := fun h => hx (𝒜.mp                 (mem_filter.mp h).1)
  let U := (↑T : Set V)ᶜ
  obtain ⟨p⟩ := (hk.2 T hT).preconnected (⟨x, hxT⟩ : U) (⟨z, hzT⟩ : U)
  have hstay {v w : U} (q : (G.induce U).Walk v w)
      (hv : A.Reachable x v.1) : A.Reachable x w.1 := by
    induction q with
    | nil => exact hv
    | @cons v y w hvy _ ih =>
      have hvR : v.1 ∉ R := fun h => v.2 (mem_filter.mpr ⟨h, hv⟩)
      exact ih (hv.trans (show A.Adj v.1 y.1 from ⟨hvy, fun h => hvR h.1⟩).reachable)
  exact hzT (mem_filter.mpr ⟨hzR, hstay p .rfl⟩)

private theorem outside_path {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hreg : G.IsRegularOfDegree 3)
    {a b : V} (ha : a ∈ c.support) (hb : b ∈ c.support) (hab : a ≠ b)
    (hreach : (attachment G c.support.toFinset).Reachable a b) :
    ∃ p : G.Walk a b, p.IsPath ∧ 1 < p.length ∧
      (∀ x ∈ p.support, x ∈ c.support → x = a ∨ x = b) ∧
      ∀ x ∈ p.support, (attachment G c.support.toFinset).Reachable a x := by
  classical
  let A := attachment G c.support.toFinset
  obtain ⟨w⟩ := hreach
  let q : A.Walk a b := w.toPath
  have hq : q.IsPath := w.toPath.property
  let f := Hom.ofLE (attachment_le G c.support.toFinset)
  let p := q.map f
  have hs : p.support = q.support := by simp [p, f, Walk.support_map]
  refine ⟨p, hq.map 𝓓                    , ?_, ?_, ?_⟩
  · have hnot : ¬ q.Nil := fun hn => hab hn.eq
    have hne : ¬ A.Adj a b := fun h => h.2 ⟨𝒜.mpr                 ha, 𝒜.mpr                 hb⟩
    have hpos : 0 < q.length := Walk.not_nil_iff_lt_length.mp hnot
    change 1 < (q.map f).length
    rw [Walk.length_map]
    by_contra! hlen
    exact hne (Walk.exists_length_eq_one_iff.mp ⟨q, by omega⟩)
  · intro x hx hxR
    rw [hs, Walk.mem_support_iff_exists_getVert] at hx
    obtain ⟨i, rfl, hi⟩ := hx
    by_cases h0 : i = 0
    · subst i
      exact Or.inl (q.getVert_zero)
    by_cases hend : i = q.length
    · subst i
      exact Or.inr q.getVert_length
    have hd := hq.ncard_neighborSet_toSubgraph_internal_eq_two h0 (by omega : i < q.length)
    have hsub : q.toSubgraph.neighborSet (q.getVert i) ⊆ A.neighborSet (q.getVert i) :=
      fun _ hh => q.toSubgraph.adj_sub hh
    have hle := 𝓲                  hsub
    rw [hd] at hle
    change 2 ≤ 𝔫        (A.neighborSet (q.getVert i)) at hle
    rw [𝓂                       , A.card_neighborSet_eq_degree] at hle
    have hdeg := attachment_degree hc hreg hxR
    change A.degree (q.getVert i) ≤ 1 at hdeg
    omega
  · intro x hx
    rw [hs] at hx
    exact ⟨q.takeUntil x hx⟩

/-- Two attachments in the same component cannot be consecutive on a longest cycle. -/
private theorem consecutive_attachments {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u} (hc : IsLongestCycle c) (hreg : G.IsRegularOfDegree 3)
    {a b : V} (hab : c.toSubgraph.Adj a b) :
    ¬ (attachment G c.support.toFinset).Reachable a b := by
  intro hreach
  have ha := Walk.mem_support_of_adj_toSubgraph hab
  have hb := Walk.mem_support_of_adj_toSubgraph hab.symm
  have hne := (c.toSubgraph.adj_sub hab).ne
  obtain ⟨q, hq, hql, hqR, _⟩ := outside_path hc.1 hreg ha hb hne hreach
  let d := c.rotate a ha
  have hd : d.IsCycle := hc.1.rotate ha
  have hdt : d.toSubgraph = c.toSubgraph := c.toSubgraph_rotate ha
  obtain ⟨e, he, heb, het⟩ := hd.exists_isCycle_snd_verts_eq
    (show d.toSubgraph.Adj a b from hdt.symm ▸ hab)
  have hec : e.support.toFinset = c.support.toFinset := by
    ext v
    simp only [𝒜                , ← Walk.mem_verts_toSubgraph]
    rw [het, hdt]
  have hel : e.length = c.length := by rw [← rim_card he, hec, rim_card hc.1]
  cases e with
  | nil => exact (he.ne_nil rfl).elim
  | @cons _ z _ haz p =>
    have hzb : z = b := by simpa using heb
    subst z
    have hp : p.IsPath := ((Walk.cons_isCycle_iff p haz).mp he).1
    have hpR : ∀ x ∈ p.support, x ∈ c.support :=
      fun x hx => 𝒜.mp                 (hec ▸ 𝒜.mpr                 (𝒴                    _ hx))
    have hdj : q.support.tail.Disjoint p.support.tail := by
      intro x hx hy
      rcases hqR x (𝓚                    hx) (hpR x (𝓚                    hy)) with rfl | rfl
      · exact (𝒲.mp               (q.cons_tail_support ▸ hq.support_nodup)).1 hx
      · exact (𝒲.mp               (p.cons_tail_support ▸ hp.support_nodup)).1 hy
    have hcyc := hq.isCycle_append hp hdj (Or.inl hql)
    have hlen := hc.2 a (q.append p) hcyc
    rw [Walk.length_append] at hlen
    simp only [Walk.length_cons] at hel
    omega

private noncomputable def attachmentClass (G : SimpleGraph V) (R : Finset V) :
    V → (attachment G R).ConnectedComponent :=
  (attachment G R).connectedComponentMk

/-- Every class occurring on the cycle contains three cycle vertices. -/
private theorem three_in_class {G : SimpleGraph V} (hk : IsKConnected G 3)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hout : ∀ x ∈ c.support, ∃ y, G.Adj x y ∧ y ∉ c.support)
    (x : V) (hx : x ∈ c.support)
    [DecidablePred fun v => attachmentClass G c.support.toFinset v =
      attachmentClass G c.support.toFinset x] :
    3 ≤ (c.support.toFinset.filter fun v => attachmentClass G c.support.toFinset v =
      attachmentClass G c.support.toFinset x).card := by
  classical
  let R := c.support.toFinset
  let A := attachment G R
  obtain ⟨y, hxy, hy⟩ := hout x hx
  have hr : A.Reachable y x := (show A.Adj y x from
    ⟨hxy.symm, fun h => hy (𝒜.mp                 h.1)⟩).reachable
  have hcard := three_attachments hk hc hy
  have he : (R.filter fun v => A.Reachable y v) =
      (R.filter fun v => attachmentClass G R v = attachmentClass G R x) := by
    ext v
    simp only [𝒞                ]
    refine and_congr_right fun _ => ?_
    exact ⟨fun h => ConnectedComponent.sound (h.symm.trans hr),
      fun h => hr.trans (ConnectedComponent.exact h).symm⟩
  rw [← he]
  exact hcard

/-- Chosen paths in different attachment classes have disjoint support. -/
private theorem outside_paths_disjoint {G : SimpleGraph V} (R : Finset V)
    {a b x y : V} {p : G.Walk a x} {q : G.Walk b y}
    (hab : ¬ (attachment G R).Reachable a b)
    (hp : ∀ v ∈ p.support, (attachment G R).Reachable a v)
    (hq : ∀ v ∈ q.support, (attachment G R).Reachable b v) :
    p.support.Disjoint q.support := by
  intro v hv hw
  exact hab ((hp v hv).trans (hq v hw).symm)

end OMA.ChordsAttachments

namespace OMA.ChordsAttachments

open SimpleGraph Finset OMA.ChordsCubic OMA.S_opg_chords_of_longest_cycles

variable {V : Type} [Fintype V] [DecidableEq V]

private def stars (R A : Finset V) (r : V → V) : SimpleGraph V where
  Adj x y := x ∈ R ∧ y ∈ R ∧
    ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A))
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.elim (fun h => h.1 h.2.2) (fun h => h.1 h.2.2)⟩

private theorem stars_not_rim {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u} (hc : IsLongestCycle c) (hreg : G.IsRegularOfDegree 3)
    {A : Finset V} {r : V → V}
    (hreach : ∀ x ∈ c.support.toFinset, (attachment G c.support.toFinset).Reachable x (r x))
    {x y : V} (hs : (stars c.support.toFinset A r).Adj x y) :
    ¬ (rim c).Adj x y := by
  intro hd
  have hd' : c.toSubgraph.Adj x y := hd
  rcases hs.2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact consecutive_attachments hc hreg hd' (hreach _ hs.1)
  · exact consecutive_attachments hc hreg hd'.symm (hreach _ hs.2.1)

/-- Every vertex outside the representatives has one star edge and its two cycle edges. -/
private theorem degree_rim_with_stars {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u} (hc : IsLongestCycle c) (hreg : G.IsRegularOfDegree 3)
    (A : Finset V) (r : V → V)
    (hr : ∀ x ∈ c.support.toFinset, r x ∈ c.support.toFinset ∧ r x ∈ A ∧
      (attachment G c.support.toFinset).Reachable x (r x))
    {x : V} (hx : x ∈ c.support.toFinset) (hxA : x ∉ A)
    [DecidableRel (rim c ⊔ stars c.support.toFinset A r).Adj] :
    (rim c ⊔ stars c.support.toFinset A r).degree x = 3 := by
  classical
  let D := rim c
  let S := stars c.support.toFinset A r
  let H := D ⊔ S
  have hn : H.neighborFinset x = insert (r x) (D.neighborFinset x) := by
    ext y
    simp only [mem_neighborFinset, mem_insert, H, SimpleGraph.sup_adj]
    have hs : S.Adj x y ↔ y = r x := by
      change x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset ∧
        ((x ∉ A ∧ y = r x ∧ y ∈ A) ∨ (y ∉ A ∧ x = r y ∧ x ∈ A)) ↔ y = r x
      obtain ⟨hRx, hAx, _⟩ := hr x hx
      constructor
      · rintro ⟨_, _, h | h⟩
        · exact h.2.1
        · exact (hxA h.2.2).elim
      · rintro rfl
        exact ⟨hx, hRx, Or.inl ⟨hxA, rfl, hAx⟩⟩
    rw [hs, or_comm]
  have hn' : r x ∉ D.neighborFinset x := by
    intro h
    exact stars_not_rim hc hreg (fun v hv => (hr v hv).2.2)
      (show S.Adj x (r x) from ⟨hx, (hr x hx).1, Or.inl ⟨hxA, rfl, (hr x hx).2.1⟩⟩)
      ((D.mem_neighborFinset _ _).mp h)
  change H.degree x = 3
  rw [← H.card_neighborFinset_eq_degree, hn, card_insert_of_notMem hn',
    D.card_neighborFinset_eq_degree, rim_degree hc.1 (𝒜.mp                 hx)]

private theorem first_alternative_cycle {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u} (hc : IsLongestCycle c) (hreg : G.IsRegularOfDegree 3)
    (A : Finset V) (r : V → V) (a : V) (ha : a ∈ A) (haR : a ∈ c.support)
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)
    (hr : ∀ x ∈ c.support.toFinset, r x ∈ c.support.toFinset ∧ r x ∈ A ∧
      (attachment G c.support.toFinset).Reachable x (r x)) :
    let c₀ := c.rotate a haR
    let H := rim c ⊔ stars c.support.toFinset A r
    ∃ d : H.Walk a a, d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a c₀.snd ∧ ∃ x y, d.toSubgraph.Adj x y ∧
        ¬c.toSubgraph.Adj x y := by
  classical
  dsimp only
  let c₀ := c.rotate a haR
  let R := c.support.toFinset
  let H := rim c ⊔ stars R A r
  have hrim : c₀.toSubgraph = c.toSubgraph := c.toSubgraph_rotate haR
  have hE : ∀ e ∈ c₀.edges, e ∈ H.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      apply H.mem_edgeSet.mpr
      have h := Walk.adj_toSubgraph_iff_mem_edges.mpr he
      rw [hrim] at h
      exact Or.inl h
  let d₀ := c₀.transfer H hE
  have hd₀ := (hc.1.rotate haR).transfer hE
  have hd₀Adj (x y : V) : d₀.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
    rw [Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_transfer,
      ← Walk.adj_toSubgraph_iff_mem_edges, hrim]
  have hd₀s : d₀.support.toFinset = R := by
    rw [Walk.support_transfer]
    ext v
    simp only [R, 𝒜                , ← Walk.mem_verts_toSubgraph]
    rw [hrim]
  have hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A := by
    rintro x y (hd | hs) hx
    · exact hA hd hx
    · exact hs.2.2.elim (fun h => (h.1 hx).elim) (fun h => h.1)
  have hG : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ d₀.support.toFinset ∧ y ∈ d₀.support.toFinset := by
    rintro x y (hd | hs)
    · have h : c.toSubgraph.Adj x y := hd
      rw [hd₀s]
      exact ⟨𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph h),
        𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph h.symm)⟩
    · rw [hd₀s]
      exact ⟨hs.1, hs.2.1⟩
  have hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → d₀.toSubgraph.Adj x y := by
    rintro x y (hd | hs) hx hy
    · exact (hd₀Adj _ _).mpr hd
    · exact hs.2.2.elim (fun h => (hy h.2.2).elim) (fun h => (hx h.2.2).elim)
  have hodd x (hx : x ∉ A) (h : ∃ y ∈ A, H.Adj x y) : Odd (H.degree x) := by
    obtain ⟨y, _, hxy⟩ := h
    have hxr := (hG hxy).1
    rw [hd₀s] at hxr
    rw [show H.degree x = 3 from degree_rim_with_stars hc hreg A r hr hxr hx]
    decide
  obtain ⟨d, hd, hds, hda, hne⟩ := second_cycle hd₀ A ha hB hG hbase hodd
  have hdsnd : d₀.snd = c₀.snd := by
    have h₀ : 1 ≤ c₀.length := le_trans (by decide) (hc.1.rotate haR).three_le_length
    have h₁ : 1 ≤ d₀.length := by simpa only [d₀, Walk.length_transfer] using h₀
    apply 𝒿              
    change some (d₀.getVert 1) = some (c₀.getVert 1)
    rw [d₀.getVert_eq_support_getElem? h₁, c₀.getVert_eq_support_getElem? h₀,
      Walk.support_transfer]
  refine ⟨d, hd, hds.trans hd₀s, hdsnd ▸ hda, ?_⟩
  by_contra! h
  have hle : d.toSubgraph ≤ d₀.toSubgraph := by
    refine (Walk.toSubgraph_le_iff hd.not_nil).mpr ?_
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      exact d₀.mem_edges_toSubgraph.mpr ((Walk.adj_toSubgraph_iff_mem_edges).mp
        ((hd₀Adj x y).mpr (h x y (Walk.adj_toSubgraph_iff_mem_edges.mpr he))))
  have hcount (w : H.Walk a a) (hw : w.IsCycle) :
      w.edges.toFinset.card = w.support.toFinset.card := by
    rw [𝒦                           hw.isTrail.edges_nodup, Walk.length_edges, rim_card hw]
  have he : d.edges.toFinset = d₀.edges.toFinset := by
    refine eq_of_subset_of_card_le ?_ (by rw [hcount d hd, hcount d₀ hd₀, hds])
    intro e he
    exact 𝒜.mpr                 (d₀.mem_edges_toSubgraph.mp
      (Subgraph.edgeSet_mono hle (d.mem_edges_toSubgraph.mpr (𝒜.mp                 he))))
  apply hne
  apply le_antisymm hle
  apply (Walk.toSubgraph_le_iff hd₀.not_nil).mpr
  intro e he'
  exact d.mem_edges_toSubgraph.mpr (𝒜.mp                
    (he.symm ▸ 𝒜.mpr                 he'))

end OMA.ChordsAttachments

namespace OMA.ChordsAttachments

open SimpleGraph Finset OMA.ChordsCubic OMA.ChordsCut

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}

private theorem orient_through_edge {u a b : V} {c : H.Walk u u} (hc : c.IsCycle)
    (he : c.toSubgraph.Adj a b) :
    ∃ d : H.Walk a a, d.IsCycle ∧ d.snd = b ∧ d.toSubgraph = c.toSubgraph := by
  have ha := Walk.mem_support_of_adj_toSubgraph he
  let w := c.rotate a ha
  have hw := hc.rotate ha
  have hsub := c.toSubgraph_rotate ha
  have hb : b ∈ w.toSubgraph.neighborSet a := hsub.symm ▸ he
  rw [hw.neighborSet_toSubgraph_endpoint] at hb
  rcases 𝔜.mp                  hb with hs | hp
  · exact ⟨w, hw, hs.symm, hsub⟩
  · refine ⟨w.reverse, hw.reverse, ?_, (Walk.toSubgraph_reverse w).trans hsub⟩
    rw [𝔈                    ] at hp
    rw [hp, Walk.snd, Walk.penultimate, Walk.getVert_reverse]

private theorem degree_union_three {D E H : SimpleGraph V}
    [DecidableRel D.Adj] [DecidableRel E.Adj] [DecidableRel H.Adj]
    [DecidableRel (D ⊔ E).Adj] (hDH : D ≤ H) (hEH : E ≤ H)
    {x : V} (hd : D.degree x = 2) (he : E.degree x = 2) (hH : H.degree x ≤ 3)
    (hne : D.neighborFinset x ≠ E.neighborFinset x) :
    (D ⊔ E).degree x = 3 := by
  classical
  let J := D ⊔ E
  have hle : J.degree x ≤ H.degree x := degree_le_of_le (sup_le hDH hEH)
  have hDle : D.degree x ≤ J.degree x := degree_le_of_le (show D ≤ J from le_sup_left)
  have hne' : J.degree x ≠ 2 := by
    intro h2
    have hsD : D.neighborFinset x ⊆ J.neighborFinset x := by
      intro y
      simp only [mem_neighborFinset]
      exact fun h => Or.inl h
    have hsE : E.neighborFinset x ⊆ J.neighborFinset x := by
      intro y
      simp only [mem_neighborFinset]
      exact fun h => Or.inr h
    have hD : D.neighborFinset x = J.neighborFinset x :=
      eq_of_subset_of_card_le hsD (by rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hd, h2])
    have hE : E.neighborFinset x = J.neighborFinset x :=
      eq_of_subset_of_card_le hsE (by rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, he, h2])
    exact hne (hD.trans hE.symm)
  change J.degree x = 3
  omega

private theorem spanning_off_set_adj {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    (hc : c.IsCycle) (hd : d.IsCycle) (A : Finset V)
    (hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → c.toSubgraph.Adj x y)
    (hs : d.support.toFinset = c.support.toFinset) {x y : V} (hx : x ∉ A) (hy : y ∉ A) :
    d.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
  have hl : d.length = c.length := by rw [← rim_card hd, ← rim_card hc, hs]
  have he := spanning_cycle_keeps_edges hd hc A hB hs hl (keptEdges_sub A d c hbase)
  have hpair := (offSet_pair A x y).mpr ⟨hx,hy⟩
  simpa only [keepEdges, mem_filter, 𝒜                , hpair, and_true,
    ← Walk.adj_toSubgraph_iff_mem_edges] using
    (show s(x, y) ∈ keepEdges A d ↔ s(x, y) ∈ keepEdges A c from he ▸ Iff.rfl)

private theorem compare_cycle_edges {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    (hc : c.IsCycle) (hd : d.IsCycle) (hs : d.support.toFinset = c.support.toFinset)
    (hle : d.edges.toFinset ⊆ c.edges.toFinset) : d.toSubgraph = c.toSubgraph := by
  have hcount {a : V} (w : H.Walk a a) (hw : w.IsCycle) :
      w.edges.toFinset.card = w.support.toFinset.card := by
    rw [𝒦                           hw.isTrail.edges_nodup, Walk.length_edges, rim_card hw]
  have he := eq_of_subset_of_card_le hle (by rw [hcount d hd, hcount c hc, hs])
  apply le_antisymm
  · apply (Walk.toSubgraph_le_iff hd.not_nil).mpr
    intro e hem
    exact c.mem_edges_toSubgraph.mpr (𝒜.mp                 (he ▸ 𝒜.mpr                 hem))
  · apply (Walk.toSubgraph_le_iff hc.not_nil).mpr
    intro e hem
    exact d.mem_edges_toSubgraph.mpr (𝒜.mp                 (he.symm ▸ 𝒜.mpr                 hem))

private theorem second_cycle_through [DecidableRel H.Adj] {u a b : V} {c : H.Walk u u}
    (hc : c.IsCycle) (hab : c.toSubgraph.Adj a b) (B : Finset V) (ha : a ∈ B)
    (hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ B → y ∉ B)
    (hG : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ c.support.toFinset ∧ y ∈ c.support.toFinset)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, H.Adj x y) → Odd (H.degree x)) :
    ∃ d : H.Walk a a, d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a b ∧ d.toSubgraph ≠ c.toSubgraph := by
  obtain ⟨e, he, hes, het⟩ := orient_through_edge hc hab
  have hR : e.support.toFinset = c.support.toFinset := by
    ext x
    simp only [𝒜                , ← Walk.mem_verts_toSubgraph, het]
  have hG' : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ e.support.toFinset ∧ y ∈ e.support.toFinset := by
    simpa only [hR] using hG
  have hbase' : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ B → y ∉ B → e.toSubgraph.Adj x y := by
    simpa only [het] using hbase
  obtain ⟨d,hd,hds,hda,hne⟩ := second_cycle he B ha hB hG' hbase' hodd
  exact ⟨d, hd, hds.trans hR, hes ▸ hda, fun h => hne (h.trans het.symm)⟩

/-- In the union graph, a new cycle through an added edge improves the original-edge overlap. -/
private theorem increase_overlap [DecidableRel H.Adj] {u v a b : V}
    {c : H.Walk u u} {d : H.Walk v v}
    (hd : d.IsCycle) (B : Finset V) (ha : a ∈ B)
    (hab : d.toSubgraph.Adj a b)
    (hB : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ B → y ∉ B)
    (hG : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ d.support.toFinset ∧ y ∈ d.support.toFinset)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ B → y ∉ B → d.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, H.Adj x y) → Odd (H.degree x))
    (hcover : ∀ ⦃x y : V⦄, H.Adj x y → c.toSubgraph.Adj x y ∨ d.toSubgraph.Adj x y)
    (hshared : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → d.toSubgraph.Adj x y → x ∉ B ∧ y ∉ B) :
    ∃ e : H.Walk a a, e.IsCycle ∧ e.support.toFinset = d.support.toFinset ∧
      e.toSubgraph.Adj a b ∧
      c.edges.toFinset ∩ d.edges.toFinset ⊂ c.edges.toFinset ∩ e.edges.toFinset := by
  obtain ⟨e, he, hes, hab', hne⟩ := second_cycle_through hd hab B ha hB hG hbase hodd
  have hg (x y : V) (hc' : c.toSubgraph.Adj x y) (hd' : d.toSubgraph.Adj x y) :
      e.toSubgraph.Adj x y := by
    obtain ⟨hx, hy⟩ := hshared hc' hd'
    exact (spanning_off_set_adj hd he B hB hbase hes hx hy).mpr hd'
  have hgain : ∃ x y, e.toSubgraph.Adj x y ∧ ¬d.toSubgraph.Adj x y := by
    by_contra! h
    apply hne
    apply compare_cycle_edges hd he hes
    intro f
    induction f using Sym2.ind with
    | h x y =>
      simp only [𝒜                , ← Walk.adj_toSubgraph_iff_mem_edges]
      exact h x y
  obtain ⟨x, y, hexy, hdxy⟩ := hgain
  have hcxy := (hcover (e.toSubgraph.adj_sub hexy)).resolve_right hdxy
  refine ⟨e, he, hes, hab', ssubset_of_subset_of_ne ?_ ?_⟩
  · intro f
    induction f using Sym2.ind with
    | h x y =>
      simp only [mem_inter, 𝒜                , ← Walk.adj_toSubgraph_iff_mem_edges]
      exact fun ⟨hc', hd'⟩ => ⟨hc', hg x y hc' hd'⟩
  · intro heq
    have hmem : s(x, y) ∈ c.edges.toFinset ∩ e.edges.toFinset := by
      simp only [mem_inter, 𝒜                , ← Walk.adj_toSubgraph_iff_mem_edges]
      exact ⟨hcxy, hexy⟩
    rw [← heq] at hmem
    exact hdxy (Walk.adj_toSubgraph_iff_mem_edges.mpr (𝒜.mp                 (mem_inter.mp hmem).2))

private noncomputable def changedReps {u v : V} (A : Finset V)
    (c : H.Walk u u) (d : H.Walk v v) : Finset V := by
  classical
  exact A.filter fun x => ∃ y, d.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x y

/-- Every common edge avoids the changed representatives when none is mixed. -/
private theorem common_edges_avoid_changed {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    {A : Finset V}
    (hmon : ∀ x ∈ A, (∀ y, d.toSubgraph.Adj x y → c.toSubgraph.Adj x y) ∨
      ∀ y, d.toSubgraph.Adj x y → ¬c.toSubgraph.Adj x y)
    {x y : V} (hc : c.toSubgraph.Adj x y) (hd : d.toSubgraph.Adj x y) :
    x ∉ changedReps A c d ∧ y ∉ changedReps A c d := by
  classical
  have h {p q : V} (hp : c.toSubgraph.Adj p q) (hq : d.toSubgraph.Adj p q) :
      p ∉ changedReps A c d := by
    intro hb
    obtain ⟨hpA, t, ht, hnt⟩ := mem_filter.mp hb
    exact (hmon p hpA).elim (fun h => hnt (h t ht)) (fun h => h q hq hp)
  exact ⟨h hc hd, h hc.symm hd.symm⟩

/-- Outside the changed representatives, each rim edge is retained by the second cycle. -/
private theorem rim_edges_away_from_changed {u v : V} {c : H.Walk u u} {d : H.Walk v v}
    (hc : c.IsCycle) (hd : d.IsCycle) (A : Finset V)
    (hA : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → c.toSubgraph.Adj x y)
    (hs : d.support.toFinset = c.support.toFinset)
    {x y : V} (hcx : c.toSubgraph.Adj x y)
    (hx : x ∉ changedReps A c d) (hy : y ∉ changedReps A c d) :
    d.toSubgraph.Adj x y := by
  classical
  have hkeep {p q : V} (h : c.toSubgraph.Adj p q) (hp : p ∈ A)
      (hpB : p ∉ changedReps A c d) : d.toSubgraph.Adj p q := by
    let C := rim c
    let D := rim d
    have hsub : D.neighborFinset p ⊆ C.neighborFinset p := by
      intro t ht
      by_contra ht'
      exact hpB (mem_filter.mpr ⟨hp, t, (D.mem_neighborFinset p t).mp ht,
        fun h => ht' ((C.mem_neighborFinset p t).mpr h)⟩)
    have hpc := Walk.mem_support_of_adj_toSubgraph h
    have hpd : p ∈ d.support :=
      𝒜.mp                 (hs.symm ▸ 𝒜.mpr                 hpc)
    have he : D.neighborFinset p = C.neighborFinset p := by
      refine eq_of_subset_of_card_le hsub ?_
      rw [C.card_neighborFinset_eq_degree, D.card_neighborFinset_eq_degree,
        rim_degree hc hpc, rim_degree hd hpd]
    exact (D.mem_neighborFinset p q).mp (he.symm ▸ (C.mem_neighborFinset p q).mpr h)
  by_cases hxA : x ∈ A
  · exact hkeep hcx hxA hx
  by_cases hyA : y ∈ A
  · exact (hkeep hcx.symm hyA hy).symm
  exact (spanning_off_set_adj hc hd A hA hbase hs hxA hyA).mpr hcx

/-- In the union, a vertex adjacent to a changed representative has degree three. -/
private theorem union_degree_near_changed [DecidableRel H.Adj] {u v : V}
    {c : H.Walk u u} {d : H.Walk v v} (hc : c.IsCycle) (hd : d.IsCycle)
    (A : Finset V)
    (hA : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hdeg : ∀ x ∈ c.support, x ∉ A → H.degree x ≤ 3)
    (hmon : ∀ x ∈ A, (∀ y, d.toSubgraph.Adj x y → c.toSubgraph.Adj x y) ∨
      ∀ y, d.toSubgraph.Adj x y → ¬c.toSubgraph.Adj x y)
    (hs : d.support.toFinset = c.support.toFinset)
    {x y : V} (hy : y ∈ changedReps A c d)
    (hxy : (rim c ⊔ rim d).Adj x y) [DecidableRel (rim c ⊔ rim d).Adj] :
    (rim c ⊔ rim d).degree x = 3 := by
  classical
  let C := rim c
  let D := rim d
  have hyA : y ∈ A := (mem_filter.mp hy).1
  have hcle : C ≤ H := c.toSubgraph.spanningCoe_le
  have hdle : D ≤ H := d.toSubgraph.spanningCoe_le
  have hxA := hA ((sup_le hcle hdle) hxy).symm hyA
  have hxc : x ∈ c.support := by
    rcases hxy with h | h
    · exact Walk.mem_support_of_adj_toSubgraph h
    · exact 𝒜.mp                 (hs ▸ 𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph h))
  have hxd : x ∈ d.support := 𝒜.mp                 (hs.symm ▸ 𝒜.mpr                 hxc)
  have hne : C.neighborFinset x ≠ D.neighborFinset x := by
    intro he
    apply (common_edges_avoid_changed hmon (x := x) (y := y) ?_ ?_).2 hy
    · rcases hxy with h | h
      · exact h
      · exact (C.mem_neighborFinset x y).mp (he.symm ▸ (D.mem_neighborFinset x y).mpr h)
    · rcases hxy with h | h
      · exact (D.mem_neighborFinset x y).mp (he ▸ (C.mem_neighborFinset x y).mpr h)
      · exact h
  exact degree_union_three hcle hdle (rim_degree hc hxc) (rim_degree hd hxd)
    (hdeg x hxc hxA) hne

private theorem mixed_cycle_of_second [DecidableRel H.Adj] {u a b : V} {c : H.Walk u u}
    (hc : c.IsCycle) (A : Finset V)
    (hA : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ A → y ∉ A)
    (hbase : ∀ ⦃x y : V⦄, H.Adj x y → x ∉ A → y ∉ A → c.toSubgraph.Adj x y)
    (hdeg : ∀ x ∈ c.support, x ∉ A → H.degree x ≤ 3)
    (hab : c.toSubgraph.Adj a b)
    (hinit : ∃ (v : V) (d : H.Walk v v), d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      d.toSubgraph.Adj a b ∧ ∃ x y, d.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x y) :
    ∃ (v : V) (d : H.Walk v v), d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      ∃ x ∈ A, ∃ y z, d.toSubgraph.Adj x y ∧ d.toSubgraph.Adj x z ∧
        c.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x z := by
  classical
  let valid := fun dE : Finset (Sym2 V) => ∃ (v : V) (d : H.Walk v v),
    d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
    d.toSubgraph.Adj a b ∧ (∃ x y, d.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x y) ∧
    dE = d.edges.toFinset
  let opts : Finset (Finset (Sym2 V)) := univ.filter valid
  have hopts : opts.Nonempty := by
    obtain ⟨v, d, hd, hs, hf, he⟩ := hinit
    exact ⟨d.edges.toFinset, mem_filter.mpr ⟨mem_univ _, v, d, hd, hs, hf, he, rfl⟩⟩
  let score := fun dE : Finset (Sym2 V) => (c.edges.toFinset ∩ dE).card
  obtain ⟨m, hm, hmax⟩ := exists_max_image opts score hopts
  obtain ⟨v, d, hd, hs, hfix, he, hmE⟩ := (mem_filter.mp hm).2
  by_cases hmixed : ∃ x ∈ A, ∃ y z, d.toSubgraph.Adj x y ∧ d.toSubgraph.Adj x z ∧
      c.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x z
  · exact ⟨v, d, hd, hs, hmixed⟩
  have hmon x (hx : x ∈ A) :
      (∀ y, d.toSubgraph.Adj x y → c.toSubgraph.Adj x y) ∨
        ∀ y, d.toSubgraph.Adj x y → ¬c.toSubgraph.Adj x y := by
    by_cases h : ∃ z, d.toSubgraph.Adj x z ∧ ¬c.toSubgraph.Adj x z
    · obtain ⟨z, hdz, hcz⟩ := h
      exact Or.inr fun y hdy hcy => hmixed ⟨x, hx, y, z, hdy, hdz, hcy, hcz⟩
    · exact Or.inl (by push Not at h; exact h)
  let B := changedReps A c d
  have hBA : B ⊆ A := fun _ h => (mem_filter.mp h).1
  obtain ⟨x, y, hdxy, hcxy⟩ := he
  have hxyA : x ∈ A ∨ y ∈ A := by
    by_contra! h
    exact hcxy (hbase (d.toSubgraph.adj_sub hdxy) h.1 h.2)
  obtain ⟨p, q, hp, hpq, hcpq⟩ :
      ∃ p q, p ∈ B ∧ d.toSubgraph.Adj p q ∧ ¬c.toSubgraph.Adj p q := by
    rcases hxyA with hx | hy
    · exact ⟨x, y, mem_filter.mpr ⟨hx, y, hdxy, hcxy⟩, hdxy, hcxy⟩
    · exact ⟨y, x, mem_filter.mpr ⟨hy, x, hdxy.symm, fun h => hcxy h.symm⟩,
        hdxy.symm, fun h => hcxy h.symm⟩
  let J := rim c ⊔ rim d
  have hcJ : ∀ f ∈ c.edges, f ∈ J.edgeSet := by
    intro f
    induction f using Sym2.ind with
    | h x y => exact fun h => J.mem_edgeSet.mpr (Or.inl (Walk.adj_toSubgraph_iff_mem_edges.mpr h))
  have hdJ : ∀ f ∈ d.edges, f ∈ J.edgeSet := by
    intro f
    induction f using Sym2.ind with
    | h x y => exact fun h => J.mem_edgeSet.mpr (Or.inr (Walk.adj_toSubgraph_iff_mem_edges.mpr h))
  let cJ := c.transfer J hcJ
  let dJ := d.transfer J hdJ
  have hJ : J ≤ H := sup_le c.toSubgraph.spanningCoe_le d.toSubgraph.spanningCoe_le
  have hcJa (x y : V) : cJ.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, cJ, Walk.edges_transfer]
  have hdJa (x y : V) : dJ.toSubgraph.Adj x y ↔ d.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, dJ, Walk.edges_transfer]
  have hB : ∀ ⦃x y : V⦄, J.Adj x y → x ∈ B → y ∉ B :=
    fun _ _ h hx hy => hA (hJ h) (hBA hx) (hBA hy)
  have hG : ∀ ⦃x y : V⦄, J.Adj x y → x ∈ dJ.support.toFinset ∧ y ∈ dJ.support.toFinset := by
    intro x y he
    simp only [dJ, Walk.support_transfer]
    rcases he with he | he
    · have h : c.toSubgraph.Adj x y := he
      rw [hs]
      exact ⟨𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph h),
        𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph h.symm)⟩
    · have h : d.toSubgraph.Adj x y := he
      exact ⟨𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph h),
        𝒜.mpr                 (Walk.mem_support_of_adj_toSubgraph h.symm)⟩
  have hbaseJ : ∀ ⦃x y : V⦄, J.Adj x y → x ∉ B → y ∉ B → dJ.toSubgraph.Adj x y := by
    rintro x y (he | he) hx hy
    · exact (hdJa _ _).mpr (rim_edges_away_from_changed hc hd A hA hbase hs he hx hy)
    · exact (hdJa _ _).mpr he
  have hodd x (_ : x ∉ B) : (∃ y ∈ B, J.Adj x y) → Odd (J.degree x) := by
    rintro ⟨y, hy, hxy⟩
    rw [show J.degree x = 3 from union_degree_near_changed hc hd A hA hdeg hmon hs hy hxy]
    decide
  have hcover : ∀ ⦃x y : V⦄, J.Adj x y → cJ.toSubgraph.Adj x y ∨ dJ.toSubgraph.Adj x y :=
    fun x y h => h.imp (hcJa x y).mpr (hdJa x y).mpr
  have hshared : ∀ ⦃x y : V⦄, cJ.toSubgraph.Adj x y → dJ.toSubgraph.Adj x y → x ∉ B ∧ y ∉ B :=
    fun x y h k => common_edges_avoid_changed hmon ((hcJa x y).mp h) ((hdJa x y).mp k)
  obtain ⟨e, he, hes, hepq, hbetter⟩ := increase_overlap (hd.transfer hdJ) B hp
    ((hdJa p q).mpr hpq) hB hG hbaseJ hodd hcover hshared
  let eH := e.mapLe hJ
  have heH : eH.IsCycle := he.map 𝓓                    
  have hesH : eH.support.toFinset = c.support.toFinset := by
    rw [Walk.support_mapLe_eq_support, hes, Walk.support_transfer, hs]
  have hea (x y : V) : eH.toSubgraph.Adj x y ↔ e.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, eH, Walk.edges_mapLe_eq_edges]
  have hbetter' :
      c.edges.toFinset ∩ d.edges.toFinset ⊂ c.edges.toFinset ∩ eH.edges.toFinset := by
    simpa only [cJ, dJ, eH, Walk.edges_transfer, Walk.edges_mapLe_eq_edges] using hbetter
  have hfixe : eH.toSubgraph.Adj a b := by
    have hmem : s(a, b) ∈ c.edges.toFinset ∩ d.edges.toFinset := by
      simp only [mem_inter, 𝒜                , ← Walk.adj_toSubgraph_iff_mem_edges]
      exact ⟨hab, hfix⟩
    exact Walk.adj_toSubgraph_iff_mem_edges.mpr
      (𝒜.mp                 (mem_inter.mp (hbetter'.1 hmem)).2)
  have hmE' : eH.edges.toFinset ∈ opts :=
    mem_filter.mpr ⟨mem_univ _, p, eH, heH, hesH, hfixe, ⟨p, q, (hea p q).mpr hepq, hcpq⟩, rfl⟩
  have hle := hmax _ hmE'
  exact ((not_lt_of_ge hle) (hmE.symm ▸ card_lt_card hbetter')).elim

/-- Given independent attachment representatives, the star graph has a mixed Hamiltonian cycle. -/
private theorem mixed_auxiliary_cycle {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    {c : G.Walk u u} (hc : OMA.S_opg_chords_of_longest_cycles.IsLongestCycle c)
    (hreg : G.IsRegularOfDegree 3)
    (A : Finset V) (r : V → V) (a : V) (ha : a ∈ A) (haR : a ∈ c.support)
    (hA : ∀ ⦃x y : V⦄, c.toSubgraph.Adj x y → x ∈ A → y ∉ A)
    (hr : ∀ x ∈ c.support.toFinset, r x ∈ c.support.toFinset ∧ r x ∈ A ∧
      (attachment G c.support.toFinset).Reachable x (r x)) :
    let J := rim c ⊔ stars c.support.toFinset A r
    ∃ (v : V) (d : J.Walk v v), d.IsCycle ∧ d.support.toFinset = c.support.toFinset ∧
      ∃ x ∈ A, ∃ y z, d.toSubgraph.Adj x y ∧ d.toSubgraph.Adj x z ∧
        c.toSubgraph.Adj x y ∧ ¬c.toSubgraph.Adj x z := by
  classical
  dsimp only
  let R := c.support.toFinset
  let J := rim c ⊔ stars R A r
  have hE : ∀ e ∈ c.edges, e ∈ J.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | h x y => exact fun h => J.mem_edgeSet.mpr (Or.inl (Walk.adj_toSubgraph_iff_mem_edges.mpr h))
  let w := c.transfer J hE
  have hw := hc.1.transfer hE
  have hwa (x y : V) : w.toSubgraph.Adj x y ↔ c.toSubgraph.Adj x y := by
    simp only [Walk.adj_toSubgraph_iff_mem_edges, w, Walk.edges_transfer]
  have hB : ∀ ⦃x y : V⦄, J.Adj x y → x ∈ A → y ∉ A := by
    rintro x y (hd | hs) hx
    · exact hA hd hx
    · exact hs.2.2.elim (fun h => (h.1 hx).elim) (fun h => h.1)
  have hbase : ∀ ⦃x y : V⦄, J.Adj x y → x ∉ A → y ∉ A → w.toSubgraph.Adj x y := by
    rintro x y (hd | hs) hx hy
    · exact (hwa _ _).mpr hd
    · exact hs.2.2.elim (fun h => (hy h.2.2).elim) (fun h => (hx h.2.2).elim)
  have hdeg x (hx : x ∈ w.support) (hn : x ∉ A) : J.degree x ≤ 3 := by
    have hs : w.support = c.support := Walk.support_transfer _ _
    exact (degree_rim_with_stars hc hreg A r hr (𝒜.mpr                 (hs ▸ hx)) hn).le
  let c₀ := c.rotate a haR
  have hfix := c₀.toSubgraph_adj_snd (hc.1.rotate haR).not_nil
  rw [show c₀.toSubgraph = c.toSubgraph from c.toSubgraph_rotate haR] at hfix
  obtain ⟨q, hq, hqs, hqa, x, y, hxy, hnxy⟩ :=
    first_alternative_cycle hc hreg A r a ha haR hA hr
  have hinit : ∃ (v : V) (d : J.Walk v v), d.IsCycle ∧ d.support.toFinset = w.support.toFinset ∧
      d.toSubgraph.Adj a c₀.snd ∧ ∃ x y, d.toSubgraph.Adj x y ∧ ¬w.toSubgraph.Adj x y := by
    refine ⟨a, q, hq, ?_, hqa, x, y, hxy, fun h => hnxy ((hwa _ _).mp h)⟩
    simpa only [w, Walk.support_transfer] using hqs
  obtain ⟨v, d, hd, hds, x, hx, y, z, hxy, hxz, hwy, hwz⟩ :=
    mixed_cycle_of_second hw A hB hbase hdeg ((hwa _ _).mpr hfix) hinit
  exact ⟨v, d, hd, by simpa only [w, Walk.support_transfer] using hds, x, hx, y, z,
    hxy, hxz, (hwa _ _).mp hwy, fun h => hwz ((hwa _ _).mpr h)⟩

end OMA.ChordsAttachments

theorem chordsCycleRotationProof : OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H1_R1.H2 := by
  intro V _ _ G _ a c hc B ha hB hG hbase hodd
  exact OMA.ChordsCubic.second_cycle hc B ha hB hG hbase hodd


theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R2_H2_R1.H1 :=
  OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H1_R1.main
    chordsIndependentTransversalProof chordsCycleRotationProof
