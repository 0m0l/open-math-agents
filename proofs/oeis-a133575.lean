import OMAStatements.S_oeis_a133575
open Finset renaming mem_filter → 𝒜,mem_compl → 𝒞,mem_univ → 𝒢,univ → 𝒥,mem_image → 𝒦,nonempty_iff_ne_empty → 𝒩,sum_add_distrib → 𝒪,mem_union → 𝒬,sum_add_sum_compl → 𝒯,mem_insert → 𝒰,sum_congr → 𝒳,mem_erase → 𝒴,disjoint_left → 𝒶,not_nonempty_iff_eq_empty → 𝒷,sum_eq_zero → 𝒸,sum_pos → 𝒽,add_sum_erase → 𝒾,mem_of_mem_erase → 𝒿,sum_sub_distrib → 𝓀,ne_of_mem_erase → 𝓁,mem_union_right → 𝓂,mem_insert_self → 𝓃,mul_sum → 𝓅,sum_nonneg → 𝓆,sum_eq_single → 𝓇,mem_insert_of_mem → 𝓈,card_product → 𝓊,card_univ → 𝓋,card_image_of_injective → 𝓌,mem_union_left → 𝓍,mem_toList → 𝓎,mem_coe → 𝓏,single_le_sum → 𝓐,card_add_card_compl → 𝓑,sum_empty → 𝓒,subset_union_left → 𝓓,union_comm → 𝓔,sum_const → 𝓖,mem_singleton → 𝓗,card_union_of_disjoint → 𝓘,sum_biUnion → 𝓛,mem_product → 𝓜,mem_biUnion → 𝓠,card_image_of_injOn → 𝓢,card_erase_of_mem → 𝓣,sum_union → 𝓦,sum_const_zero → 𝓧,min'_le → 𝓩,subset_insert → 𝓪,sum_ite_eq' → 𝓭,lt_inf'_iff → 𝓮,sum_comm → 𝓲,card_pos → 𝓳,inf'_le → 𝓴,singleton_injective → 𝓵,card_sdiff_add_card → 𝓶,sum_compl_add_sum → 𝓷,sum_filter_of_ne → 𝓸,filter_subset → 𝓼,erase_insert → 𝓿,mem_sdiff → 𝔃,min'_mem → 𝔅,card_map → 𝔇,sum_nbij' → 𝔓,sum_le_sum → 𝔔,sum_ite → 𝔖,subset_univ → 𝔗,subset_union_right → 𝔘,ssubset_iff_subset_ne → 𝔙,notMem_empty → 𝔚,mem_singleton_self → 𝔛,mem_map → 𝔜,eq_of_subset_of_card_le → 𝔞,card_singleton → 𝔟,card_lt_card → 𝔡,card_insert_of_notMem → 𝔢,card_filter_le → 𝔣,card_eq_zero → 𝔤,card_eq_one → 𝔥
open Fintype renaming card_fin → 𝒻,card_subtype_compl → 𝓚,card_unique → 𝓫,card_sum → 𝔐,card_fun → 𝔑,card_coe → 𝔒
open Function renaming Injective → 𝓬,Surjective → 𝔏
open Int renaming natCast_dvd_natCast → 𝓻
open List renaming mem_cons → 𝓉,nodup_cons → 𝓙,mem_append → 𝓨,mem_map → 𝓰,mem_toFinset → 𝔄,map_tail → 𝔍,not_mem_nil → 𝔦,mem_cons_self → 𝔧,mem_cons_of_mem → 𝔨
open Matrix renaming single → 𝒱,add_apply → 𝒲,smul_apply → 𝒹,sub_apply → 𝓥,zero_apply → 𝓯,of_apply → 𝓱,single_apply → 𝓾,of → 𝔎
open Nat renaming card_eq_fintype_card → 𝓹,dvd_iff_mod_eq_zero → 𝓺,cast_pos → 𝓽,card → 𝔀,card_coe_set_eq → 𝔂,gcd_dvd_right → 𝔈
open Set renaming mem_singleton_iff → 𝒵,ncard_coe_finset → 𝔁,InjOn → 𝔊


open OMA.S_oeis_a133575
open scoped Classical

namespace OMA.P_oeis_a133575

/-! ## Part 1: Bipartite spanning trees and explicit tree solutions -/

/-- The bipartite simple graph on `Fin m ⊕ Fin n` with edge set `E : Finset (Fin m × Fin n)`. -/
private def toGraph {m n : ℕ} (E : Finset (Fin m × Fin n)) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => (i, j) ∈ E
    | Sum.inr j, Sum.inl i => (i, j) ∈ E
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

private lemma toGraph_adj_inl_inr {m n : ℕ} (E : Finset (Fin m × Fin n)) (i : Fin m) (j : Fin n) :
    (toGraph E).Adj (Sum.inl i) (Sum.inr j) ↔ (i, j) ∈ E := Iff.rfl

private lemma toGraph_adj_inr_inl {m n : ℕ} (E : Finset (Fin m × Fin n)) (i : Fin m) (j : Fin n) :
    (toGraph E).Adj (Sum.inr j) (Sum.inl i) ↔ (i, j) ∈ E := Iff.rfl

private lemma edge_pair_inj {m n : ℕ} :
    𝓬                  (fun e : Fin m × Fin n => s(Sum.inl e.1, Sum.inr e.2)) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · cases h1; cases h2; rfl
  · cases h1

private lemma toGraph_edgeFinset {m n : ℕ} (E : Finset (Fin m × Fin n)) :
    (toGraph E).edgeFinset = E.image (fun e => s(Sum.inl e.1, Sum.inr e.2)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, 𝒦               ,
      Prod.exists]
    cases u with
    | inl i =>
      cases v with
      | inl i' =>
        simp [toGraph]
      | inr j =>
        simp only [toGraph_adj_inl_inr, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, and_false, or_false]
        exact ⟨fun h => ⟨i, j, h, rfl, rfl⟩, fun ⟨i', j', h, hi, hj⟩ => hi ▸ hj ▸ h⟩
    | inr j =>
      cases v with
      | inl i =>
        simp only [toGraph_adj_inr_inl, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, and_false, false_or]
        exact ⟨fun h => ⟨i, j, h, rfl, rfl⟩, fun ⟨i', j', h, hi, hj⟩ => hi ▸ hj ▸ h⟩
      | inr j' =>
        simp [toGraph]

private lemma toGraph_card_edgeFinset {m n : ℕ} (E : Finset (Fin m × Fin n)) :
    (toGraph E).edgeFinset.card = E.card := by
  rw [toGraph_edgeFinset, 𝓌                              _ edge_pair_inj]

private lemma toGraph_isTree_iff_connected_and_card {m n : ℕ} (E : Finset (Fin m × Fin n)) :
    (toGraph E).IsTree ↔ (toGraph E).Connected ∧ E.card + 1 = m + n := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hcard : 𝔀        ↑(toGraph E).edgeSet = E.card := by
    rw [← SimpleGraph.coe_edgeFinset, 𝔂                  , 𝔁                   ,
      toGraph_card_edgeFinset]
  have hv : 𝔀        (Fin m ⊕ Fin n) = m + n := by
    rw [𝓹                       , 𝔐               , 𝒻               , 𝒻               ]
  rw [hcard, hv]

/-- Linear functional associated to a row/column subset pair `(I, J)`. -/
private def wallL {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n))
    (r : Fin m → ℝ) (c : Fin n → ℝ) : ℝ :=
  (∑ i ∈ I, r i) - (∑ j ∈ J, c j)

private lemma wallL_compl {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n))
    (r : Fin m → ℝ) (c : Fin n → ℝ) (hbal : ∑ i, r i = ∑ j, c j) :
    wallL Iᶜ Jᶜ r c = - wallL I J r c := by
  unfold wallL
  have h1 : ∑ i ∈ Iᶜ, r i + ∑ i ∈ I, r i = ∑ i, r i :=
    𝓷                        I r
  have h2 : ∑ j ∈ Jᶜ, c j + ∑ j ∈ J, c j = ∑ j, c j :=
    𝓷                        J c
  linarith

/-- The graph obtained from `toGraph T` by deleting the bipartite edge `e`. -/
private def delEdge {m n : ℕ} (T : Finset (Fin m × Fin n)) (e : Fin m × Fin n) :
    SimpleGraph (Fin m ⊕ Fin n) :=
  (toGraph T).deleteEdges {s(Sum.inl e.1, Sum.inr e.2)}

/-- The row vertices in the `Sum.inl e.1`-component after deleting edge `e` from `toGraph T`. -/
private noncomputable def rowSide {m n : ℕ} (T : Finset (Fin m × Fin n)) (e : Fin m × Fin n) :
    Finset (Fin m) :=
  𝒥.filter           (fun i' => (delEdge T e).Reachable (Sum.inl e.1) (Sum.inl i'))

/-- The column vertices in the `Sum.inl e.1`-component after deleting edge `e` from `toGraph T`. -/
private noncomputable def colSide {m n : ℕ} (T : Finset (Fin m × Fin n)) (e : Fin m × Fin n) :
    Finset (Fin n) :=
  𝒥.filter           (fun j' => (delEdge T e).Reachable (Sum.inl e.1) (Sum.inr j'))

private lemma mem_rowSide_self {m n : ℕ} (T : Finset (Fin m × Fin n)) (e : Fin m × Fin n) :
    e.1 ∈ rowSide T e := by
  simp [rowSide]

private lemma not_reachable_across_tree_edge {m n : ℕ} {T : Finset (Fin m × Fin n)}
    (hT : (toGraph T).IsTree) {e : Fin m × Fin n} (he : e ∈ T) :
    ¬ (delEdge T e).Reachable (Sum.inl e.1) (Sum.inr e.2) := by
  have hadj : (toGraph T).Adj (Sum.inl e.1) (Sum.inr e.2) := he
  have hbr : (toGraph T).IsBridge s(Sum.inl e.1, Sum.inr e.2) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) hadj
  exact SimpleGraph.isBridge_iff.mp hbr

private lemma not_mem_colSide_self {m n : ℕ} {T : Finset (Fin m × Fin n)}
    (hT : (toGraph T).IsTree) {e : Fin m × Fin n} (he : e ∈ T) :
    e.2 ∉ colSide T e := by
  simp only [colSide, 𝒜                , 𝒢              , true_and]
  exact not_reachable_across_tree_edge hT he

/-- Deleting an edge `e` from a tree splits vertices into the `inl e.1`-component and the
`inr e.2`-component. -/
private lemma delEdge_reachable_dichotomy {m n : ℕ} {T : Finset (Fin m × Fin n)}
    (hT : (toGraph T).IsTree) {e : Fin m × Fin n} (he : e ∈ T) (v : Fin m ⊕ Fin n) :
    ((delEdge T e).Reachable (Sum.inl e.1) v ∧ ¬ (delEdge T e).Reachable (Sum.inr e.2) v) ∨
    (¬ (delEdge T e).Reachable (Sum.inl e.1) v ∧ (delEdge T e).Reachable (Sum.inr e.2) v) := by
  have hno := not_reachable_across_tree_edge hT he
  have hdisj : ¬ ((delEdge T e).Reachable (Sum.inl e.1) v ∧
      (delEdge T e).Reachable (Sum.inr e.2) v) := by
    rintro ⟨h1, h2⟩
    exact hno (h1.trans h2.symm)
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path (Sum.inl e.1) v
  by_cases hmem : s(Sum.inl e.1, Sum.inr e.2) ∈ p.edges
  · right
    have hreach : (delEdge T e).Reachable (Sum.inr e.2) v := by
      cases p with
      | nil => simp at hmem
      | @cons _ w _ hadj rest =>
        simp only [SimpleGraph.Walk.edges_cons, 𝓉            ] at hmem
        have hnot_rest : s(Sum.inl e.1, Sum.inr e.2) ∉ rest.edges := by
          intro hre
          have hsup : Sum.inl e.1 ∈ rest.support :=
            SimpleGraph.Walk.fst_mem_support_of_mem_edges rest hre
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, 𝓙              ] at hnd
          exact hnd.1 hsup
        rcases hmem with hhead | htail
        · rw [Sym2.eq_iff] at hhead
          rcases hhead with ⟨_, hw⟩ | ⟨_, hcontra⟩
          · subst hw
            refine ⟨rest.toDeleteEdges {s(Sum.inl e.1, Sum.inr e.2)} ?_⟩
            intro x hx hxs
            rw [𝒵                    ] at hxs
            exact hnot_rest (hxs ▸ hx)
          · cases hcontra
        · exact absurd htail hnot_rest
    exact ⟨fun h1 => hdisj ⟨h1, hreach⟩, hreach⟩
  · left
    have hreach : (delEdge T e).Reachable (Sum.inl e.1) v := by
      refine ⟨p.toDeleteEdges {s(Sum.inl e.1, Sum.inr e.2)} ?_⟩
      intro x hx hxs
      rw [𝒵                    ] at hxs
      exact hmem (hxs ▸ hx)
    exact ⟨hreach, fun h2 => hdisj ⟨hreach, h2⟩⟩

/-- Explicit candidate solution supported on a spanning tree `T`. -/
private noncomputable def treeVal {m n : ℕ} (r : Fin m → ℝ) (c : Fin n → ℝ)
    (T : Finset (Fin m × Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  𝔎         fun i j =>
    if (i, j) ∈ T then wallL (rowSide T (i, j)) (colSide T (i, j)) r c else 0

private lemma treeVal_eq_zero_of_not_mem {m n : ℕ} (r : Fin m → ℝ) (c : Fin n → ℝ)
    (T : Finset (Fin m × Fin n)) {i : Fin m} {j : Fin n} (h : (i, j) ∉ T) :
    treeVal r c T i j = 0 := by
  simp [treeVal, h]

private lemma treeVal_eq_wallL {m n : ℕ} (r : Fin m → ℝ) (c : Fin n → ℝ)
    (T : Finset (Fin m × Fin n)) {i : Fin m} {j : Fin n} (h : (i, j) ∈ T) :
    treeVal r c T i j = wallL (rowSide T (i, j)) (colSide T (i, j)) r c := by
  simp [treeVal, h]

/-- Uniqueness: any matrix supported on a tree `T` with row sums `r` and column sums `c`
equals `treeVal r c T`. -/
private lemma eq_treeVal_of_support_subset {m n : ℕ} {r : Fin m → ℝ} {c : Fin n → ℝ}
    {T : Finset (Fin m × Fin n)} (hT : (toGraph T).IsTree)
    {X : Matrix (Fin m) (Fin n) ℝ}
    (hsupp : ∀ i j, (i, j) ∉ T → X i j = 0)
    (hrow : ∀ i, ∑ j, X i j = r i)
    (hcol : ∀ j, ∑ i, X i j = c j) :
    X = treeVal r c T := by
  ext i j
  by_cases he : (i, j) ∈ T
  · rw [treeVal_eq_wallL _ _ _ he]
    unfold wallL
    set I := rowSide T (i, j)
    set J := colSide T (i, j)
    have hI : i ∈ I := mem_rowSide_self T (i, j)
    have hJ : j ∉ J := not_mem_colSide_self hT he
    have hsame : ∀ i' j', (i', j') ∈ T → (i', j') ≠ (i, j) → (i' ∈ I ↔ j' ∈ J) := by
      intro i' j' hmem hne
      have hadj : (delEdge T (i, j)).Adj (Sum.inl i') (Sum.inr j') := by
        rw [delEdge, SimpleGraph.deleteEdges_adj]
        refine ⟨hmem, ?_⟩
        rw [𝒵                    , Sym2.eq_iff]
        rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · cases h1; cases h2; exact hne rfl
        · cases h1
      simp only [I, J, rowSide, colSide, 𝒜                , 𝒢              , true_and]
      exact ⟨fun hr => hr.trans hadj.reachable, fun hr => hr.trans hadj.symm.reachable⟩
    have hsumI : ∑ i' ∈ I, r i' = X i j + ∑ i' ∈ I, ∑ j' ∈ J, X i' j' := by
      calc ∑ i' ∈ I, r i'
          = ∑ i' ∈ I, ∑ j', X i' j' := by
              refine 𝒳                rfl fun i' _ => (hrow i').symm
        _ = ∑ i' ∈ I, ((∑ j' ∈ J, X i' j') + (∑ j' ∈ Jᶜ, X i' j')) := by
              refine 𝒳                rfl fun i' _ => (𝒯                        J _).symm
        _ = (∑ i' ∈ I, ∑ j' ∈ J, X i' j') + (∑ i' ∈ I, ∑ j' ∈ Jᶜ, X i' j') :=
              𝒪                     
        _ = X i j + ∑ i' ∈ I, ∑ j' ∈ J, X i' j' := by
              have hcross : ∑ i' ∈ I, ∑ j' ∈ Jᶜ, X i' j' = X i j := by
                rw [𝓇                    i]
                · rw [𝓇                    j]
                  · intro j' hj' hne
                    by_cases hmem : (i, j') ∈ T
                    · have : j' ∈ J := (hsame i j' hmem (by simp [hne])).mp hI
                      exact absurd this (𝒞.mp                hj')
                    · exact hsupp i j' hmem
                  · intro hj; exact absurd (𝒞.mpr                hJ) hj
                · intro i' hi' hne
                  refine 𝒸                  fun j' hj' => ?_
                  by_cases hmem : (i', j') ∈ T
                  · have : j' ∈ J := (hsame i' j' hmem (by simp [hne])).mp hi'
                    exact absurd this (𝒞.mp                hj')
                  · exact hsupp i' j' hmem
                · intro hi; exact absurd hI hi
              linarith
    have hsumJ : ∑ j' ∈ J, c j' = ∑ i' ∈ I, ∑ j' ∈ J, X i' j' := by
      calc ∑ j' ∈ J, c j'
          = ∑ j' ∈ J, ∑ i', X i' j' := by
              refine 𝒳                rfl fun j' _ => (hcol j').symm
        _ = ∑ j' ∈ J, ((∑ i' ∈ I, X i' j') + (∑ i' ∈ Iᶜ, X i' j')) := by
              refine 𝒳                rfl fun j' _ => (𝒯                        I _).symm
        _ = (∑ j' ∈ J, ∑ i' ∈ I, X i' j') + (∑ j' ∈ J, ∑ i' ∈ Iᶜ, X i' j') :=
              𝒪                     
        _ = ∑ i' ∈ I, ∑ j' ∈ J, X i' j' := by
              have hzero : ∑ j' ∈ J, ∑ i' ∈ Iᶜ, X i' j' = 0 := by
                refine 𝒸                  fun j' hj' => 𝒸                  fun i' hi' => ?_
                by_cases hmem : (i', j') ∈ T
                · have hne : (i', j') ≠ (i, j) := by
                    intro heq; cases heq; exact hJ hj'
                  have : i' ∈ I := (hsame i' j' hmem hne).mpr hj'
                  exact absurd this (𝒞.mp                hi')
                · exact hsupp i' j' hmem
              rw [hzero, add_zero, 𝓲              ]
    linarith
  · rw [treeVal_eq_zero_of_not_mem _ _ _ he]
    exact hsupp i j he

/-- Every vertex `v ≠ Sum.inl i₀` lies in the `inr j`-component of `delEdge T (i₀, j)` for a
unique neighbor `j` of `i₀` in the tree `T`. -/
private lemma existsUnique_neighbor_row {m n : ℕ} {T : Finset (Fin m × Fin n)}
    (hT : (toGraph T).IsTree) (i₀ : Fin m) {v : Fin m ⊕ Fin n} (hv : v ≠ Sum.inl i₀) :
    ∃! j : Fin n, (i₀, j) ∈ T ∧ ¬ (delEdge T (i₀, j)).Reachable (Sum.inl i₀) v := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path (Sum.inl i₀) v
  cases p with
  | nil => exact absurd rfl hv
  | @cons _ w _ hadj rest =>
    cases w with
    | inl _ => exact False.elim hadj
    | inr j₁ =>
      have hj₁ : (i₀, j₁) ∈ T := hadj
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, 𝓙              ] at hnd
      have hnot_sup : Sum.inl i₀ ∉ rest.support := hnd.1
      refine ⟨j₁, ⟨hj₁, ?_⟩, ?_⟩
      · have hreach : (delEdge T (i₀, j₁)).Reachable (Sum.inr j₁) v := by
          refine ⟨rest.toDeleteEdges {s(Sum.inl i₀, Sum.inr j₁)} ?_⟩
          intro x hx hxs
          rw [𝒵                    ] at hxs
          exact hnot_sup (SimpleGraph.Walk.fst_mem_support_of_mem_edges rest (hxs ▸ hx))
        rcases delEdge_reachable_dichotomy hT hj₁ v with ⟨_, hno⟩ | ⟨hno, _⟩
        · exact absurd hreach hno
        · exact hno
      · rintro j ⟨hj, hnot⟩
        by_contra hne
        have hreach : (delEdge T (i₀, j)).Reachable (Sum.inl i₀) v := by
          refine ⟨(SimpleGraph.Walk.cons hadj rest).toDeleteEdges
            {s(Sum.inl i₀, Sum.inr j)} ?_⟩
          intro x hx hxs
          rw [𝒵                    ] at hxs
          subst hxs
          simp only [SimpleGraph.Walk.edges_cons, 𝓉            ] at hx
          rcases hx with hhead | htail
          · rw [Sym2.eq_iff] at hhead
            rcases hhead with ⟨_, h2⟩ | ⟨h1, _⟩
            · cases h2; exact hne rfl
            · cases h1
          · exact hnot_sup (SimpleGraph.Walk.fst_mem_support_of_mem_edges rest htail)
        exact hnot hreach

/-- Every vertex `v ≠ Sum.inr j₀` lies in the `inl i`-component of `delEdge T (i, j₀)` for a
unique neighbor `i` of `j₀` in the tree `T`. -/
private lemma existsUnique_neighbor_col {m n : ℕ} {T : Finset (Fin m × Fin n)}
    (hT : (toGraph T).IsTree) (j₀ : Fin n) {v : Fin m ⊕ Fin n} (hv : v ≠ Sum.inr j₀) :
    ∃! i : Fin m, (i, j₀) ∈ T ∧ (delEdge T (i, j₀)).Reachable (Sum.inl i) v := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path (Sum.inr j₀) v
  cases p with
  | nil => exact absurd rfl hv
  | @cons _ w _ hadj rest =>
    cases w with
    | inr _ => exact False.elim hadj
    | inl i₁ =>
      have hi₁ : (i₁, j₀) ∈ T := hadj
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, 𝓙              ] at hnd
      have hnot_sup : Sum.inr j₀ ∉ rest.support := hnd.1
      refine ⟨i₁, ⟨hi₁, ?_⟩, ?_⟩
      · refine ⟨rest.toDeleteEdges {s(Sum.inl i₁, Sum.inr j₀)} ?_⟩
        intro x hx hxs
        rw [𝒵                    ] at hxs
        exact hnot_sup (SimpleGraph.Walk.snd_mem_support_of_mem_edges rest (hxs ▸ hx))
      · rintro i ⟨hi, hreach_i⟩
        by_contra hne
        have hreach_j : (delEdge T (i, j₀)).Reachable (Sum.inr j₀) v := by
          refine ⟨(SimpleGraph.Walk.cons hadj rest).toDeleteEdges
            {s(Sum.inl i, Sum.inr j₀)} ?_⟩
          intro x hx hxs
          rw [𝒵                    ] at hxs
          subst hxs
          simp only [SimpleGraph.Walk.edges_cons, 𝓉            ] at hx
          rcases hx with hhead | htail
          · rw [Sym2.eq_iff] at hhead
            rcases hhead with ⟨h1, _⟩ | ⟨h2, _⟩
            · cases h1
            · cases h2; exact hne rfl
          · exact hnot_sup (SimpleGraph.Walk.snd_mem_support_of_mem_edges rest htail)
        rcases delEdge_reachable_dichotomy hT hi v with ⟨_, hno⟩ | ⟨hno, _⟩
        · exact hno hreach_j
        · exact hno hreach_i

/-- `treeVal r c T` satisfies every row sum equation when `∑ i, r i = ∑ j, c j`. -/
private lemma treeVal_row_sum {m n : ℕ} {r : Fin m → ℝ} {c : Fin n → ℝ}
    (hbal : ∑ i, r i = ∑ j, c j) {T : Finset (Fin m × Fin n)} (hT : (toGraph T).IsTree)
    (i₀ : Fin m) :
    ∑ j, treeVal r c T i₀ j = r i₀ := by
  set N := 𝒥.filter           (fun j : Fin n => (i₀, j) ∈ T)
  have h1 : ∑ j, treeVal r c T i₀ j =
      ∑ j ∈ N, ((∑ j' ∈ (colSide T (i₀, j))ᶜ, c j') - (∑ i' ∈ (rowSide T (i₀, j))ᶜ, r i')) := by
    rw [← 𝓸                       (p := fun j => (i₀, j) ∈ T)]
    · refine 𝒳                rfl fun j hj => ?_
      have hmem : (i₀, j) ∈ T := (𝒜.mp                 hj).2
      rw [treeVal_eq_wallL _ _ _ hmem]
      have hc := wallL_compl (rowSide T (i₀, j)) (colSide T (i₀, j)) r c hbal
      unfold wallL at hc ⊢
      linarith
    · intro j _ hne
      by_contra hnot
      exact hne (treeVal_eq_zero_of_not_mem _ _ _ hnot)
  rw [h1, 𝓀                     ]
  have hcol_part : ∑ j ∈ N, ∑ j' ∈ (colSide T (i₀, j))ᶜ, c j' = ∑ j', c j' := by
    rw [← 𝓛                 ]
    · congr 1
      ext j'
      simp only [𝓠                 , 𝒞               , colSide, 𝒜                ,
        𝒢              , true_and, iff_true, N]
      obtain ⟨j, ⟨hj, hnot⟩, _⟩ := existsUnique_neighbor_row hT i₀ (v := Sum.inr j') (by simp)
      exact ⟨j, hj, hnot⟩
    · intro j₁ hj₁ j₂ hj₂ hne
      change Disjoint (colSide T (i₀, j₁))ᶜ (colSide T (i₀, j₂))ᶜ
      rw [𝒶                   ]
      intro j' h1' h2'
      simp only [𝒞               , colSide, 𝒜                , 𝒢              , true_and] at h1' h2'
      obtain ⟨_, _, huniq⟩ := existsUnique_neighbor_row hT i₀ (v := Sum.inr j') (by simp)
      have e1 := huniq j₁ ⟨(𝒜.mp                 hj₁).2, h1'⟩
      have e2 := huniq j₂ ⟨(𝒜.mp                 hj₂).2, h2'⟩
      exact hne (e1.trans e2.symm)
  have hrow_part : ∑ j ∈ N, ∑ i' ∈ (rowSide T (i₀, j))ᶜ, r i' =
      ∑ i' ∈ 𝒥.erase           i₀, r i' := by
    rw [← 𝓛                 ]
    · congr 1
      ext i'
      simp only [𝓠                 , 𝒞               , rowSide, 𝒜                ,
        𝒢              , true_and, 𝒴               , and_true, N]
      constructor
      · rintro ⟨j, _, hnot⟩
        intro heq; subst heq; exact hnot (.refl _)
      · intro hne
        obtain ⟨j, ⟨hj, hnot⟩, _⟩ :=
          existsUnique_neighbor_row hT i₀ (v := Sum.inl i') (by simp [hne])
        exact ⟨j, hj, hnot⟩
    · intro j₁ hj₁ j₂ hj₂ hne
      change Disjoint (rowSide T (i₀, j₁))ᶜ (rowSide T (i₀, j₂))ᶜ
      rw [𝒶                   ]
      intro i' h1' h2'
      simp only [𝒞               , rowSide, 𝒜                , 𝒢              , true_and] at h1' h2'
      have hi'ne : i' ≠ i₀ := by intro heq; subst heq; exact h1' (.refl _)
      obtain ⟨_, _, huniq⟩ :=
        existsUnique_neighbor_row hT i₀ (v := Sum.inl i') (by simp [hi'ne])
      have e1 := huniq j₁ ⟨(𝒜.mp                 hj₁).2, h1'⟩
      have e2 := huniq j₂ ⟨(𝒜.mp                 hj₂).2, h2'⟩
      exact hne (e1.trans e2.symm)
  rw [hcol_part, hrow_part]
  have herase := 𝒾                    𝒥           r (𝒢               i₀)
  linarith

/-- `treeVal r c T` satisfies every column sum equation when `∑ i, r i = ∑ j, c j`. -/
private lemma treeVal_col_sum {m n : ℕ} {r : Fin m → ℝ} {c : Fin n → ℝ}
    (hbal : ∑ i, r i = ∑ j, c j) {T : Finset (Fin m × Fin n)} (hT : (toGraph T).IsTree)
    (j₀ : Fin n) :
    ∑ i, treeVal r c T i j₀ = c j₀ := by
  set N := 𝒥.filter           (fun i : Fin m => (i, j₀) ∈ T)
  have h1 : ∑ i, treeVal r c T i j₀ =
      ∑ i ∈ N, ((∑ i' ∈ rowSide T (i, j₀), r i') - (∑ j' ∈ colSide T (i, j₀), c j')) := by
    rw [← 𝓸                       (p := fun i => (i, j₀) ∈ T)]
    · refine 𝒳                rfl fun i hi => ?_
      rw [treeVal_eq_wallL _ _ _ (𝒜.mp                 hi).2]
      rfl
    · intro i _ hne
      by_contra hnot
      exact hne (treeVal_eq_zero_of_not_mem _ _ _ hnot)
  rw [h1, 𝓀                     ]
  have hrow_part : ∑ i ∈ N, ∑ i' ∈ rowSide T (i, j₀), r i' = ∑ i', r i' := by
    rw [← 𝓛                 ]
    · congr 1
      ext i'
      simp only [𝓠                 , rowSide, 𝒜                , 𝒢              , true_and,
        iff_true, N]
      obtain ⟨i, ⟨hi, hreach⟩, _⟩ := existsUnique_neighbor_col hT j₀ (v := Sum.inl i') (by simp)
      exact ⟨i, hi, hreach⟩
    · intro i₁ hi₁ i₂ hi₂ hne
      change Disjoint (rowSide T (i₁, j₀)) (rowSide T (i₂, j₀))
      rw [𝒶                   ]
      intro i' h1' h2'
      simp only [rowSide, 𝒜                , 𝒢              , true_and] at h1' h2'
      obtain ⟨_, _, huniq⟩ := existsUnique_neighbor_col hT j₀ (v := Sum.inl i') (by simp)
      have e1 := huniq i₁ ⟨(𝒜.mp                 hi₁).2, h1'⟩
      have e2 := huniq i₂ ⟨(𝒜.mp                 hi₂).2, h2'⟩
      exact hne (e1.trans e2.symm)
  have hcol_part : ∑ i ∈ N, ∑ j' ∈ colSide T (i, j₀), c j' =
      ∑ j' ∈ 𝒥.erase           j₀, c j' := by
    rw [← 𝓛                 ]
    · congr 1
      ext j'
      simp only [𝓠                 , colSide, 𝒜                , 𝒢              , true_and,
        𝒴               , and_true, N]
      constructor
      · rintro ⟨i, hi, hreach⟩
        intro heq; subst heq
        exact not_reachable_across_tree_edge hT hi hreach
      · intro hne
        obtain ⟨i, ⟨hi, hreach⟩, _⟩ :=
          existsUnique_neighbor_col hT j₀ (v := Sum.inr j') (by simp [hne])
        exact ⟨i, hi, hreach⟩
    · intro i₁ hi₁ i₂ hi₂ hne
      change Disjoint (colSide T (i₁, j₀)) (colSide T (i₂, j₀))
      rw [𝒶                   ]
      intro j' h1' h2'
      simp only [colSide, 𝒜                , 𝒢              , true_and] at h1' h2'
      have hj'ne : j' ≠ j₀ := by
        intro heq; subst heq
        exact not_reachable_across_tree_edge hT (𝒜.mp                 hi₁).2 h1'
      obtain ⟨_, _, huniq⟩ :=
        existsUnique_neighbor_col hT j₀ (v := Sum.inr j') (by simp [hj'ne])
      have e1 := huniq i₁ ⟨(𝒜.mp                 hi₁).2, h1'⟩
      have e2 := huniq i₂ ⟨(𝒜.mp                 hi₂).2, h2'⟩
      exact hne (e1.trans e2.symm)
  rw [hrow_part, hcol_part]
  have herase := 𝒾                    𝒥           c (𝒢               j₀)
  linarith

/-! ## Part 2: Extreme points correspond bijectively to feasible spanning trees -/

/-- The alternating `±1` perturbation matrix along a walk in a bipartite graph. -/
private def walkDelta {m n : ℕ} {T : Finset (Fin m × Fin n)} :
    ∀ {u v : Fin m ⊕ Fin n}, (toGraph T).Walk u v → Matrix (Fin m) (Fin n) ℝ
  | _, _, .nil => 0
  | .inl i, _, @SimpleGraph.Walk.cons _ _ _ (.inr j) _ _ rest =>
      𝒱             i j (1 : ℝ) + walkDelta rest
  | .inr j, _, @SimpleGraph.Walk.cons _ _ _ (.inl i) _ _ rest =>
      𝒱             i j (-1 : ℝ) + walkDelta rest
  | .inl _, _, @SimpleGraph.Walk.cons _ _ _ (.inl _) _ h _ => False.elim h
  | .inr _, _, @SimpleGraph.Walk.cons _ _ _ (.inr _) _ h _ => False.elim h

private lemma walkDelta_row_sum {m n : ℕ} {T : Finset (Fin m × Fin n)} :
    ∀ {u v : Fin m ⊕ Fin n} (p : (toGraph T).Walk u v) (i : Fin m),
      ∑ j, walkDelta p i j = (if u = Sum.inl i then 1 else 0) - (if v = Sum.inl i then 1 else 0)
  | _, _, .nil, i => by simp [walkDelta]
  | .inl i₁, v, @SimpleGraph.Walk.cons _ _ _ (.inr j₁) _ _ rest, i => by
    simp only [walkDelta, 𝒲               , 𝒪                     ]
    rw [walkDelta_row_sum rest i]
    have hsingle : ∑ j, 𝒱             i₁ j₁ (1 : ℝ) i j = if i₁ = i then 1 else 0 := by
      by_cases hi : i₁ = i
      · subst hi
        rw [𝓇                    j₁]
        · simp [𝒱            ]
        · intro j' _ hne; simp [𝒱            , Ne.symm hne]
        · intro h; exact absurd (𝒢               j₁) h
      · rw [if_neg hi]
        refine 𝒸                  fun j' _ => ?_
        simp [𝒱            , hi]
    rw [hsingle]
    simp [sub_eq_add_neg]
  | .inr j₁, v, @SimpleGraph.Walk.cons _ _ _ (.inl i₁) _ _ rest, i => by
    simp only [walkDelta, 𝒲               , 𝒪                     ]
    rw [walkDelta_row_sum rest i]
    have hsingle : ∑ j, 𝒱             i₁ j₁ (-1 : ℝ) i j = if i₁ = i then -1 else 0 := by
      by_cases hi : i₁ = i
      · subst hi
        rw [𝓇                    j₁]
        · simp [𝒱            ]
        · intro j' _ hne; simp [𝒱            , Ne.symm hne]
        · intro h; exact absurd (𝒢               j₁) h
      · rw [if_neg hi]
        refine 𝒸                  fun j' _ => ?_
        simp [𝒱            , hi]
    rw [hsingle]
    by_cases hi : i₁ = i
    · simp [hi]; ring
    · simp [hi]
  | .inl _, _, @SimpleGraph.Walk.cons _ _ _ (.inl _) _ h _, _ => False.elim h
  | .inr _, _, @SimpleGraph.Walk.cons _ _ _ (.inr _) _ h _, _ => False.elim h

private lemma walkDelta_col_sum {m n : ℕ} {T : Finset (Fin m × Fin n)} :
    ∀ {u v : Fin m ⊕ Fin n} (p : (toGraph T).Walk u v) (j : Fin n),
      ∑ i, walkDelta p i j = (if v = Sum.inr j then 1 else 0) - (if u = Sum.inr j then 1 else 0)
  | _, _, .nil, j => by simp [walkDelta]
  | .inl i₁, v, @SimpleGraph.Walk.cons _ _ _ (.inr j₁) _ _ rest, j => by
    simp only [walkDelta, 𝒲               , 𝒪                     ]
    rw [walkDelta_col_sum rest j]
    have hsingle : ∑ i, 𝒱             i₁ j₁ (1 : ℝ) i j = if j₁ = j then 1 else 0 := by
      by_cases hj : j₁ = j
      · subst hj
        rw [𝓇                    i₁]
        · simp [𝒱            ]
        · intro i' _ hne; simp [𝒱            , Ne.symm hne]
        · intro h; exact absurd (𝒢               i₁) h
      · rw [if_neg hj]
        refine 𝒸                  fun i' _ => ?_
        simp [𝒱            , hj]
    rw [hsingle]
    by_cases hj : j₁ = j <;> simp [hj]
  | .inr j₁, v, @SimpleGraph.Walk.cons _ _ _ (.inl i₁) _ _ rest, j => by
    simp only [walkDelta, 𝒲               , 𝒪                     ]
    rw [walkDelta_col_sum rest j]
    have hsingle : ∑ i, 𝒱             i₁ j₁ (-1 : ℝ) i j = if j₁ = j then -1 else 0 := by
      by_cases hj : j₁ = j
      · subst hj
        rw [𝓇                    i₁]
        · simp [𝒱            ]
        · intro i' _ hne; simp [𝒱            , Ne.symm hne]
        · intro h; exact absurd (𝒢               i₁) h
      · rw [if_neg hj]
        refine 𝒸                  fun i' _ => ?_
        simp [𝒱            , hj]
    rw [hsingle]
    by_cases hj : j₁ = j
    · simp [hj]; ring
    · simp [hj]
  | .inl _, _, @SimpleGraph.Walk.cons _ _ _ (.inl _) _ h _, _ => False.elim h
  | .inr _, _, @SimpleGraph.Walk.cons _ _ _ (.inr _) _ h _, _ => False.elim h

private lemma walkDelta_eq_zero_of_not_mem_edges {m n : ℕ} {T : Finset (Fin m × Fin n)} :
    ∀ {u v : Fin m ⊕ Fin n} (p : (toGraph T).Walk u v) (i : Fin m) (j : Fin n),
      s(Sum.inl i, Sum.inr j) ∉ p.edges → walkDelta p i j = 0
  | _, _, .nil, _, _, _ => rfl
  | .inl i₁, _, @SimpleGraph.Walk.cons _ _ _ (.inr j₁) _ _ rest, i, j, hnot => by
    simp only [SimpleGraph.Walk.edges_cons, 𝓉            , not_or] at hnot
    simp only [walkDelta, 𝒲               ]
    rw [walkDelta_eq_zero_of_not_mem_edges rest i j hnot.2, add_zero]
    have hne : ¬ (i₁ = i ∧ j₁ = j) := by
      rintro ⟨rfl, rfl⟩
      exact hnot.1 rfl
    simp [𝒱            , hne]
  | .inr j₁, _, @SimpleGraph.Walk.cons _ _ _ (.inl i₁) _ _ rest, i, j, hnot => by
    simp only [SimpleGraph.Walk.edges_cons, 𝓉            , not_or] at hnot
    simp only [walkDelta, 𝒲               ]
    rw [walkDelta_eq_zero_of_not_mem_edges rest i j hnot.2, add_zero]
    have hne : ¬ (i₁ = i ∧ j₁ = j) := by
      rintro ⟨rfl, rfl⟩
      exact hnot.1 Sym2.eq_swap
    simp [𝒱            , hne]
  | .inl _, _, @SimpleGraph.Walk.cons _ _ _ (.inl _) _ h _, _, _, _ => False.elim h
  | .inr _, _, @SimpleGraph.Walk.cons _ _ _ (.inr _) _ h _, _, _, _ => False.elim h

private lemma walkDelta_ne_zero_of_isCycle {m n : ℕ} {T : Finset (Fin m × Fin n)}
    {u : Fin m ⊕ Fin n} (p : (toGraph T).Walk u u) (hp : p.IsCycle) :
    walkDelta p ≠ 0 := by
  have hnd := hp.isCircuit.isTrail.edges_nodup
  cases p with
  | nil => exact absurd rfl hp.ne_nil
  | @cons _ w _ hadj rest =>
    simp only [SimpleGraph.Walk.edges_cons, 𝓙              ] at hnd
    cases u with
    | inl i₁ =>
      cases w with
      | inl _ => exact False.elim hadj
      | inr j₁ =>
        intro hzero
        have hval := congr_fun (congr_fun hzero i₁) j₁
        simp only [walkDelta, 𝒲               , 𝓯                , 𝓾                  ,
          and_self, ↓reduceIte] at hval
        rw [walkDelta_eq_zero_of_not_mem_edges rest i₁ j₁ hnd.1] at hval
        norm_num at hval
    | inr j₁ =>
      cases w with
      | inr _ => exact False.elim hadj
      | inl i₁ =>
        intro hzero
        have hval := congr_fun (congr_fun hzero i₁) j₁
        simp only [walkDelta, 𝒲               , 𝓯                , 𝓾                  ,
          and_self, ↓reduceIte] at hval
        have hnot : s(Sum.inl i₁, Sum.inr j₁) ∉ rest.edges := by
          simpa [Sym2.eq_swap] using hnd.1
        rw [walkDelta_eq_zero_of_not_mem_edges rest i₁ j₁ hnot] at hval
        norm_num at hval

/-- The set of feasible spanning trees for marginals `(r, c)`. -/
private noncomputable def feasibleTrees {m n : ℕ} (r : Fin m → ℝ) (c : Fin n → ℝ) :
    Finset (Finset (Fin m × Fin n)) :=
  𝒥.filter           (fun T =>
    (toGraph T).IsTree ∧ ∀ e ∈ T, 0 < treeVal r c T e.1 e.2)

private lemma treeVal_mem_extremePoints {m n : ℕ} {r : Fin m → ℝ} {c : Fin n → ℝ}
    (hbal : ∑ i, r i = ∑ j, c j) {T : Finset (Fin m × Fin n)}
    (hT : T ∈ feasibleTrees r c) :
    treeVal r c T ∈ (TransportationPolytope r c).extremePoints ℝ := by
  simp only [feasibleTrees, 𝒜                , 𝒢              , true_and] at hT
  rcases hT with ⟨hisTree, hpos⟩
  rw [mem_extremePoints]
  refine ⟨⟨?_, treeVal_row_sum hbal hisTree, treeVal_col_sum hbal hisTree⟩, ?_⟩
  · intro i j
    by_cases he : (i, j) ∈ T
    · exact le_of_lt (hpos (i, j) he)
    · rw [treeVal_eq_zero_of_not_mem _ _ _ he]
  · intro Y hY Z hZ hseg
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hsuppY : ∀ i j, (i, j) ∉ T → Y i j = 0 := by
      intro i j he
      have h0 : a * Y i j + b * Z i j = 0 := by
        have := congr_fun (congr_fun hcomb i) j
        simp only [𝒲               , 𝒹                , smul_eq_mul,
          treeVal_eq_zero_of_not_mem _ _ _ he] at this
        exact this
      have h1 : 0 ≤ a * Y i j := mul_nonneg (le_of_lt ha) (hY.1 i j)
      have h2 : 0 ≤ b * Z i j := mul_nonneg (le_of_lt hb) (hZ.1 i j)
      have h3 : a * Y i j = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt ha)
    have hsuppZ : ∀ i j, (i, j) ∉ T → Z i j = 0 := by
      intro i j he
      have h0 : a * Y i j + b * Z i j = 0 := by
        have := congr_fun (congr_fun hcomb i) j
        simp only [𝒲               , 𝒹                , smul_eq_mul,
          treeVal_eq_zero_of_not_mem _ _ _ he] at this
        exact this
      have h1 : 0 ≤ a * Y i j := mul_nonneg (le_of_lt ha) (hY.1 i j)
      have h2 : 0 ≤ b * Z i j := mul_nonneg (le_of_lt hb) (hZ.1 i j)
      have h3 : b * Z i j = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hb)
    exact ⟨eq_treeVal_of_support_subset hisTree hsuppY hY.2.1 hY.2.2,
           eq_treeVal_of_support_subset hisTree hsuppZ hZ.2.1 hZ.2.2⟩

private lemma nonDegenerate_wallL_ne_zero {m n : ℕ} {r : Fin m → ℝ} {c : Fin n → ℝ}
    (hnd : IsNonDegenerate r c) {I : Finset (Fin m)} {J : Finset (Fin n)}
    (h1 : I.Nonempty ∨ J.Nonempty) (h2 : I ≠ 𝒥           ∨ J ≠ 𝒥          ) :
    wallL I J r c ≠ 0 := by
  rcases hnd with ⟨hr, hc, hbal, hsub⟩
  unfold wallL
  by_cases hI : I.Nonempty
  · by_cases hJ : J.Nonempty
    · by_cases hIu : I = 𝒥          
      · subst hIu
        have hJu : J ≠ 𝒥           := h2.resolve_left (not_not.mpr rfl)
        have hcompl : Jᶜ.Nonempty := by
          rw [𝒩                           ]
          intro h; exact hJu (by simpa using congr_arg compl h)
        have hlt : ∑ j ∈ J, c j < ∑ j, c j := by
          have := 𝒯                        J c
          have hpos : 0 < ∑ j ∈ Jᶜ, c j := 𝒽              (fun j _ => hc j) hcompl
          linarith
        linarith
      · by_cases hJu : J = 𝒥          
        · subst hJu
          have hcompl : Iᶜ.Nonempty := by
            rw [𝒩                           ]
            intro h; exact hIu (by simpa using congr_arg compl h)
          have hlt : ∑ i ∈ I, r i < ∑ i, r i := by
            have := 𝒯                        I r
            have hpos : 0 < ∑ i ∈ Iᶜ, r i := 𝒽              (fun i _ => hr i) hcompl
            linarith
          linarith
        · exact sub_ne_zero.mpr (hsub I J hI hIu hJ hJu)
    · rw [𝒷.mp                                hJ, 𝓒               , sub_zero]
      exact ne_of_gt (𝒽              (fun i _ => hr i) hI)
  · have hJ : J.Nonempty := h1.resolve_left hI
    rw [𝒷.mp                                hI, 𝓒               , zero_sub]
    exact neg_ne_zero.mpr (ne_of_gt (𝒽              (fun j _ => hc j) hJ))

private lemma extremePoints_eq_image_feasibleTrees {m n : ℕ} (hm : 0 < m)
    {r : Fin m → ℝ} {c : Fin n → ℝ} (hnd : IsNonDegenerate r c) :
    (((feasibleTrees r c).image (treeVal r c) : Finset (Matrix (Fin m) (Fin n) ℝ)) :
      Set (Matrix (Fin m) (Fin n) ℝ)) =
      (TransportationPolytope r c).extremePoints ℝ := by
  ext X
  rw [𝓏             , 𝒦               ]
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact treeVal_mem_extremePoints hnd.2.2.1 hT
  · intro hX
    have hmemP := hX.1
    set T : Finset (Fin m × Fin n) := 𝒥.filter           (fun e => 0 < X e.1 e.2)
    have hsupp : ∀ i j, (i, j) ∉ T → X i j = 0 := by
      intro i j hnot
      simp only [T, 𝒜                , 𝒢              , true_and, not_lt] at hnot
      exact le_antisymm hnot (hmemP.1 i j)
    have hacyc : (toGraph T).IsAcyclic := by
      intro u p hp
      set D := walkDelta p
      have hDne : D ≠ 0 := walkDelta_ne_zero_of_isCycle p hp
      have hDrow : ∀ i, ∑ j, D i j = 0 := fun i => by
        rw [walkDelta_row_sum p i, sub_self]
      have hDcol : ∀ j, ∑ i, D i j = 0 := fun j => by
        rw [walkDelta_col_sum p j, sub_self]
      have hDsupp : ∀ i j, (i, j) ∉ T → D i j = 0 := by
        intro i j hnot
        refine walkDelta_eq_zero_of_not_mem_edges p i j ?_
        intro hmem
        have hadj : (toGraph T).Adj (Sum.inl i) (Sum.inr j) :=
          SimpleGraph.Walk.adj_of_mem_edges p hmem
        exact hnot hadj
      have hTne : T.Nonempty := by
        by_contra hemp
        rw [𝒷                               ] at hemp
        apply hDne
        ext i j
        exact hDsupp i j (by simp [hemp])
      set mmin : ℝ := T.inf' hTne (fun e => X e.1 e.2)
      have hmmin : 0 < mmin := by
        rw [𝓮                 ]
        intro e he
        exact (𝒜.mp                 he).2
      set M : ℝ := 1 + ∑ i, ∑ j, |D i j|
      have hM : 0 < M := by
        have : 0 ≤ ∑ i, ∑ j, |D i j| :=
          𝓆                 fun i _ => 𝓆                 fun j _ => abs_nonneg _
        linarith
      set ε : ℝ := mmin / (2 * M)
      have hε : 0 < ε := div_pos hmmin (by linarith)
      have hbound : ∀ i j, |ε * D i j| ≤ X i j := by
        intro i j
        by_cases he : (i, j) ∈ T
        · have hle1 : |D i j| ≤ M := by
            have h1 : |D i j| ≤ ∑ j', |D i j'| :=
              𝓐                    (fun j' _ => abs_nonneg (D i j')) (𝒢               j)
            have h2 : (∑ j', |D i j'|) ≤ ∑ i', ∑ j', |D i' j'| :=
              𝓐                    (f := fun i' => ∑ j', |D i' j'|)
                (fun i' _ => 𝓆                 fun j' _ => abs_nonneg _) (𝒢               i)
            linarith
          have hle2 : mmin ≤ X i j := 𝓴              _ he
          rw [abs_mul, abs_of_pos hε]
          calc ε * |D i j| ≤ ε * M := mul_le_mul_of_nonneg_left hle1 (le_of_lt hε)
            _ = mmin / 2 := by dsimp [ε]; field_simp
            _ ≤ mmin := by linarith
            _ ≤ X i j := hle2
        · rw [hDsupp i j he, mul_zero, abs_zero]
          exact hmemP.1 i j
      have hY : X + ε • D ∈ TransportationPolytope r c := by
        refine ⟨?_, ?_, ?_⟩
        · intro i j
          have := (abs_le.mp (hbound i j)).1
          simp only [𝒲               , 𝒹                , smul_eq_mul]
          linarith
        · intro i
          simp only [𝒲               , 𝒹                , smul_eq_mul, 𝒪                     ,
            ← 𝓅             , hDrow, mul_zero, add_zero, hmemP.2.1 i]
        · intro j
          simp only [𝒲               , 𝒹                , smul_eq_mul, 𝒪                     ,
            ← 𝓅             , hDcol, mul_zero, add_zero, hmemP.2.2 j]
      have hZ : X - ε • D ∈ TransportationPolytope r c := by
        refine ⟨?_, ?_, ?_⟩
        · intro i j
          have := (abs_le.mp (hbound i j)).2
          simp only [𝓥               , 𝒹                , smul_eq_mul]
          linarith
        · intro i
          simp only [𝓥               , 𝒹                , smul_eq_mul, 𝓀                     ,
            ← 𝓅             , hDrow, mul_zero, sub_zero, hmemP.2.1 i]
        · intro j
          simp only [𝓥               , 𝒹                , smul_eq_mul, 𝓀                     ,
            ← 𝓅             , hDcol, mul_zero, sub_zero, hmemP.2.2 j]
      have hseg : X ∈ openSegment ℝ (X + ε • D) (X - ε • D) := by
        refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
        ext i j
        simp only [𝒲               , 𝓥               , 𝒹                , smul_eq_mul]
        ring
      have heq := ((mem_extremePoints.mp hX).2 _ hY _ hZ hseg).1
      have h0 : ε • D = 0 := by
        ext i j
        have := congr_fun (congr_fun heq i) j
        simp only [𝒲               , 𝒹                , smul_eq_mul] at this
        simp only [𝒹                , smul_eq_mul, 𝓯                ]
        linarith
      exact hDne ((smul_eq_zero.mp h0).resolve_left (ne_of_gt hε))
    have hconn : (toGraph T).Connected := by
      have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, hm⟩⟩
      refine SimpleGraph.Connected.mk fun u v => ?_
      suffices hall : ∀ w : Fin m ⊕ Fin n, (toGraph T).Reachable (Sum.inl ⟨0, hm⟩) w by
        exact (hall u).symm.trans (hall v)
      by_contra hnotall
      push Not at hnotall
      obtain ⟨w₀, hw₀⟩ := hnotall
      set I : Finset (Fin m) :=
        𝒥.filter           (fun i => (toGraph T).Reachable (Sum.inl ⟨0, hm⟩) (Sum.inl i))
      set J : Finset (Fin n) :=
        𝒥.filter           (fun j => (toGraph T).Reachable (Sum.inl ⟨0, hm⟩) (Sum.inr j))
      have hI0 : ⟨0, hm⟩ ∈ I := by simp [I]
      have hne1 : I.Nonempty ∨ J.Nonempty := Or.inl ⟨⟨0, hm⟩, hI0⟩
      have hne2 : I ≠ 𝒥           ∨ J ≠ 𝒥           := by
        cases w₀ with
        | inl i₀ =>
          left; intro h; apply hw₀
          have : i₀ ∈ I := h ▸ 𝒢               i₀
          exact (𝒜.mp                 this).2
        | inr j₀ =>
          right; intro h; apply hw₀
          have : j₀ ∈ J := h ▸ 𝒢               j₀
          exact (𝒜.mp                 this).2
      have hzero1 : ∀ i ∈ I, ∀ j ∈ Jᶜ, X i j = 0 := by
        intro i hi j hj
        apply hsupp i j
        intro hmem
        have hr : (toGraph T).Reachable (Sum.inl ⟨0, hm⟩) (Sum.inr j) :=
          (𝒜.mp                 hi).2.trans (SimpleGraph.Adj.reachable hmem)
        exact (𝒞.mp                hj) (𝒜.mpr                 ⟨𝒢               j, hr⟩)
      have hzero2 : ∀ i ∈ Iᶜ, ∀ j ∈ J, X i j = 0 := by
        intro i hi j hj
        apply hsupp i j
        intro hmem
        have hr : (toGraph T).Reachable (Sum.inl ⟨0, hm⟩) (Sum.inl i) :=
          (𝒜.mp                 hj).2.trans (SimpleGraph.Adj.reachable hmem)
        exact (𝒞.mp                hi) (𝒜.mpr                 ⟨𝒢               i, hr⟩)
      have hsumI : ∑ i ∈ I, r i = ∑ i ∈ I, ∑ j ∈ J, X i j := by
        calc ∑ i ∈ I, r i
            = ∑ i ∈ I, ∑ j, X i j := 𝒳                rfl fun i _ => (hmemP.2.1 i).symm
          _ = ∑ i ∈ I, ((∑ j ∈ J, X i j) + ∑ j ∈ Jᶜ, X i j) :=
              𝒳                rfl fun i _ => (𝒯                        J _).symm
          _ = (∑ i ∈ I, ∑ j ∈ J, X i j) + ∑ i ∈ I, ∑ j ∈ Jᶜ, X i j := 𝒪                     
          _ = ∑ i ∈ I, ∑ j ∈ J, X i j := by
              rw [𝒸                  fun i hi => 𝒸                  fun j hj => hzero1 i hi j hj,
                add_zero]
      have hsumJ : ∑ j ∈ J, c j = ∑ i ∈ I, ∑ j ∈ J, X i j := by
        calc ∑ j ∈ J, c j
            = ∑ j ∈ J, ∑ i, X i j := 𝒳                rfl fun j _ => (hmemP.2.2 j).symm
          _ = ∑ j ∈ J, ((∑ i ∈ I, X i j) + ∑ i ∈ Iᶜ, X i j) :=
              𝒳                rfl fun j _ => (𝒯                        I _).symm
          _ = (∑ j ∈ J, ∑ i ∈ I, X i j) + ∑ j ∈ J, ∑ i ∈ Iᶜ, X i j := 𝒪                     
          _ = ∑ i ∈ I, ∑ j ∈ J, X i j := by
              rw [𝒸                  fun j hj => 𝒸                  fun i hi => hzero2 i hi j hj,
                add_zero, 𝓲              ]
      have hwall0 : wallL I J r c = 0 := by unfold wallL; linarith
      exact nonDegenerate_wallL_ne_zero hnd hne1 hne2 hwall0
    have hisTree : (toGraph T).IsTree := ⟨hconn, hacyc⟩
    have hXeq : X = treeVal r c T :=
      eq_treeVal_of_support_subset hisTree hsupp hmemP.2.1 hmemP.2.2
    refine ⟨T, ?_, hXeq.symm⟩
    simp only [feasibleTrees, 𝒜                , 𝒢              , true_and]
    refine ⟨hisTree, fun e he => ?_⟩
    rw [← hXeq]
    exact (𝒜.mp                 he).2

private lemma treeVal_injOn_feasibleTrees {m n : ℕ} (r : Fin m → ℝ) (c : Fin n → ℝ) :
    𝔊         (treeVal r c) (feasibleTrees r c : Set (Finset (Fin m × Fin n))) := by
  intro T₁ hT₁ T₂ hT₂ heq
  simp only [𝓏             , feasibleTrees, 𝒜                , 𝒢              , true_and] at hT₁ hT₂
  ext ⟨i, j⟩
  constructor
  · intro h1
    by_contra h2
    have hval := congr_fun (congr_fun heq i) j
    rw [treeVal_eq_zero_of_not_mem _ _ _ h2] at hval
    exact (ne_of_gt (hT₁.2 (i, j) h1)) hval
  · intro h2
    by_contra h1
    have hval := congr_fun (congr_fun heq i) j
    rw [treeVal_eq_zero_of_not_mem _ _ _ h1] at hval
    exact (ne_of_gt (hT₂.2 (i, j) h2)) hval.symm

/-! ## Part 3: Single wall-crossing formula -/

/-- The subset of vertices of `Fin m ⊕ Fin n` corresponding to row set `I` and column set `J`. -/
private def bipartiteVerts {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n)) :
    Set (Fin m ⊕ Fin n) :=
  { v | match v with | Sum.inl i => i ∈ I | Sum.inr j => j ∈ J }

/-- `T` is a spanning tree on the induced bipartite subgraph `K_{I, J}`. -/
private def IsSubTree {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n))
    (T : Finset (Fin m × Fin n)) : Prop :=
  (∀ e ∈ T, e.1 ∈ I ∧ e.2 ∈ J) ∧ ((toGraph T).induce (bipartiteVerts I J)).IsTree

private lemma card_bipartiteVerts {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n)) :
    𝔀        (bipartiteVerts I J) = I.card + J.card := by
  have hfin : (bipartiteVerts I J) =
      ((I.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ J.map ⟨Sum.inr, Sum.inr_injective⟩ :
        Finset (Fin m ⊕ Fin n)) : Set (Fin m ⊕ Fin n)) := by
    ext v
    cases v <;> simp [bipartiteVerts]
  rw [hfin, 𝔂                  , 𝔁                   , 𝓘                            ,
    𝔇              , 𝔇              ]
  rw [𝒶                   ]
  intro v hv1 hv2
  simp only [𝔜             , Function.Embedding.coeFn_mk] at hv1 hv2
  rcases hv1 with ⟨_, _, rfl⟩
  rcases hv2 with ⟨_, _, h⟩
  cases h

private lemma isSubTree_card {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    {T : Finset (Fin m × Fin n)} (hT : IsSubTree I J T) :
    T.card + 1 = I.card + J.card := by
  have htree := (SimpleGraph.isTree_iff_connected_and_card.mp hT.2).2
  rw [card_bipartiteVerts] at htree
  have hedge : 𝔀        ↑((toGraph T).induce (bipartiteVerts I J)).edgeSet = T.card := by
    let f : T → ↑((toGraph T).induce (bipartiteVerts I J)).edgeSet := fun ⟨e, he⟩ =>
      ⟨s(⟨Sum.inl e.1, (hT.1 e he).1⟩, ⟨Sum.inr e.2, (hT.1 e he).2⟩), he⟩
    have hf_inj : 𝓬                  f := by
      rintro ⟨⟨i₁, j₁⟩, h1⟩ ⟨⟨i₂, j₂⟩, h2⟩ heq
      have hsym : s((⟨Sum.inl i₁, (hT.1 _ h1).1⟩ : bipartiteVerts I J),
            (⟨Sum.inr j₁, (hT.1 _ h1).2⟩ : bipartiteVerts I J)) =
          s((⟨Sum.inl i₂, (hT.1 _ h2).1⟩ : bipartiteVerts I J),
            (⟨Sum.inr j₂, (hT.1 _ h2).2⟩ : bipartiteVerts I J)) :=
        congr_arg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨ha, hb⟩ | ⟨ha, _⟩
      · have ha' := congr_arg Subtype.val ha
        have hb' := congr_arg Subtype.val hb
        cases ha'; cases hb'; rfl
      · have ha' := congr_arg Subtype.val ha
        cases ha'
    have hf_surj : 𝔏                   f := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases u with ⟨u, hu⟩
        rcases v with ⟨v, hv⟩
        cases u with
        | inl i =>
          cases v with
          | inl _ => exact False.elim he
          | inr j =>
            refine ⟨⟨(i, j), he⟩, ?_⟩
            apply Subtype.ext; rfl
        | inr j =>
          cases v with
          | inr _ => exact False.elim he
          | inl i =>
            refine ⟨⟨(i, j), he⟩, ?_⟩
            apply Subtype.ext
            exact Sym2.eq_swap
    have hcard := Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
    rw [← hcard, 𝓹                       , 𝔒               ]
  rw [← hedge]
  exact htree

private lemma walk_stays_in_bipartiteVerts {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    {E : Finset (Fin m × Fin n)} (hE : ∀ e ∈ E, e.1 ∈ I ∧ e.2 ∈ J) :
    ∀ {u v : Fin m ⊕ Fin n}, (toGraph E).Walk u v →
      u ∈ bipartiteVerts I J → v ∈ bipartiteVerts I J := by
  intro u v p hu
  induction p with
  | nil => exact hu
  | @cons a b c hadj rest ih =>
    apply ih
    cases a with
    | inl i =>
      cases b with
      | inl _ => exact False.elim hadj
      | inr j => exact (hE (i, j) hadj).2
    | inr j =>
      cases b with
      | inr _ => exact False.elim hadj
      | inl i => exact (hE (i, j) hadj).1

private def walk_induce_of_subset {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    {E : Finset (Fin m × Fin n)} (hE : ∀ e ∈ E, e.1 ∈ I ∧ e.2 ∈ J) :
    ∀ {u v : Fin m ⊕ Fin n} (p : (toGraph E).Walk u v) (hu : u ∈ bipartiteVerts I J),
      ((toGraph E).induce (bipartiteVerts I J)).Walk ⟨u, hu⟩
        ⟨v, walk_stays_in_bipartiteVerts hE p hu⟩
  | _, _, .nil, _ => .nil
  | a, _, @SimpleGraph.Walk.cons _ _ _ b _ hadj rest, hu =>
    have hb : b ∈ bipartiteVerts I J := by
      cases a with
      | inl i =>
        cases b with
        | inl _ => exact False.elim hadj
        | inr j => exact (hE (i, j) hadj).2
      | inr j =>
        cases b with
        | inr _ => exact False.elim hadj
        | inl i => exact (hE (i, j) hadj).1
    @SimpleGraph.Walk.cons _ ((toGraph E).induce (bipartiteVerts I J))
      ⟨a, hu⟩ ⟨b, hb⟩ _ hadj (walk_induce_of_subset hE rest hb)

private def walk_of_induce {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    {E : Finset (Fin m × Fin n)} :
    ∀ {u v : bipartiteVerts I J}, ((toGraph E).induce (bipartiteVerts I J)).Walk u v →
      (toGraph E).Walk u.1 v.1
  | _, _, .nil => .nil
  | _, _, .cons hadj rest => .cons hadj (walk_of_induce rest)

private def walk_mono {m n : ℕ} {E₁ E₂ : Finset (Fin m × Fin n)} (hsub : E₁ ⊆ E₂) :
    ∀ {u v : Fin m ⊕ Fin n}, (toGraph E₁).Walk u v → (toGraph E₂).Walk u v
  | _, _, .nil => .nil
  | a, _, @SimpleGraph.Walk.cons _ _ _ b _ hadj rest =>
    have hadj' : (toGraph E₂).Adj a b := by
      cases a <;> cases b <;> first | exact False.elim hadj | exact hsub hadj
    .cons hadj' (walk_mono hsub rest)

private lemma walk_mono_of_induce_edges {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    {E₁ E₂ : Finset (Fin m × Fin n)} (hsub : E₁ ⊆ E₂)
    {u v : bipartiteVerts I J} (p : ((toGraph E₁).induce (bipartiteVerts I J)).Walk u v) :
    (walk_mono hsub (walk_of_induce p)).edges = p.edges.map (Sym2.map Subtype.val) := by
  induction p with
  | nil => rfl
  | cons hadj rest ih => simp [walk_of_induce, walk_mono, ih]

private lemma walk_mono_of_induce_support {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    {E₁ E₂ : Finset (Fin m × Fin n)} (hsub : E₁ ⊆ E₂)
    {u v : bipartiteVerts I J} (p : ((toGraph E₁).induce (bipartiteVerts I J)).Walk u v) :
    (walk_mono hsub (walk_of_induce p)).support = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons hadj rest ih => simp [walk_of_induce, walk_mono, ih]

private lemma reachable_mono {m n : ℕ} {E₁ E₂ : Finset (Fin m × Fin n)} (hsub : E₁ ⊆ E₂)
    {u v : Fin m ⊕ Fin n} (h : (toGraph E₁).Reachable u v) : (toGraph E₂).Reachable u v :=
  let ⟨p⟩ := h; ⟨walk_mono hsub p⟩

private lemma delEdge_eq_toGraph_erase {m n : ℕ} (E : Finset (Fin m × Fin n)) (e : Fin m × Fin n) :
    delEdge E e = toGraph (E.erase e) := by
  ext u v
  rw [delEdge, SimpleGraph.deleteEdges_adj]
  cases u with
  | inl i =>
    cases v with
    | inl _ => simp [toGraph]
    | inr j =>
      simp only [toGraph_adj_inl_inr, 𝒵                    , Sym2.eq_iff,
        𝒴               , Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false]
      constructor
      · rintro ⟨hmem, hne⟩
        exact ⟨fun heq => hne (by cases heq; exact ⟨rfl, rfl⟩), hmem⟩
      · rintro ⟨hne, hmem⟩
        exact ⟨hmem, fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)⟩
  | inr j =>
    cases v with
    | inr _ => simp [toGraph]
    | inl i =>
      simp only [toGraph_adj_inr_inl, 𝒵                    , Sym2.eq_iff,
        𝒴               , Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_or]
      constructor
      · rintro ⟨hmem, hne⟩
        exact ⟨fun heq => hne (by cases heq; exact ⟨rfl, rfl⟩), hmem⟩
      · rintro ⟨hne, hmem⟩
        exact ⟨hmem, fun ⟨h1, h2⟩ => hne (Prod.ext h2 h1)⟩

/-- Gluing two subtrees `T₁` on `(I, J)` and `T₂` on `(Iᶜ, Jᶜ)` by a bridge edge `e` yields a
spanning tree of `K_{m, n}`. -/
private lemma glue_isTree {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    {T₁ T₂ : Finset (Fin m × Fin n)}
    (hT₁ : IsSubTree I J T₁) (hT₂ : IsSubTree Iᶜ Jᶜ T₂)
    {e : Fin m × Fin n} (he : (e.1 ∈ I ∧ e.2 ∈ Jᶜ) ∨ (e.1 ∈ Iᶜ ∧ e.2 ∈ J)) :
    (toGraph (insert e (T₁ ∪ T₂))).IsTree := by
  have hdisj : Disjoint T₁ T₂ := by
    rw [𝒶                   ]
    intro x hx1 hx2
    exact (𝒞.mp                (hT₂.1 x hx2).1) (hT₁.1 x hx1).1
  have he1 : e ∉ T₁ := by
    intro hmem
    rcases he with ⟨_, hj⟩ | ⟨hi, _⟩
    · exact (𝒞.mp                hj) (hT₁.1 e hmem).2
    · exact (𝒞.mp                hi) (hT₁.1 e hmem).1
  have he2 : e ∉ T₂ := by
    intro hmem
    rcases he with ⟨hi, _⟩ | ⟨_, hj⟩
    · exact (𝒞.mp                (hT₂.1 e hmem).1) hi
    · exact (𝒞.mp                (hT₂.1 e hmem).2) hj
  have hcard1 := isSubTree_card hT₁
  have hcard2 := isSubTree_card hT₂
  have hIm : I.card + Iᶜ.card = m := by
    simp [𝓑                         ]
  have hJn : J.card + Jᶜ.card = n := by
    simp [𝓑                         ]
  have hcard : (insert e (T₁ ∪ T₂)).card + 1 = m + n := by
    rw [𝔢                            (by simp [he1, he2]),
      𝓘                             hdisj]
    omega
  rw [toGraph_isTree_iff_connected_and_card]
  refine ⟨?_, hcard⟩
  have hsub1 : T₁ ⊆ insert e (T₁ ∪ T₂) :=
    𝓪                    _ _ |>.trans' 𝓓                       
  have hsub2 : T₂ ⊆ insert e (T₁ ∪ T₂) :=
    𝓪                    _ _ |>.trans' 𝔘                        
  have he_mem : e ∈ insert e (T₁ ∪ T₂) := 𝓃                      _ _
  have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl e.1⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hreach_e : ∀ w : Fin m ⊕ Fin n,
      (toGraph (insert e (T₁ ∪ T₂))).Reachable (Sum.inl e.1) w := by
    intro w
    have hadj_e : (toGraph (insert e (T₁ ∪ T₂))).Adj (Sum.inl e.1) (Sum.inr e.2) := he_mem
    rcases he with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · by_cases hw : w ∈ bipartiteVerts I J
      · obtain ⟨p⟩ := hT₁.2.connected ⟨Sum.inl e.1, hi⟩ ⟨w, hw⟩
        exact reachable_mono hsub1 ⟨walk_of_induce p⟩
      · have hw2 : w ∈ bipartiteVerts Iᶜ Jᶜ := by
          cases w <;> simp [bipartiteVerts] at hw ⊢ <;> exact hw
        obtain ⟨p⟩ := hT₂.2.connected ⟨Sum.inr e.2, hj⟩ ⟨w, hw2⟩
        exact hadj_e.reachable.trans (reachable_mono hsub2 ⟨walk_of_induce p⟩)
    · by_cases hw : w ∈ bipartiteVerts Iᶜ Jᶜ
      · obtain ⟨p⟩ := hT₂.2.connected ⟨Sum.inl e.1, hi⟩ ⟨w, hw⟩
        exact reachable_mono hsub2 ⟨walk_of_induce p⟩
      · have hw1 : w ∈ bipartiteVerts I J := by
          cases w <;> simp [bipartiteVerts] at hw ⊢ <;> exact hw
        obtain ⟨p⟩ := hT₁.2.connected ⟨Sum.inr e.2, hj⟩ ⟨w, hw1⟩
        exact hadj_e.reachable.trans (reachable_mono hsub1 ⟨walk_of_induce p⟩)
  exact (hreach_e u).symm.trans (hreach_e v)

/-- Walk parity across a single cut: a walk in `toGraph (T₁ ∪ T₂)` cannot cross between
`bipartiteVerts I J` and `bipartiteVerts Iᶜ Jᶜ`. -/
private lemma walk_no_cross_disjoint {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    {T₁ T₂ : Finset (Fin m × Fin n)}
    (h1 : ∀ e ∈ T₁, e.1 ∈ I ∧ e.2 ∈ J) (h2 : ∀ e ∈ T₂, e.1 ∈ Iᶜ ∧ e.2 ∈ Jᶜ) :
    ∀ {u v : Fin m ⊕ Fin n}, (toGraph (T₁ ∪ T₂)).Walk u v →
      (u ∈ bipartiteVerts I J ↔ v ∈ bipartiteVerts I J) := by
  intro u v p
  induction p with
  | nil => rfl
  | @cons a b c hadj rest ih =>
    have hab : a ∈ bipartiteVerts I J ↔ b ∈ bipartiteVerts I J := by
      cases a with
      | inl i =>
        cases b with
        | inl _ => exact False.elim hadj
        | inr j =>
          rcases 𝒬.mp                hadj with hm1 | hm2
          · simp [bipartiteVerts, (h1 _ hm1).1, (h1 _ hm1).2]
          · have hi := 𝒞.mp                (h2 _ hm2).1
            have hj := 𝒞.mp                (h2 _ hm2).2
            simp [bipartiteVerts, hi, hj]
      | inr j =>
        cases b with
        | inr _ => exact False.elim hadj
        | inl i =>
          rcases 𝒬.mp                hadj with hm1 | hm2
          · simp [bipartiteVerts, (h1 _ hm1).1, (h1 _ hm1).2]
          · have hi := 𝒞.mp                (h2 _ hm2).1
            have hj := 𝒞.mp                (h2 _ hm2).2
            simp [bipartiteVerts, hi, hj]
    exact hab.trans ih

/-- A walk in `toGraph (T₁ ∪ T₂)` starting inside `bipartiteVerts I J` uses only edges of `T₁`. -/
private def walk_union_to_left {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    {T₁ T₂ : Finset (Fin m × Fin n)}
    (h1 : ∀ e ∈ T₁, e.1 ∈ I ∧ e.2 ∈ J) (h2 : ∀ e ∈ T₂, e.1 ∈ Iᶜ ∧ e.2 ∈ Jᶜ) :
    ∀ {u v : Fin m ⊕ Fin n}, (toGraph (T₁ ∪ T₂)).Walk u v →
      u ∈ bipartiteVerts I J → (toGraph T₁).Walk u v
  | _, _, .nil, _ => .nil
  | a, _, @SimpleGraph.Walk.cons _ _ _ b _ hadj rest, hu =>
    have hadj1 : (toGraph T₁).Adj a b := by
      cases a with
      | inl i =>
        cases b with
        | inl _ => exact False.elim hadj
        | inr j =>
          rcases 𝒬.mp                hadj with hm1 | hm2
          · exact hm1
          · exact absurd hu (𝒞.mp                (h2 _ hm2).1)
      | inr j =>
        cases b with
        | inr _ => exact False.elim hadj
        | inl i =>
          rcases 𝒬.mp                hadj with hm1 | hm2
          · exact hm1
          · exact absurd hu (𝒞.mp                (h2 _ hm2).2)
    have hb : b ∈ bipartiteVerts I J :=
      (walk_no_cross_disjoint h1 h2 (.cons hadj .nil)).mp hu
    .cons hadj1 (walk_union_to_left h1 h2 rest hb)

/-- For a glued tree `T = insert e (T₁ ∪ T₂)` with `e ∈ I × Jᶜ`, the cut of `e` is `(I, J)`. -/
private lemma glue_rowSide_colSide_bridge {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    {T₁ T₂ : Finset (Fin m × Fin n)}
    (hT₁ : IsSubTree I J T₁) (hT₂ : IsSubTree Iᶜ Jᶜ T₂)
    {e : Fin m × Fin n} (heI : e.1 ∈ I) (heJ : e.2 ∈ Jᶜ) :
    rowSide (insert e (T₁ ∪ T₂)) e = I ∧ colSide (insert e (T₁ ∪ T₂)) e = J := by
  have he_not : e ∉ T₁ ∪ T₂ := by
    simp only [𝒬               , not_or]
    exact ⟨fun h => (𝒞.mp                heJ) (hT₁.1 e h).2,
           fun h => (𝒞.mp                (hT₂.1 e h).1) heI⟩
  have hdel : delEdge (insert e (T₁ ∪ T₂)) e = toGraph (T₁ ∪ T₂) := by
    rw [delEdge_eq_toGraph_erase, 𝓿                   he_not]
  constructor
  · ext i
    simp only [rowSide, 𝒜                , 𝒢              , true_and, hdel]
    constructor
    · rintro ⟨p⟩
      exact (walk_no_cross_disjoint hT₁.1 hT₂.1 p).mp heI
    · intro hi
      obtain ⟨p⟩ := hT₁.2.connected ⟨Sum.inl e.1, heI⟩ ⟨Sum.inl i, hi⟩
      exact reachable_mono 𝓓                        ⟨walk_of_induce p⟩
  · ext j
    simp only [colSide, 𝒜                , 𝒢              , true_and, hdel]
    constructor
    · rintro ⟨p⟩
      exact (walk_no_cross_disjoint hT₁.1 hT₂.1 p).mp heI
    · intro hj
      obtain ⟨p⟩ := hT₁.2.connected ⟨Sum.inl e.1, heI⟩ ⟨Sum.inr j, hj⟩
      exact reachable_mono 𝓓                        ⟨walk_of_induce p⟩

/-- Splitting a tree `T` at an edge `e ∈ T` with `(rowSide T e, colSide T e) = (I, J)` gives
subtrees `T₁` on `(I, J)` and `T₂` on `(Iᶜ, Jᶜ)` with `e ∈ I × Jᶜ` and `T = insert e (T₁ ∪ T₂)`. -/
private lemma split_tree_at_edge {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    {T : Finset (Fin m × Fin n)} (hT : (toGraph T).IsTree) {e : Fin m × Fin n} (he : e ∈ T)
    (hI : rowSide T e = I) (hJ : colSide T e = J) :
    let T₁ := T.filter (fun x => x.1 ∈ I ∧ x.2 ∈ J)
    let T₂ := T.filter (fun x => x.1 ∈ Iᶜ ∧ x.2 ∈ Jᶜ)
    e.1 ∈ I ∧ e.2 ∈ Jᶜ ∧ T = insert e (T₁ ∪ T₂) ∧ IsSubTree I J T₁ ∧ IsSubTree Iᶜ Jᶜ T₂ := by
  intro T₁ T₂
  have heI : e.1 ∈ I := hI ▸ mem_rowSide_self T e
  have heJ : e.2 ∈ Jᶜ := 𝒞.mpr                (hJ ▸ not_mem_colSide_self hT he)
  have hsame : ∀ x ∈ T, x ≠ e → (x.1 ∈ I ↔ x.2 ∈ J) := by
    intro x hx hne
    have hadj : (delEdge T e).Adj (Sum.inl x.1) (Sum.inr x.2) := by
      rw [delEdge_eq_toGraph_erase]
      exact 𝒴.mpr                ⟨hne, hx⟩
    rw [← hI, ← hJ]
    simp only [rowSide, colSide, 𝒜                , 𝒢              , true_and]
    exact ⟨fun hr => hr.trans hadj.reachable, fun hr => hr.trans hadj.symm.reachable⟩
  have hTeq : T = insert e (T₁ ∪ T₂) := by
    ext x
    simp only [𝒰                , 𝒬               , 𝒜                , 𝒞               , T₁, T₂]
    constructor
    · intro hx
      by_cases hxe : x = e
      · exact Or.inl hxe
      · right
        by_cases hx1 : x.1 ∈ I
        · exact Or.inl ⟨hx, hx1, (hsame x hx hxe).mp hx1⟩
        · exact Or.inr ⟨hx, hx1, fun hx2 => hx1 ((hsame x hx hxe).mpr hx2)⟩
    · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption
  have h1sub : ∀ x ∈ T₁, x.1 ∈ I ∧ x.2 ∈ J := fun x hx => (𝒜.mp                 hx).2
  have h2sub : ∀ x ∈ T₂, x.1 ∈ Iᶜ ∧ x.2 ∈ Jᶜ := fun x hx => (𝒜.mp                 hx).2
  have he_not : e ∉ T₁ ∪ T₂ := by
    simp only [𝒬               , not_or]
    exact ⟨fun h => (𝒞.mp                heJ) (h1sub e h).2,
           fun h => (𝒞.mp                (h2sub e h).1) heI⟩
  have hdel : delEdge T e = toGraph (T₁ ∪ T₂) := by
    rw [hTeq, delEdge_eq_toGraph_erase, 𝓿                   he_not]
  have hT₁_tree : IsSubTree I J T₁ := by
    refine ⟨h1sub, ?_, ?_⟩
    · have : Nonempty (bipartiteVerts I J) := ⟨⟨Sum.inl e.1, heI⟩⟩
      refine SimpleGraph.Connected.mk fun u v => ?_
      have hreach_e : ∀ w : bipartiteVerts I J,
          ((toGraph T₁).induce (bipartiteVerts I J)).Reachable ⟨Sum.inl e.1, heI⟩ w := by
        rintro ⟨w, hw⟩
        have hr : (delEdge T e).Reachable (Sum.inl e.1) w := by
          cases w with
          | inl i =>
            have : i ∈ rowSide T e := hI.symm ▸ hw
            exact (𝒜.mp                 this).2
          | inr j =>
            have : j ∈ colSide T e := hJ.symm ▸ hw
            exact (𝒜.mp                 this).2
        rw [hdel] at hr
        obtain ⟨p⟩ := hr
        exact ⟨walk_induce_of_subset h1sub (walk_union_to_left h1sub h2sub p heI) heI⟩
      exact (hreach_e u).symm.trans (hreach_e v)
    · intro u p hp
      have hsub : T₁ ⊆ T := 𝓼                    _ _
      let p' : (toGraph T).Walk u.1 u.1 := walk_mono hsub (walk_of_induce p)
      have hcycle : p'.IsCycle := by
        refine SimpleGraph.Walk.IsCycle.mk (SimpleGraph.Walk.IsCircuit.mk
          (SimpleGraph.Walk.IsTrail.mk ?_) ?_) ?_
        · rw [walk_mono_of_induce_edges]
          exact hp.isCircuit.isTrail.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
        · cases p with
          | nil => exact absurd rfl hp.ne_nil
          | cons _ _ =>
            intro h
            have hs := congr_arg SimpleGraph.Walk.support h
            simp [p', walk_of_induce, walk_mono] at hs
        · rw [walk_mono_of_induce_support, ← 𝔍            ]
          exact hp.support_nodup.map Subtype.val_injective
      exact hT.isAcyclic p' hcycle
  have hT₂_tree : IsSubTree Iᶜ Jᶜ T₂ := by
    refine ⟨h2sub, ?_, ?_⟩
    · have : Nonempty (bipartiteVerts Iᶜ Jᶜ) := ⟨⟨Sum.inr e.2, heJ⟩⟩
      refine SimpleGraph.Connected.mk fun u v => ?_
      have hreach_e : ∀ w : bipartiteVerts Iᶜ Jᶜ,
          ((toGraph T₂).induce (bipartiteVerts Iᶜ Jᶜ)).Reachable ⟨Sum.inr e.2, heJ⟩ w := by
        rintro ⟨w, hw⟩
        have hnot : ¬ (delEdge T e).Reachable (Sum.inl e.1) w := by
          cases w with
          | inl i =>
            have : i ∉ rowSide T e := hI.symm ▸ 𝒞.mp                hw
            simpa [rowSide] using this
          | inr j =>
            have : j ∉ colSide T e := hJ.symm ▸ 𝒞.mp                hw
            simpa [colSide] using this
        have hr : (delEdge T e).Reachable (Sum.inr e.2) w :=
          (delEdge_reachable_dichotomy hT he w).resolve_left (fun h => hnot h.1) |>.2
        rw [hdel] at hr
        obtain ⟨p⟩ := hr
        have h2sub' : ∀ x ∈ T₂, x.1 ∈ Iᶜ ∧ x.2 ∈ Jᶜ := h2sub
        have h1sub' : ∀ x ∈ T₁, x.1 ∈ Iᶜᶜ ∧ x.2 ∈ Jᶜᶜ := by
          intro x hx; simpa using h1sub x hx
        have hcomm : T₁ ∪ T₂ = T₂ ∪ T₁ := 𝓔                 _ _
        rw [hcomm] at p
        exact ⟨walk_induce_of_subset h2sub' (walk_union_to_left h2sub' h1sub' p heJ) heJ⟩
      exact (hreach_e u).symm.trans (hreach_e v)
    · intro u p hp
      have hsub : T₂ ⊆ T := 𝓼                    _ _
      let p' : (toGraph T).Walk u.1 u.1 := walk_mono hsub (walk_of_induce p)
      have hcycle : p'.IsCycle := by
        refine SimpleGraph.Walk.IsCycle.mk (SimpleGraph.Walk.IsCircuit.mk
          (SimpleGraph.Walk.IsTrail.mk ?_) ?_) ?_
        · rw [walk_mono_of_induce_edges]
          exact hp.isCircuit.isTrail.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
        · cases p with
          | nil => exact absurd rfl hp.ne_nil
          | cons _ _ =>
            intro h
            have hs := congr_arg SimpleGraph.Walk.support h
            simp [p', walk_of_induce, walk_mono] at hs
        · rw [walk_mono_of_induce_support, ← 𝔍            ]
          exact hp.support_nodup.map Subtype.val_injective
      exact hT.isAcyclic p' hcycle
  exact ⟨heI, heJ, hTeq, hT₁_tree, hT₂_tree⟩

/-- Helper: in a glued tree `T = insert e (T₁ ∪ T₂)`, a path between two vertices of `V₁` in
`delEdge T e'` (for `e' ∈ T₁`) cannot cross the single bridge `e`, so reachability inside `V₁`
agrees with reachability in `delEdge T₁ e'`. -/
private lemma glue_delEdge_inner_reachable {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    {T₁ T₂ : Finset (Fin m × Fin n)}
    (hT₁ : IsSubTree I J T₁) (hT₂ : IsSubTree Iᶜ Jᶜ T₂)
    {e : Fin m × Fin n} (he : (e.1 ∈ I ∧ e.2 ∈ Jᶜ) ∨ (e.1 ∈ Iᶜ ∧ e.2 ∈ J))
    {e' : Fin m × Fin n} (he' : e' ∈ T₁)
    {u v : Fin m ⊕ Fin n} (hu : u ∈ bipartiteVerts I J) (hv : v ∈ bipartiteVerts I J) :
    (delEdge (insert e (T₁ ∪ T₂)) e').Reachable u v ↔ (delEdge T₁ e').Reachable u v := by
  have h1sub := hT₁.1
  have h2sub := hT₂.1
  have hne : e' ≠ e := by
    intro h; subst h
    rcases he with ⟨_, hj⟩ | ⟨hi, _⟩
    · exact (𝒞.mp                hj) (h1sub _ he').2
    · exact (𝒞.mp                hi) (h1sub _ he').1
  have he'_not2 : e' ∉ T₂ := fun h => (𝒞.mp                (h2sub _ h).1) (h1sub _ he').1
  have hdelT : delEdge (insert e (T₁ ∪ T₂)) e' = toGraph (insert e (T₁.erase e' ∪ T₂)) := by
    rw [delEdge_eq_toGraph_erase]
    congr 1
    ext x
    simp only [𝒴               , 𝒰                , 𝒬               ]
    constructor
    · rintro ⟨hxne, rfl | h1 | h2⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hxne, h1⟩)
      · exact Or.inr (Or.inr h2)
    · rintro (rfl | ⟨hxne, h1⟩ | h2)
      · exact ⟨Ne.symm hne, Or.inl rfl⟩
      · exact ⟨hxne, Or.inr (Or.inl h1)⟩
      · exact ⟨fun h => he'_not2 (h ▸ h2), Or.inr (Or.inr h2)⟩
  rw [hdelT, delEdge_eq_toGraph_erase]
  constructor
  · intro hr
    obtain ⟨p⟩ := hr
    let q := p.toPath
    have hq_edges : s(Sum.inl e.1, Sum.inr e.2) ∉ q.1.edges := by
      intro hmem
      -- Split q along its first occurrence of the bridge edge e: impossible since u, v ∈ V₁
      -- and q.1.edges is Nodup.
      have hflip : ∀ {a b : Fin m ⊕ Fin n} (w : (toGraph (insert e (T₁.erase e' ∪ T₂))).Walk a b),
          w.edges.Nodup →
          (if s(Sum.inl e.1, Sum.inr e.2) ∈ w.edges then
            (a ∈ bipartiteVerts I J ↔ b ∉ bipartiteVerts I J)
           else (a ∈ bipartiteVerts I J ↔ b ∈ bipartiteVerts I J)) := by
        intro a b w hnd
        induction w with
        | nil => simp
        | @cons x y z hadj rest ih =>
          simp only [SimpleGraph.Walk.edges_cons, 𝓙              ] at hnd
          have ih' := ih hnd.2
          have hstep : s(x, y) = s(Sum.inl e.1, Sum.inr e.2) →
              (x ∈ bipartiteVerts I J ↔ y ∉ bipartiteVerts I J) := by
            intro hs
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases he with ⟨hi, hj⟩ | ⟨hi, hj⟩
              · simp [bipartiteVerts, hi, 𝒞.mp                hj]
              · simp [bipartiteVerts, 𝒞.mp                hi, hj]
            · rcases he with ⟨hi, hj⟩ | ⟨hi, hj⟩
              · simp [bipartiteVerts, hi, 𝒞.mp                hj]
              · simp [bipartiteVerts, 𝒞.mp                hi, hj]
          have hstep_ne : s(x, y) ≠ s(Sum.inl e.1, Sum.inr e.2) →
              (x ∈ bipartiteVerts I J ↔ y ∈ bipartiteVerts I J) := by
            intro hs
            have hadj' : (toGraph (T₁.erase e' ∪ T₂)).Adj x y := by
              cases x with
              | inl i =>
                cases y with
                | inl _ => exact False.elim hadj
                | inr j =>
                  rcases 𝒰.mp                 hadj with heq | hmem'
                  · exact absurd (by cases heq; rfl) hs
                  · exact hmem'
              | inr j =>
                cases y with
                | inr _ => exact False.elim hadj
                | inl i =>
                  rcases 𝒰.mp                 hadj with heq | hmem'
                  · exact absurd (by cases heq; exact Sym2.eq_swap) hs
                  · exact hmem'
            exact walk_no_cross_disjoint
              (fun a ha => h1sub a (𝒿                       ha)) h2sub (.cons hadj' .nil)
          by_cases hxy : s(x, y) = s(Sum.inl e.1, Sum.inr e.2)
          · have hnot_rest : s(Sum.inl e.1, Sum.inr e.2) ∉ rest.edges := hxy ▸ hnd.1
            simp only [SimpleGraph.Walk.edges_cons, 𝓉            , hxy, true_or, ↓reduceIte]
            simp only [hnot_rest, ↓reduceIte] at ih'
            exact (hstep hxy).trans (not_congr ih')
          · simp only [SimpleGraph.Walk.edges_cons, 𝓉            , Ne.symm hxy, false_or]
            split_ifs with hrest
            · simp only [hrest, ↓reduceIte] at ih'
              exact (hstep_ne hxy).trans ih'
            · simp only [hrest, ↓reduceIte] at ih'
              exact (hstep_ne hxy).trans ih'
      have hcontra := hflip q.1 q.2.isTrail.edges_nodup
      simp only [hmem, ↓reduceIte] at hcontra
      exact (hcontra.mp hu) hv
    have hq_sub : (toGraph (T₁.erase e' ∪ T₂)).Walk u v := by
      have hconv : ∀ {a b : Fin m ⊕ Fin n} (w : (toGraph (insert e (T₁.erase e' ∪ T₂))).Walk a b),
          s(Sum.inl e.1, Sum.inr e.2) ∉ w.edges → (toGraph (T₁.erase e' ∪ T₂)).Walk a b := by
        intro a b w hw
        induction w with
        | nil => exact .nil
        | @cons x y z hadj rest ih =>
          simp only [SimpleGraph.Walk.edges_cons, 𝓉            , not_or] at hw
          have hadj' : (toGraph (T₁.erase e' ∪ T₂)).Adj x y := by
            cases x with
            | inl i =>
              cases y with
              | inl _ => exact False.elim hadj
              | inr j =>
                rcases 𝒰.mp                 hadj with heq | hmem'
                · exact absurd (by cases heq; rfl) (Ne.symm hw.1)
                · exact hmem'
            | inr j =>
              cases y with
              | inr _ => exact False.elim hadj
              | inl i =>
                rcases 𝒰.mp                 hadj with heq | hmem'
                · exact absurd (by cases heq; exact Sym2.eq_swap) (Ne.symm hw.1)
                · exact hmem'
          exact .cons hadj' (ih hw.2)
      exact hconv q.1 hq_edges
    exact ⟨walk_union_to_left (fun a ha => h1sub a (𝒿                       ha)) h2sub hq_sub hu⟩
  · intro hr
    exact reachable_mono (𝓪                    _ _ |>.trans' 𝓓                       ) hr

/-- For an edge `e' ∈ T₁` in a glued tree `T = insert e (T₁ ∪ T₂)`, the cut `(rowSide T e', colSide T e')`
is either `(rowSide T₁ e', colSide T₁ e')` or `(rowSide T₁ e' ∪ Iᶜ, colSide T₁ e' ∪ Jᶜ)`, and in
particular is never `(∅, ∅)`, `(univ, univ)`, `(I, J)`, or `(Iᶜ, Jᶜ)`. -/
private lemma glue_inner_cut_cases {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hI_ne : I ≠ 𝒥          )
    {T₁ T₂ : Finset (Fin m × Fin n)}
    (hT₁ : IsSubTree I J T₁) (hT₂ : IsSubTree Iᶜ Jᶜ T₂)
    {e : Fin m × Fin n} (he : (e.1 ∈ I ∧ e.2 ∈ Jᶜ) ∨ (e.1 ∈ Iᶜ ∧ e.2 ∈ J))
    {e' : Fin m × Fin n} (he' : e' ∈ T₁) :
    let T := insert e (T₁ ∪ T₂)
    ((rowSide T e' = rowSide T₁ e' ∧ colSide T e' = colSide T₁ e') ∨
     (rowSide T e' = rowSide T₁ e' ∪ Iᶜ ∧ colSide T e' = colSide T₁ e' ∪ Jᶜ)) ∧
    rowSide T₁ e' ⊆ I ∧ colSide T₁ e' ⊆ J ∧
    e'.1 ∈ rowSide T₁ e' ∧ e'.2 ∉ colSide T₁ e' ∧
    (rowSide T₁ e', colSide T₁ e') ≠ (I, J) ∧
    (rowSide T₁ e', colSide T₁ e') ≠ (Iᶜ, Jᶜ) ∧
    (rowSide T e', colSide T e') ≠ (I, J) ∧
    (rowSide T e', colSide T e') ≠ (Iᶜ, Jᶜ) := by
  intro T
  have he'1 : e'.1 ∈ I := (hT₁.1 e' he').1
  have he'2 : e'.2 ∈ J := (hT₁.1 e' he').2
  have hsubI : rowSide T₁ e' ⊆ I := by
    intro i hi
    simp only [rowSide, 𝒜                , 𝒢              , true_and,
      delEdge_eq_toGraph_erase] at hi
    obtain ⟨p⟩ := hi
    exact walk_stays_in_bipartiteVerts (fun x hx => hT₁.1 x (𝒿                       hx)) p he'1
  have hsubJ : colSide T₁ e' ⊆ J := by
    intro j hj
    simp only [colSide, 𝒜                , 𝒢              , true_and,
      delEdge_eq_toGraph_erase] at hj
    obtain ⟨p⟩ := hj
    exact walk_stays_in_bipartiteVerts (fun x hx => hT₁.1 x (𝒿                       hx)) p he'1
  have he'1_mem : e'.1 ∈ rowSide T₁ e' := mem_rowSide_self T₁ e'
  have he'2_not : e'.2 ∉ colSide T₁ e' := by
    simp only [colSide, 𝒜                , 𝒢              , true_and, delEdge_eq_toGraph_erase]
    intro hr
    obtain ⟨p⟩ := hr
    have hind : (((toGraph T₁).induce (bipartiteVerts I J)).deleteEdges
        {s(⟨Sum.inl e'.1, he'1⟩, ⟨Sum.inr e'.2, he'2⟩)}).Reachable
        ⟨Sum.inl e'.1, he'1⟩ ⟨Sum.inr e'.2, he'2⟩ := by
      have hp' := walk_induce_of_subset (fun x hx => hT₁.1 x (𝒿                       hx)) p he'1
      have hconv : ∀ {a b : bipartiteVerts I J},
          ((toGraph (T₁.erase e')).induce (bipartiteVerts I J)).Walk a b →
          (((toGraph T₁).induce (bipartiteVerts I J)).deleteEdges
            {s(⟨Sum.inl e'.1, he'1⟩, ⟨Sum.inr e'.2, he'2⟩)}).Walk a b := by
        intro a b w
        induction w with
        | nil => exact .nil
        | @cons x y z hadj rest ih =>
          refine .cons ?_ ih
          rw [SimpleGraph.deleteEdges_adj]
          rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
          cases x with
          | inl i =>
            cases y with
            | inl _ => exact False.elim hadj
            | inr j =>
              rcases 𝒴.mp                hadj with ⟨hne, hmem⟩
              refine ⟨hmem, ?_⟩
              rw [𝒵                    , Sym2.eq_iff]
              rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
              · have h1' := congr_arg Subtype.val h1
                have h2' := congr_arg Subtype.val h2
                cases h1'; cases h2'; exact hne rfl
              · have h1' := congr_arg Subtype.val h1; cases h1'
          | inr j =>
            cases y with
            | inr _ => exact False.elim hadj
            | inl i =>
              rcases 𝒴.mp                hadj with ⟨hne, hmem⟩
              refine ⟨hmem, ?_⟩
              rw [𝒵                    , Sym2.eq_iff]
              rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
              · have h1' := congr_arg Subtype.val h1; cases h1'
              · have h1' := congr_arg Subtype.val h1
                have h2' := congr_arg Subtype.val h2
                cases h1'; cases h2'; exact hne rfl
      exact ⟨hconv hp'⟩
    have hadj : ((toGraph T₁).induce (bipartiteVerts I J)).Adj
        ⟨Sum.inl e'.1, he'1⟩ ⟨Sum.inr e'.2, he'2⟩ := he'
    have hbr := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT₁.2.isAcyclic) hadj
    exact SimpleGraph.isBridge_iff.mp hbr hind
  -- Now determine (rowSide T e', colSide T e') depending on whether v_attach is reachable.
  let v_attach : Fin m ⊕ Fin n := if e.1 ∈ I then Sum.inl e.1 else Sum.inr e.2
  let w_attach : Fin m ⊕ Fin n := if e.1 ∈ I then Sum.inr e.2 else Sum.inl e.1
  have hv_att : v_attach ∈ bipartiteVerts I J := by
    rcases he with ⟨hi, _⟩ | ⟨hi, hj⟩
    · simp [v_attach, hi, bipartiteVerts]
    · simp [v_attach, 𝒞.mp                hi, hj, bipartiteVerts]
  have hw_att : w_attach ∈ bipartiteVerts Iᶜ Jᶜ := by
    rcases he with ⟨hi, hj⟩ | ⟨hi, _⟩
    · simp only [w_attach, hi, ↓reduceIte, bipartiteVerts, 𝒞               ]
      exact 𝒞.mp                hj
    · simp only [w_attach, 𝒞.mp                hi, ↓reduceIte, bipartiteVerts, 𝒞               ]
      exact 𝒞.mp                hi
  have hne : e' ≠ e := by
    intro h; subst h
    rcases he with ⟨_, hj⟩ | ⟨hi, _⟩
    · exact (𝒞.mp                hj) he'2
    · exact (𝒞.mp                hi) he'1
  have hadj_att : (delEdge T e').Adj v_attach w_attach := by
    rw [delEdge_eq_toGraph_erase]
    have hmem : e ∈ T.erase e' := 𝒴.mpr                ⟨Ne.symm hne, 𝓃                      _ _⟩
    by_cases hi : e.1 ∈ I
    · simp only [v_attach, w_attach, hi, ↓reduceIte, toGraph_adj_inl_inr]
      exact hmem
    · simp only [v_attach, w_attach, hi, ↓reduceIte, toGraph_adj_inr_inl]
      exact hmem
  have hT2_sub : T₂ ⊆ T.erase e' := by
    intro x hx
    refine 𝒴.mpr                ⟨?_, 𝓈                        (𝓂                      _ hx)⟩
    intro hxe; subst hxe
    exact (𝒞.mp                (hT₂.1 x hx).1) he'1
  have hV2_reach : ∀ w ∈ bipartiteVerts Iᶜ Jᶜ,
      (delEdge T e').Reachable (Sum.inl e'.1) w ↔ (delEdge T₁ e').Reachable (Sum.inl e'.1) v_attach := by
    intro w hw
    have hw_to_att : (delEdge T e').Reachable w_attach w := by
      rw [delEdge_eq_toGraph_erase]
      obtain ⟨p⟩ := hT₂.2.connected ⟨w_attach, hw_att⟩ ⟨w, hw⟩
      exact reachable_mono hT2_sub ⟨walk_of_induce p⟩
    constructor
    · intro hr
      have hr_att : (delEdge T e').Reachable (Sum.inl e'.1) v_attach :=
        (hr.trans hw_to_att.symm).trans hadj_att.symm.reachable
      exact (glue_delEdge_inner_reachable hT₁ hT₂ he he' he'1 hv_att).mp hr_att
    · intro hr
      have hr_att := (glue_delEdge_inner_reachable hT₁ hT₂ he he' he'1 hv_att).mpr hr
      exact (hr_att.trans hadj_att.reachable).trans hw_to_att
  have hcases : (rowSide T e' = rowSide T₁ e' ∧ colSide T e' = colSide T₁ e') ∨
      (rowSide T e' = rowSide T₁ e' ∪ Iᶜ ∧ colSide T e' = colSide T₁ e' ∪ Jᶜ) := by
    by_cases hreach : (delEdge T₁ e').Reachable (Sum.inl e'.1) v_attach
    · right
      constructor
      · ext i
        simp only [rowSide, 𝒬               , 𝒜                , 𝒢              , true_and,
          𝒞               ]
        by_cases hi : i ∈ I
        · rw [glue_delEdge_inner_reachable hT₁ hT₂ he he' he'1 hi]
          simp [hi]
        · have hi' : Sum.inl i ∈ bipartiteVerts Iᶜ Jᶜ := 𝒞.mpr                hi
          rw [hV2_reach (Sum.inl i) hi']
          simp [hi, hreach]
      · ext j
        simp only [colSide, 𝒬               , 𝒜                , 𝒢              , true_and,
          𝒞               ]
        by_cases hj : j ∈ J
        · rw [glue_delEdge_inner_reachable hT₁ hT₂ he he' he'1 hj]
          simp [hj]
        · have hj' : Sum.inr j ∈ bipartiteVerts Iᶜ Jᶜ := 𝒞.mpr                hj
          rw [hV2_reach (Sum.inr j) hj']
          simp [hj, hreach]
    · left
      constructor
      · ext i
        simp only [rowSide, 𝒜                , 𝒢              , true_and]
        by_cases hi : i ∈ I
        · exact glue_delEdge_inner_reachable hT₁ hT₂ he he' he'1 hi
        · have hi' : Sum.inl i ∈ bipartiteVerts Iᶜ Jᶜ := 𝒞.mpr                hi
          rw [hV2_reach (Sum.inl i) hi']
          constructor
          · intro h; exact absurd h hreach
          · intro h
            exact absurd (hsubI (𝒜.mpr                 ⟨𝒢               i, h⟩)) hi
      · ext j
        simp only [colSide, 𝒜                , 𝒢              , true_and]
        by_cases hj : j ∈ J
        · exact glue_delEdge_inner_reachable hT₁ hT₂ he he' he'1 hj
        · have hj' : Sum.inr j ∈ bipartiteVerts Iᶜ Jᶜ := 𝒞.mpr                hj
          rw [hV2_reach (Sum.inr j) hj']
          constructor
          · intro h; exact absurd h hreach
          · intro h
            exact absurd (hsubJ (𝒜.mpr                 ⟨𝒢               j, h⟩)) hj
  have h1_ne_IJ : (rowSide T₁ e', colSide T₁ e') ≠ (I, J) := by
    intro h
    rw [Prod.mk.injEq] at h
    exact he'2_not (h.2.symm ▸ he'2)
  have h1_ne_c : (rowSide T₁ e', colSide T₁ e') ≠ (Iᶜ, Jᶜ) := by
    intro h
    rw [Prod.mk.injEq] at h
    exact (𝒞.mp                (h.1 ▸ he'1_mem)) he'1
  have hT_ne_IJ : (rowSide T e', colSide T e') ≠ (I, J) := by
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact h1_ne_IJ
    · intro h
      rw [Prod.mk.injEq] at h
      have hIc : Iᶜ.Nonempty := by
        rw [𝒩                           ]
        intro hemp; exact hI_ne (by simpa using congr_arg compl hemp)
      obtain ⟨i₀, hi₀⟩ := hIc
      have : i₀ ∈ I := h.1 ▸ h1.symm ▸ 𝓂                      _ hi₀
      exact (𝒞.mp                hi₀) this
  have hT_ne_c : (rowSide T e', colSide T e') ≠ (Iᶜ, Jᶜ) := by
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact h1_ne_c
    · intro h
      rw [Prod.mk.injEq] at h
      have : e'.1 ∈ Iᶜ := h.1 ▸ h1.symm ▸ 𝓍                     _ he'1_mem
      exact (𝒞.mp                this) he'1
  exact ⟨hcases, hsubI, hsubJ, he'1_mem, he'2_not, h1_ne_IJ, h1_ne_c, hT_ne_IJ, hT_ne_c⟩

/-- Single wall-crossing theorem: if `(r₁, c₁)` and `(r₂, c₂)` lie on opposite sides of the single
wall `(I₀, J₀)` with wall point `(r*, c*)` where `wallL I₀ J₀ r* c* = 0`, and every other cut
keeps its strict sign across `(r₁, c₁)`, `(r*, c*)`, and `(r₂, c₂)`, then
`(feasibleTrees r₁ c₁).card ≡ (feasibleTrees r₂ c₂).card [MOD Nat.gcd m n]`. -/
private lemma wall_crossing_modEq {m n : ℕ}
    {I₀ : Finset (Fin m)} {J₀ : Finset (Fin n)}
    (hI₀_ne : I₀.Nonempty) (hI₀_nu : I₀ ≠ 𝒥          )
    {r₁ r₂ rs : Fin m → ℝ} {c₁ c₂ cs : Fin n → ℝ}
    (hbal₁ : ∑ i, r₁ i = ∑ j, c₁ j) (hbal₂ : ∑ i, r₂ i = ∑ j, c₂ j)
    (hbals : ∑ i, rs i = ∑ j, cs j)
    (hneg₁ : wallL I₀ J₀ r₁ c₁ < 0)
    (hzero : wallL I₀ J₀ rs cs = 0)
    (hpos₂ : 0 < wallL I₀ J₀ r₂ c₂)
    (hsame : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)),
      (I.Nonempty ∨ J.Nonempty) → (I ≠ 𝒥           ∨ J ≠ 𝒥          ) →
      (I, J) ≠ (I₀, J₀) → (I, J) ≠ (I₀ᶜ, J₀ᶜ) →
      (0 < wallL I J r₁ c₁ ↔ 0 < wallL I J rs cs) ∧
      (0 < wallL I J r₂ c₂ ↔ 0 < wallL I J rs cs)) :
    (feasibleTrees r₁ c₁).card ≡ (feasibleTrees r₂ c₂).card [MOD Nat.gcd m n] := by
  have hI₀c_nu : I₀ᶜ ≠ 𝒥           := by
    intro h
    obtain ⟨i, hi⟩ := hI₀_ne
    exact (𝒞.mp                (h ▸ 𝒢               i)) hi
  set S₁ : Finset (Finset (Fin m × Fin n)) :=
    𝒥.filter           (fun T₁ =>
      IsSubTree I₀ J₀ T₁ ∧ ∀ e' ∈ T₁, 0 < wallL (rowSide T₁ e') (colSide T₁ e') rs cs)
  set S₂ : Finset (Finset (Fin m × Fin n)) :=
    𝒥.filter           (fun T₂ =>
      IsSubTree I₀ᶜ J₀ᶜ T₂ ∧ ∀ e' ∈ T₂, 0 < wallL (rowSide T₂ e') (colSide T₂ e') rs cs)
  -- Helper: evaluate positivity of inner edges of a glued tree at (r, c) vs (rs, cs).
  have hinner_iff : ∀ (r : Fin m → ℝ) (c : Fin n → ℝ)
      (hsign : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)),
        (I.Nonempty ∨ J.Nonempty) → (I ≠ 𝒥           ∨ J ≠ 𝒥          ) →
        (I, J) ≠ (I₀, J₀) → (I, J) ≠ (I₀ᶜ, J₀ᶜ) →
        (0 < wallL I J r c ↔ 0 < wallL I J rs cs))
      {T₁ T₂ : Finset (Fin m × Fin n)}
      (hT₁ : IsSubTree I₀ J₀ T₁) (hT₂ : IsSubTree I₀ᶜ J₀ᶜ T₂)
      {e : Fin m × Fin n} (he : (e.1 ∈ I₀ ∧ e.2 ∈ J₀ᶜ) ∨ (e.1 ∈ I₀ᶜ ∧ e.2 ∈ J₀)),
      (∀ e' ∈ T₁ ∪ T₂, 0 < wallL (rowSide (insert e (T₁ ∪ T₂)) e')
          (colSide (insert e (T₁ ∪ T₂)) e') r c) ↔
      (T₁ ∈ S₁ ∧ T₂ ∈ S₂) := by
    intro r c hsign T₁ T₂ hT₁ hT₂ e he
    set T := insert e (T₁ ∪ T₂)
    have hT_tree := glue_isTree hT₁ hT₂ he
    have hwall_union1 : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
        A ⊆ I₀ → B ⊆ J₀ → wallL (A ∪ I₀ᶜ) (B ∪ J₀ᶜ) rs cs = wallL A B rs cs := by
      intro A B hA hB
      have hdA : Disjoint A I₀ᶜ :=
        𝒶.mpr                    fun x hx hxc => (𝒞.mp                hxc) (hA hx)
      have hdB : Disjoint B J₀ᶜ :=
        𝒶.mpr                    fun x hx hxc => (𝒞.mp                hxc) (hB hx)
      have hcompl0 : wallL I₀ᶜ J₀ᶜ rs cs = 0 := by
        rw [wallL_compl _ _ _ _ hbals, hzero, neg_zero]
      unfold wallL at hcompl0 ⊢
      rw [𝓦                hdA, 𝓦                hdB]
      linarith
    have hwall_union2 : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
        A ⊆ I₀ᶜ → B ⊆ J₀ᶜ → wallL (A ∪ I₀) (B ∪ J₀) rs cs = wallL A B rs cs := by
      intro A B hA hB
      have hdA : Disjoint A I₀ :=
        𝒶.mpr                    fun x hx hx0 => (𝒞.mp                (hA hx)) hx0
      have hdB : Disjoint B J₀ :=
        𝒶.mpr                    fun x hx hx0 => (𝒞.mp                (hB hx)) hx0
      unfold wallL at hzero ⊢
      rw [𝓦                hdA, 𝓦                hdB]
      linarith
    have h1_iff : ∀ e' ∈ T₁,
        (0 < wallL (rowSide T e') (colSide T e') r c ↔
         0 < wallL (rowSide T₁ e') (colSide T₁ e') rs cs) := by
      intro e' he'
      have hcut := glue_inner_cut_cases hI₀_nu hT₁ hT₂ he he'
      rcases hcut with ⟨hcases, hsubI, hsubJ, _, _, _, _, hTne1, hTne2⟩
      have he'T : e' ∈ T := 𝓈                        (𝓍                     _ he')
      have hne1 : (rowSide T e').Nonempty ∨ (colSide T e').Nonempty :=
        Or.inl ⟨e'.1, mem_rowSide_self T e'⟩
      have hne2 : rowSide T e' ≠ 𝒥           ∨ colSide T e' ≠ 𝒥           :=
        Or.inr fun h => not_mem_colSide_self hT_tree he'T (h ▸ 𝒢               e'.2)
      rw [hsign (rowSide T e') (colSide T e') hne1 hne2 hTne1 hTne2]
      rcases hcases with ⟨hr1, hc1⟩ | ⟨hr2, hc2⟩
      · rw [hr1, hc1]
      · rw [hr2, hc2, hwall_union1 _ _ hsubI hsubJ]
    have h2_iff : ∀ e' ∈ T₂,
        (0 < wallL (rowSide T e') (colSide T e') r c ↔
         0 < wallL (rowSide T₂ e') (colSide T₂ e') rs cs) := by
      intro e' he'
      have hT₁' : IsSubTree I₀ᶜᶜ J₀ᶜᶜ T₁ := by simpa using hT₁
      have he'swap : (e.1 ∈ I₀ᶜ ∧ e.2 ∈ J₀ᶜᶜ) ∨ (e.1 ∈ I₀ᶜᶜ ∧ e.2 ∈ J₀ᶜ) := by
        simpa using he.symm
      have hcut := glue_inner_cut_cases hI₀c_nu hT₂ hT₁' he'swap he'
      have hTcomm : insert e (T₂ ∪ T₁) = T := by rw [𝓔                ]
      rw [hTcomm] at hcut
      simp only [compl_compl] at hcut
      rcases hcut with ⟨hcases, hsubI, hsubJ, _, _, _, _, hTne1, hTne2⟩
      have he'T : e' ∈ T := 𝓈                        (𝓂                      _ he')
      have hne1 : (rowSide T e').Nonempty ∨ (colSide T e').Nonempty :=
        Or.inl ⟨e'.1, mem_rowSide_self T e'⟩
      have hne2 : rowSide T e' ≠ 𝒥           ∨ colSide T e' ≠ 𝒥           :=
        Or.inr fun h => not_mem_colSide_self hT_tree he'T (h ▸ 𝒢               e'.2)
      rw [hsign (rowSide T e') (colSide T e') hne1 hne2 hTne2 hTne1]
      rcases hcases with ⟨hr1, hc1⟩ | ⟨hr2, hc2⟩
      · rw [hr1, hc1]
      · rw [hr2, hc2, hwall_union2 _ _ hsubI hsubJ]
    simp only [S₁, S₂, 𝒜                , 𝒢              , true_and, hT₁, hT₂, 𝒬               ]
    constructor
    · intro hall
      exact ⟨fun e' he' => (h1_iff e' he').mp (hall e' (Or.inl he')),
             fun e' he' => (h2_iff e' he').mp (hall e' (Or.inr he'))⟩
    · rintro ⟨h1, h2⟩ e' (he' | he')
      · exact (h1_iff e' he').mpr (h1 e' he')
      · exact (h2_iff e' he').mpr (h2 e' he')
  -- Bijection 1: feasibleTrees r₂ c₂ \ feasibleTrees r₁ c₁ ≃ (S₁ ×ˢ S₂) ×ˢ (I₀ ×ˢ J₀ᶜ)
  let glueFn : ((Finset (Fin m × Fin n) × Finset (Fin m × Fin n)) × (Fin m × Fin n)) →
      Finset (Fin m × Fin n) :=
    fun ⟨⟨T₁, T₂⟩, e⟩ => insert e (T₁ ∪ T₂)
  have hdiff21 : feasibleTrees r₂ c₂ \ feasibleTrees r₁ c₁ =
      ((S₁ ×ˢ S₂) ×ˢ (I₀ ×ˢ J₀ᶜ)).image glueFn := by
    ext T
    simp only [𝔃               , 𝒦               , 𝓜                 , Prod.exists,
      feasibleTrees, 𝒜                , 𝒢              , true_and, glueFn]
    constructor
    · rintro ⟨⟨hT, hpos2⟩, hnot1⟩
      have hex : ∃ e ∈ T, ¬ 0 < treeVal r₁ c₁ T e.1 e.2 := by
        by_contra hall
        push Not at hall
        exact hnot1 ⟨hT, hall⟩
      obtain ⟨e, he, hle1⟩ := hex
      rw [treeVal_eq_wallL _ _ _ he] at hle1
      have hpos2e : 0 < wallL (rowSide T e) (colSide T e) r₂ c₂ := by
        simpa [treeVal_eq_wallL _ _ _ he] using hpos2 e he
      have hne1 : (rowSide T e).Nonempty ∨ (colSide T e).Nonempty :=
        Or.inl ⟨e.1, mem_rowSide_self T e⟩
      have hne2 : rowSide T e ≠ 𝒥           ∨ colSide T e ≠ 𝒥           :=
        Or.inr fun h => not_mem_colSide_self hT he (h ▸ 𝒢               e.2)
      have hcut_eq : (rowSide T e, colSide T e) = (I₀, J₀) := by
        by_cases h1 : (rowSide T e, colSide T e) = (I₀, J₀)
        · exact h1
        · by_cases h2 : (rowSide T e, colSide T e) = (I₀ᶜ, J₀ᶜ)
          · have hr : rowSide T e = I₀ᶜ := congr_arg Prod.fst h2
            have hc : colSide T e = J₀ᶜ := congr_arg Prod.snd h2
            rw [hr, hc, wallL_compl _ _ _ _ hbal₂] at hpos2e
            linarith
          · have hiff := hsame (rowSide T e) (colSide T e) hne1 hne2 h1 h2
            exact absurd (hiff.1.mpr (hiff.2.mp hpos2e)) hle1
      have hsplit := split_tree_at_edge hT he (congr_arg Prod.fst hcut_eq) (congr_arg Prod.snd hcut_eq)
      rcases hsplit with ⟨heI, heJ, hTeq, hT₁, hT₂⟩
      refine ⟨T.filter (fun x => x.1 ∈ I₀ ∧ x.2 ∈ J₀),
              T.filter (fun x => x.1 ∈ I₀ᶜ ∧ x.2 ∈ J₀ᶜ), e.1, e.2, ?_, hTeq.symm⟩
      refine ⟨?_, heI, heJ⟩
      refine (hinner_iff r₂ c₂ (fun I J a b c d => (hsame I J a b c d).2) hT₁ hT₂
        (Or.inl ⟨heI, heJ⟩)).mp ?_
      intro e' he'
      have he'T : e' ∈ T := hTeq.symm ▸ 𝓈                        he'
      have hp := hpos2 e' he'T
      rw [treeVal_eq_wallL _ _ _ he'T, hTeq] at hp
      exact hp
    · rintro ⟨T₁, T₂, i, j, ⟨⟨hS₁, hS₂⟩, hi, hj⟩, rfl⟩
      have hT₁ : IsSubTree I₀ J₀ T₁ := (𝒜.mp                 hS₁).2.1
      have hT₂ : IsSubTree I₀ᶜ J₀ᶜ T₂ := (𝒜.mp                 hS₂).2.1
      have hT_tree := glue_isTree hT₁ hT₂ (e := (i, j)) (Or.inl ⟨hi, hj⟩)
      have hbridge := glue_rowSide_colSide_bridge hT₁ hT₂ (e := (i, j)) hi hj
      have hinner := (hinner_iff r₂ c₂ (fun I J a b c d => (hsame I J a b c d).2) hT₁ hT₂
        (e := (i, j)) (Or.inl ⟨hi, hj⟩)).mpr ⟨hS₁, hS₂⟩
      refine ⟨⟨hT_tree, ?_⟩, ?_⟩
      · intro e' he'
        rw [treeVal_eq_wallL _ _ _ he']
        rcases 𝒰.mp                 he' with rfl | he'u
        · rw [hbridge.1, hbridge.2]; exact hpos₂
        · exact hinner e' he'u
      · rintro ⟨_, hpos1⟩
        have hp1 := hpos1 (i, j) (𝓃                      _ _)
        rw [treeVal_eq_wallL _ _ _ (𝓃                      _ _), hbridge.1, hbridge.2] at hp1
        linarith
  -- Bijection 2: feasibleTrees r₁ c₁ \ feasibleTrees r₂ c₂ ≃ (S₁ ×ˢ S₂) ×ˢ (I₀ᶜ ×ˢ J₀)
  have hdiff12 : feasibleTrees r₁ c₁ \ feasibleTrees r₂ c₂ =
      ((S₁ ×ˢ S₂) ×ˢ (I₀ᶜ ×ˢ J₀)).image glueFn := by
    ext T
    simp only [𝔃               , 𝒦               , 𝓜                 , Prod.exists,
      feasibleTrees, 𝒜                , 𝒢              , true_and, glueFn]
    constructor
    · rintro ⟨⟨hT, hpos1⟩, hnot2⟩
      have hex : ∃ e ∈ T, ¬ 0 < treeVal r₂ c₂ T e.1 e.2 := by
        by_contra hall
        push Not at hall
        exact hnot2 ⟨hT, hall⟩
      obtain ⟨e, he, hle2⟩ := hex
      rw [treeVal_eq_wallL _ _ _ he] at hle2
      have hpos1e : 0 < wallL (rowSide T e) (colSide T e) r₁ c₁ := by
        simpa [treeVal_eq_wallL _ _ _ he] using hpos1 e he
      have hne1 : (rowSide T e).Nonempty ∨ (colSide T e).Nonempty :=
        Or.inl ⟨e.1, mem_rowSide_self T e⟩
      have hne2 : rowSide T e ≠ 𝒥           ∨ colSide T e ≠ 𝒥           :=
        Or.inr fun h => not_mem_colSide_self hT he (h ▸ 𝒢               e.2)
      have hcut_eq : (rowSide T e, colSide T e) = (I₀ᶜ, J₀ᶜ) := by
        by_cases h2 : (rowSide T e, colSide T e) = (I₀ᶜ, J₀ᶜ)
        · exact h2
        · by_cases h1 : (rowSide T e, colSide T e) = (I₀, J₀)
          · have hr : rowSide T e = I₀ := congr_arg Prod.fst h1
            have hc : colSide T e = J₀ := congr_arg Prod.snd h1
            rw [hr, hc] at hpos1e
            linarith
          · have hiff := hsame (rowSide T e) (colSide T e) hne1 hne2 h1 h2
            exact absurd (hiff.2.mpr (hiff.1.mp hpos1e)) hle2
      have hsplit := split_tree_at_edge hT he (congr_arg Prod.fst hcut_eq) (congr_arg Prod.snd hcut_eq)
      simp only [compl_compl] at hsplit
      rcases hsplit with ⟨heI, heJ, hTeq, hT₂, hT₁⟩
      have hTeq' : T = insert e (T.filter (fun x => x.1 ∈ I₀ ∧ x.2 ∈ J₀) ∪
          T.filter (fun x => x.1 ∈ I₀ᶜ ∧ x.2 ∈ J₀ᶜ)) := by
        rw [𝓔                ]; exact hTeq
      refine ⟨T.filter (fun x => x.1 ∈ I₀ ∧ x.2 ∈ J₀),
              T.filter (fun x => x.1 ∈ I₀ᶜ ∧ x.2 ∈ J₀ᶜ), e.1, e.2, ?_, hTeq'.symm⟩
      refine ⟨?_, heI, heJ⟩
      refine (hinner_iff r₁ c₁ (fun I J a b c d => (hsame I J a b c d).1) hT₁ hT₂
        (Or.inr ⟨heI, heJ⟩)).mp ?_
      intro e' he'
      have he'T : e' ∈ T := hTeq'.symm ▸ 𝓈                        he'
      have hp := hpos1 e' he'T
      rw [treeVal_eq_wallL _ _ _ he'T, hTeq'] at hp
      exact hp
    · rintro ⟨T₁, T₂, i, j, ⟨⟨hS₁, hS₂⟩, hi, hj⟩, rfl⟩
      have hT₁ : IsSubTree I₀ J₀ T₁ := (𝒜.mp                 hS₁).2.1
      have hT₂ : IsSubTree I₀ᶜ J₀ᶜ T₂ := (𝒜.mp                 hS₂).2.1
      have hT_tree := glue_isTree hT₁ hT₂ (e := (i, j)) (Or.inr ⟨hi, hj⟩)
      have hT₁' : IsSubTree I₀ᶜᶜ J₀ᶜᶜ T₁ := by simpa using hT₁
      have hj' : j ∈ J₀ᶜᶜ := by simpa using hj
      have hbridge := glue_rowSide_colSide_bridge hT₂ hT₁' (e := (i, j)) hi hj'
      have hTcomm : insert (i, j) (T₂ ∪ T₁) = insert (i, j) (T₁ ∪ T₂) := by
        rw [𝓔                ]
      rw [hTcomm] at hbridge
      have hinner := (hinner_iff r₁ c₁ (fun I J a b c d => (hsame I J a b c d).1) hT₁ hT₂
        (e := (i, j)) (Or.inr ⟨hi, hj⟩)).mpr ⟨hS₁, hS₂⟩
      refine ⟨⟨hT_tree, ?_⟩, ?_⟩
      · intro e' he'
        rw [treeVal_eq_wallL _ _ _ he']
        rcases 𝒰.mp                 he' with rfl | he'u
        · rw [hbridge.1, hbridge.2, wallL_compl _ _ _ _ hbal₁]; linarith
        · exact hinner e' he'u
      · rintro ⟨_, hpos2⟩
        have hp2 := hpos2 (i, j) (𝓃                      _ _)
        rw [treeVal_eq_wallL _ _ _ (𝓃                      _ _), hbridge.1, hbridge.2,
          wallL_compl _ _ _ _ hbal₂] at hp2
        linarith
  -- Injectivity of glueFn on both product sets: T₁, T₂, and e are uniquely recovered by filtering.
  have hglue_inj1 : 𝔊         glueFn ((((S₁ ×ˢ S₂) ×ˢ (I₀ ×ˢ J₀ᶜ)) :
      Finset ((Finset (Fin m × Fin n) × Finset (Fin m × Fin n)) × (Fin m × Fin n))) :
      Set ((Finset (Fin m × Fin n) × Finset (Fin m × Fin n)) × (Fin m × Fin n))) := by
    rintro ⟨⟨T₁, T₂⟩, e⟩ h1 ⟨⟨T₁', T₂'⟩, e'⟩ h2 heq
    simp only [𝓏             , 𝓜                 , S₁, S₂, 𝒜                ,
      𝒢              , true_and] at h1 h2
    have hrec1 : ∀ T₁ T₂ e, IsSubTree I₀ J₀ T₁ → IsSubTree I₀ᶜ J₀ᶜ T₂ → e.1 ∈ I₀ → e.2 ∈ J₀ᶜ →
        (insert e (T₁ ∪ T₂)).filter (fun x => x.1 ∈ I₀ ∧ x.2 ∈ J₀) = T₁ ∧
        (insert e (T₁ ∪ T₂)).filter (fun x => x.1 ∈ I₀ᶜ ∧ x.2 ∈ J₀ᶜ) = T₂ ∧
        (insert e (T₁ ∪ T₂)).filter (fun x => x.1 ∈ I₀ ∧ x.2 ∈ J₀ᶜ) = {e} := by
      intro A B x hA hB hxI hxJ
      refine ⟨?_, ?_, ?_⟩
      · ext y
        simp only [𝒜                , 𝒰                , 𝒬               ]
        constructor
        · rintro ⟨rfl | hyA | hyB, hyI, hyJ⟩
          · exact absurd hyJ (𝒞.mp                hxJ)
          · exact hyA
          · exact absurd hyI (𝒞.mp                (hB.1 y hyB).1)
        · intro hyA; exact ⟨Or.inr (Or.inl hyA), hA.1 y hyA⟩
      · ext y
        simp only [𝒜                , 𝒰                , 𝒬               ]
        constructor
        · rintro ⟨rfl | hyA | hyB, hyI, hyJ⟩
          · exact absurd hxI (𝒞.mp                hyI)
          · exact absurd (hA.1 y hyA).1 (𝒞.mp                hyI)
          · exact hyB
        · intro hyB; exact ⟨Or.inr (Or.inr hyB), hB.1 y hyB⟩
      · ext y
        simp only [𝒜                , 𝒰                , 𝒬               , 𝓗                   ]
        constructor
        · rintro ⟨rfl | hyA | hyB, hyI, hyJ⟩
          · rfl
          · exact absurd (hA.1 y hyA).2 (𝒞.mp                hyJ)
          · exact absurd hyI (𝒞.mp                (hB.1 y hyB).1)
        · rintro rfl; exact ⟨Or.inl rfl, hxI, hxJ⟩
    have r1 := hrec1 T₁ T₂ e h1.1.1.1 h1.1.2.1 h1.2.1 h1.2.2
    have r2 := hrec1 T₁' T₂' e' h2.1.1.1 h2.1.2.1 h2.2.1 h2.2.2
    have hT1 : T₁ = T₁' := by rw [← r1.1, ← r2.1]; exact congr_arg _ heq
    have hT2 : T₂ = T₂' := by rw [← r1.2.1, ← r2.2.1]; exact congr_arg _ heq
    have he_eq : e = e' := by
      have hs : ({e} : Finset (Fin m × Fin n)) = {e'} := by
        rw [← r1.2.2, ← r2.2.2]; exact congr_arg _ heq
      exact 𝓵                          hs
    subst hT1; subst hT2; subst he_eq; rfl
  have hglue_inj2 : 𝔊         glueFn ((((S₁ ×ˢ S₂) ×ˢ (I₀ᶜ ×ˢ J₀)) :
      Finset ((Finset (Fin m × Fin n) × Finset (Fin m × Fin n)) × (Fin m × Fin n))) :
      Set ((Finset (Fin m × Fin n) × Finset (Fin m × Fin n)) × (Fin m × Fin n))) := by
    rintro ⟨⟨T₁, T₂⟩, e⟩ h1 ⟨⟨T₁', T₂'⟩, e'⟩ h2 heq
    simp only [𝓏             , 𝓜                 , S₁, S₂, 𝒜                ,
      𝒢              , true_and] at h1 h2
    have hrec2 : ∀ T₁ T₂ e, IsSubTree I₀ J₀ T₁ → IsSubTree I₀ᶜ J₀ᶜ T₂ → e.1 ∈ I₀ᶜ → e.2 ∈ J₀ →
        (insert e (T₁ ∪ T₂)).filter (fun x => x.1 ∈ I₀ ∧ x.2 ∈ J₀) = T₁ ∧
        (insert e (T₁ ∪ T₂)).filter (fun x => x.1 ∈ I₀ᶜ ∧ x.2 ∈ J₀ᶜ) = T₂ ∧
        (insert e (T₁ ∪ T₂)).filter (fun x => x.1 ∈ I₀ᶜ ∧ x.2 ∈ J₀) = {e} := by
      intro A B x hA hB hxI hxJ
      refine ⟨?_, ?_, ?_⟩
      · ext y
        simp only [𝒜                , 𝒰                , 𝒬               ]
        constructor
        · rintro ⟨rfl | hyA | hyB, hyI, hyJ⟩
          · exact absurd hyI (𝒞.mp                hxI)
          · exact hyA
          · exact absurd hyI (𝒞.mp                (hB.1 y hyB).1)
        · intro hyA; exact ⟨Or.inr (Or.inl hyA), hA.1 y hyA⟩
      · ext y
        simp only [𝒜                , 𝒰                , 𝒬               ]
        constructor
        · rintro ⟨rfl | hyA | hyB, hyI, hyJ⟩
          · exact absurd hxJ (𝒞.mp                hyJ)
          · exact absurd (hA.1 y hyA).1 (𝒞.mp                hyI)
          · exact hyB
        · intro hyB; exact ⟨Or.inr (Or.inr hyB), hB.1 y hyB⟩
      · ext y
        simp only [𝒜                , 𝒰                , 𝒬               , 𝓗                   ]
        constructor
        · rintro ⟨rfl | hyA | hyB, hyI, hyJ⟩
          · rfl
          · exact absurd (hA.1 y hyA).1 (𝒞.mp                hyI)
          · exact absurd hyJ (𝒞.mp                (hB.1 y hyB).2)
        · rintro rfl; exact ⟨Or.inl rfl, hxI, hxJ⟩
    have r1 := hrec2 T₁ T₂ e h1.1.1.1 h1.1.2.1 h1.2.1 h1.2.2
    have r2 := hrec2 T₁' T₂' e' h2.1.1.1 h2.1.2.1 h2.2.1 h2.2.2
    have hT1 : T₁ = T₁' := by rw [← r1.1, ← r2.1]; exact congr_arg _ heq
    have hT2 : T₂ = T₂' := by rw [← r1.2.1, ← r2.2.1]; exact congr_arg _ heq
    have he_eq : e = e' := by
      have hs : ({e} : Finset (Fin m × Fin n)) = {e'} := by
        rw [← r1.2.2, ← r2.2.2]; exact congr_arg _ heq
      exact 𝓵                          hs
    subst hT1; subst hT2; subst he_eq; rfl
  -- Count both differences and reduce modulo Nat.gcd m n.
  have hcard21 : (feasibleTrees r₂ c₂ \ feasibleTrees r₁ c₁).card =
      (S₁.card * S₂.card) * (I₀.card * J₀ᶜ.card) := by
    rw [hdiff21, 𝓢                          hglue_inj1, 𝓊                  , 𝓊                  ,
      𝓊                  ]
  have hcard12 : (feasibleTrees r₁ c₁ \ feasibleTrees r₂ c₂).card =
      (S₁.card * S₂.card) * (I₀ᶜ.card * J₀.card) := by
    rw [hdiff12, 𝓢                          hglue_inj2, 𝓊                  , 𝓊                  ,
      𝓊                  ]
  have hunion : (feasibleTrees r₁ c₁).card + (feasibleTrees r₂ c₂ \ feasibleTrees r₁ c₁).card =
      (feasibleTrees r₂ c₂).card + (feasibleTrees r₁ c₁ \ feasibleTrees r₂ c₂).card := by
    have h1 := 𝓶                          (feasibleTrees r₂ c₂) (feasibleTrees r₁ c₁)
    have h2 := 𝓶                          (feasibleTrees r₁ c₁) (feasibleTrees r₂ c₂)
    rw [𝓔                ] at h2
    omega
  rw [hcard21, hcard12] at hunion
  have hIm : I₀.card + I₀ᶜ.card = m := by
    simp [𝓑                         ]
  have hJn : J₀.card + J₀ᶜ.card = n := by
    simp [𝓑                         ]
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  have hdiff_int : ((feasibleTrees r₂ c₂).card : ℤ) - ((feasibleTrees r₁ c₁).card : ℤ) =
      ((S₁.card * S₂.card : ℕ) : ℤ) * ((I₀.card : ℤ) * (n : ℤ) - (m : ℤ) * (J₀.card : ℤ)) := by
    have h1 : ((feasibleTrees r₁ c₁).card : ℤ) +
        ((S₁.card * S₂.card : ℕ) : ℤ) * ((I₀.card : ℤ) * (J₀ᶜ.card : ℤ)) =
        ((feasibleTrees r₂ c₂).card : ℤ) +
        ((S₁.card * S₂.card : ℕ) : ℤ) * ((I₀ᶜ.card : ℤ) * (J₀.card : ℤ)) := by
      exact_mod_cast hunion
    have hI' : (I₀ᶜ.card : ℤ) = (m : ℤ) - (I₀.card : ℤ) := by omega
    have hJ' : (J₀ᶜ.card : ℤ) = (n : ℤ) - (J₀.card : ℤ) := by omega
    rw [hI', hJ'] at h1
    linarith
  rw [hdiff_int]
  have hdvd_m : ((Nat.gcd m n : ℕ) : ℤ) ∣ (m : ℤ) := 𝓻.mpr                       (Nat.gcd_dvd_left m n)
  have hdvd_n : ((Nat.gcd m n : ℕ) : ℤ) ∣ (n : ℤ) := 𝓻.mpr                       (𝔈                 m n)
  exact dvd_mul_of_dvd_right
    (dvd_sub (dvd_mul_of_dvd_right hdvd_n _) (dvd_mul_of_dvd_left hdvd_m _)) _

/-! ## Part 4: Generic segment invariance and two-segment path -/

private abbrev Marginals (m n : ℕ) := (Fin m → ℝ) × (Fin n → ℝ)

private def Balanced {m n : ℕ} (p : Marginals m n) : Prop :=
  ∑ i, p.1 i = ∑ j, p.2 j

private def StrictlyPos {m n : ℕ} (p : Marginals m n) : Prop :=
  (∀ i, 0 < p.1 i) ∧ (∀ j, 0 < p.2 j)

private def IsWall {m n : ℕ} (w : Finset (Fin m) × Finset (Fin n)) : Prop :=
  w.1.Nonempty ∧ w.1 ≠ 𝒥           ∧ w.2.Nonempty ∧ w.2 ≠ 𝒥          

private def SameWall {m n : ℕ} (w₁ w₂ : Finset (Fin m) × Finset (Fin n)) : Prop :=
  w₁ = w₂ ∨ (w₁.1 = w₂.1ᶜ ∧ w₁.2 = w₂.2ᶜ)

private def interp {m n : ℕ} (a b : Marginals m n) (t : ℝ) : Marginals m n :=
  (fun i => (1 - t) * a.1 i + t * b.1 i, fun j => (1 - t) * a.2 j + t * b.2 j)

private lemma interp_zero {m n : ℕ} (a b : Marginals m n) : interp a b 0 = a := by
  ext i <;> simp [interp]

private lemma interp_one {m n : ℕ} (a b : Marginals m n) : interp a b 1 = b := by
  ext i <;> simp [interp]

private lemma interp_balanced {m n : ℕ} {a b : Marginals m n}
    (ha : Balanced a) (hb : Balanced b) (t : ℝ) : Balanced (interp a b t) := by
  unfold Balanced interp
  simp only [𝒪                     , ← 𝓅             ]
  rw [ha, hb]

private lemma interp_strictlyPos {m n : ℕ} {a b : Marginals m n}
    (ha : StrictlyPos a) (hb : StrictlyPos b) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    StrictlyPos (interp a b t) := by
  constructor
  · intro i
    dsimp [interp]
    by_cases h0 : t = 0
    · subst h0; simpa using ha.1 i
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
      have h1 : 0 ≤ (1 - t) * a.1 i := mul_nonneg (by linarith) (le_of_lt (ha.1 i))
      have h2 : 0 < t * b.1 i := mul_pos htpos (hb.1 i)
      linarith
  · intro j
    dsimp [interp]
    by_cases h0 : t = 0
    · subst h0; simpa using ha.2 j
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
      have h1 : 0 ≤ (1 - t) * a.2 j := mul_nonneg (by linarith) (le_of_lt (ha.2 j))
      have h2 : 0 < t * b.2 j := mul_pos htpos (hb.2 j)
      linarith

private lemma wallL_interp {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n))
    (a b : Marginals m n) (t : ℝ) :
    wallL I J (interp a b t).1 (interp a b t).2 =
      (1 - t) * wallL I J a.1 a.2 + t * wallL I J b.1 b.2 := by
  unfold wallL interp
  simp only [𝒪                     , ← 𝓅             ]
  ring

/-- The unique parameter `t` where `wallL w.1 w.2 (interp a b t) = 0`. -/
private noncomputable def crossTime {m n : ℕ} (a b : Marginals m n)
    (w : Finset (Fin m) × Finset (Fin n)) : ℝ :=
  wallL w.1 w.2 a.1 a.2 / (wallL w.1 w.2 a.1 a.2 - wallL w.1 w.2 b.1 b.2)

private lemma linear_root_props {x y : ℝ} (hxy : x * y < 0) :
    let t₀ := x / (x - y)
    x - y ≠ 0 ∧ 0 < t₀ ∧ t₀ < 1 ∧
    ((1 - t₀) * x + t₀ * y = 0) ∧
    (∀ t : ℝ, (1 - t) * x + t * y = 0 ↔ t = t₀) ∧
    (∀ t : ℝ, t < t₀ → (0 < (1 - t) * x + t * y ↔ 0 < x)) ∧
    (∀ t : ℝ, t₀ < t → (0 < (1 - t) * x + t * y ↔ 0 < y)) := by
  intro t₀
  have hne : x - y ≠ 0 := by
    intro h
    have heq : x = y := sub_eq_zero.mp h
    rw [heq] at hxy
    have : 0 ≤ y * y := mul_self_nonneg y
    linarith
  have h0lt : 0 < t₀ := by
    dsimp [t₀]
    rcases mul_neg_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact div_pos hx (by linarith)
    · exact div_pos_of_neg_of_neg hx (by linarith)
  have hlt1 : t₀ < 1 := by
    dsimp [t₀]
    rcases mul_neg_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [div_lt_one (by linarith)]; linarith
    · rw [div_lt_one_of_neg (by linarith)]; linarith
  have hval : ∀ t : ℝ, (1 - t) * x + t * y = (t₀ - t) * (x - y) := by
    intro t
    dsimp [t₀]
    field_simp
    ring
  refine ⟨hne, h0lt, hlt1, ?_, ?_, ?_, ?_⟩
  · rw [hval, sub_self, zero_mul]
  · intro t
    rw [hval, mul_eq_zero, sub_eq_zero]
    exact ⟨fun h => (h.resolve_right hne).symm, fun h => Or.inl h.symm⟩
  · intro t ht
    rw [hval]
    have hdiff : 0 < t₀ - t := sub_pos.mpr ht
    rcases mul_neg_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have : 0 < (t₀ - t) * (x - y) := mul_pos hdiff (by linarith)
      exact ⟨fun _ => hx, fun _ => this⟩
    · have : (t₀ - t) * (x - y) < 0 := mul_neg_of_pos_of_neg hdiff (by linarith)
      exact ⟨fun h => absurd h (not_lt.mpr (le_of_lt this)), fun h => absurd h (not_lt.mpr (le_of_lt hx))⟩
  · intro t ht
    rw [hval]
    have hdiff : t₀ - t < 0 := sub_neg.mpr ht
    rcases mul_neg_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have : (t₀ - t) * (x - y) < 0 := mul_neg_of_neg_of_pos hdiff (by linarith)
      exact ⟨fun h => absurd h (not_lt.mpr (le_of_lt this)), fun h => absurd h (not_lt.mpr (le_of_lt hy))⟩
    · have : 0 < (t₀ - t) * (x - y) := mul_pos_of_neg_of_neg hdiff (by linarith)
      exact ⟨fun _ => hy, fun _ => this⟩

private lemma linear_same_sign_props {x y : ℝ} (hxy : 0 < x * y) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (0 < (1 - t) * x + t * y ↔ 0 < x) := by
  rcases mul_pos_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hpos : 0 < (1 - t) * x + t * y := by
      by_cases h0 : t = 0
      · subst h0; linarith
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
        have h1 : 0 ≤ (1 - t) * x := mul_nonneg (by linarith) (le_of_lt hx)
        have h2 : 0 < t * y := mul_pos htpos hy
        linarith
    exact ⟨fun _ => hx, fun _ => hpos⟩
  · have hneg : (1 - t) * x + t * y < 0 := by
      by_cases h0 : t = 0
      · subst h0; linarith
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
        have h1 : (1 - t) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hx)
        have h2 : t * y < 0 := mul_neg_of_pos_of_neg htpos hy
        linarith
    exact ⟨fun h => absurd h (not_lt.mpr (le_of_lt hneg)), fun h => absurd h (not_lt.mpr (le_of_lt hx))⟩

/-- Along a generic segment `[a, b]` (crossing no two distinct walls simultaneously), the number
of feasible spanning trees is invariant modulo `Nat.gcd m n`. -/
private lemma generic_segment_modEq {m n : ℕ} {a b : Marginals m n}
    (ha : IsNonDegenerate a.1 a.2) (hb : IsNonDegenerate b.1 b.2)
    (hgen : ∀ w₁ w₂ : Finset (Fin m) × Finset (Fin n),
      IsWall w₁ → IsWall w₂ → ¬ SameWall w₁ w₂ →
      wallL w₁.1 w₁.2 a.1 a.2 * wallL w₂.1 w₂.2 b.1 b.2 -
      wallL w₂.1 w₂.2 a.1 a.2 * wallL w₁.1 w₁.2 b.1 b.2 ≠ 0) :
    (feasibleTrees a.1 a.2).card ≡ (feasibleTrees b.1 b.2).card [MOD Nat.gcd m n] := by
  have ha_bal : Balanced a := ha.2.2.1
  have hb_bal : Balanced b := hb.2.2.1
  have ha_pos : StrictlyPos a := ⟨ha.1, ha.2.1⟩
  have hb_pos : StrictlyPos b := ⟨hb.1, hb.2.1⟩
  set crossWalls : Finset (Finset (Fin m) × Finset (Fin n)) :=
    𝒥.filter           (fun w => IsWall w ∧ wallL w.1 w.2 a.1 a.2 * wallL w.1 w.2 b.1 b.2 < 0)
  set S : Finset ℝ := crossWalls.image (crossTime a b)
  have hS_bounds : ∀ t ∈ S, 0 < t ∧ t < 1 := by
    intro t ht
    rcases 𝒦.mp                ht with ⟨w, hw, rfl⟩
    have hneg := (𝒜.mp                 hw).2.2
    have hp := linear_root_props hneg
    exact ⟨hp.2.1, hp.2.2.1⟩
  -- For any nontrivial cut (I, J) whose wall does not vanish in [s₁, s₂], its sign is constant on [s₁, s₂].
  have hcut_const : ∀ (s₁ s₂ : ℝ) (I : Finset (Fin m)) (J : Finset (Fin n)),
      0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 1 →
      (I.Nonempty ∨ J.Nonempty) → (I ≠ 𝒥           ∨ J ≠ 𝒥          ) →
      (∀ t ∈ S, ¬ (s₁ ≤ t ∧ t ≤ s₂)) →
      ∀ s : ℝ, s₁ ≤ s → s ≤ s₂ →
      (0 < wallL I J (interp a b s).1 (interp a b s).2 ↔
       0 < wallL I J (interp a b s₁).1 (interp a b s₁).2) := by
    intro s₁ s₂ I J hs₁0 hs₁₂ hs₂1 hne1 hne2 hno s hs1 hs2
    have hxa : wallL I J a.1 a.2 ≠ 0 := nonDegenerate_wallL_ne_zero ha hne1 hne2
    have hxb : wallL I J b.1 b.2 ≠ 0 := nonDegenerate_wallL_ne_zero hb hne1 hne2
    by_cases hneg : wallL I J a.1 a.2 * wallL I J b.1 b.2 < 0
    · -- Must be a proper wall (otherwise sign is fixed by positivity).
      have hwall : IsWall (I, J) := by
        by_contra hnot
        have hpos_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → wallL I J (interp a b t).1 (interp a b t).2 ≠ 0 := by
          intro t ht0 ht1
          have hp := interp_strictlyPos ha_pos hb_pos ht0 ht1
          have hbl := interp_balanced ha_bal hb_bal t
          unfold wallL
          by_cases hI : I.Nonempty
          · by_cases hJ : J.Nonempty
            · by_cases hIu : I = 𝒥          
              · subst hIu
                have hJu : J ≠ 𝒥           := hne2.resolve_left (not_not.mpr rfl)
                have hcompl : Jᶜ.Nonempty := by
                  rw [𝒩                           ]
                  intro h; exact hJu (by simpa using congr_arg compl h)
                have h1 := 𝒯                        J (interp a b t).2
                have h2 : 0 < ∑ j ∈ Jᶜ, (interp a b t).2 j := 𝒽              (fun j _ => hp.2 j) hcompl
                unfold Balanced at hbl; linarith
              · by_cases hJu : J = 𝒥          
                · subst hJu
                  have hcompl : Iᶜ.Nonempty := by
                    rw [𝒩                           ]
                    intro h; exact hIu (by simpa using congr_arg compl h)
                  have h1 := 𝒯                        I (interp a b t).1
                  have h2 : 0 < ∑ i ∈ Iᶜ, (interp a b t).1 i := 𝒽              (fun i _ => hp.1 i) hcompl
                  unfold Balanced at hbl; linarith
                · exact absurd ⟨hI, hIu, hJ, hJu⟩ hnot
            · rw [𝒷.mp                                hJ, 𝓒               , sub_zero]
              exact ne_of_gt (𝒽              (fun i _ => hp.1 i) hI)
          · have hJ : J.Nonempty := hne1.resolve_left hI
            rw [𝒷.mp                                hI, 𝓒               , zero_sub]
            exact neg_ne_zero.mpr (ne_of_gt (𝒽              (fun j _ => hp.2 j) hJ))
        have hrp := linear_root_props hneg
        have h0 := hpos_all (crossTime a b (I, J)) (le_of_lt hrp.2.1) (le_of_lt hrp.2.2.1)
        rw [wallL_interp] at h0
        exact h0 hrp.2.2.2.1
      have ht_mem : crossTime a b (I, J) ∈ S :=
        𝒦.mpr                ⟨(I, J), 𝒜.mpr                 ⟨𝒢               _, hwall, hneg⟩, rfl⟩
      have hnot_in := hno (crossTime a b (I, J)) ht_mem
      have hrp := linear_root_props hneg
      rw [wallL_interp, wallL_interp]
      by_cases hlt : crossTime a b (I, J) < s₁
      · rw [hrp.2.2.2.2.2.2 s (lt_of_lt_of_le hlt hs1), hrp.2.2.2.2.2.2 s₁ hlt]
      · have hgt : s₂ < crossTime a b (I, J) := by
          push Not at hlt
          by_contra hle; push Not at hle; exact hnot_in ⟨hlt, hle⟩
        rw [hrp.2.2.2.2.2.1 s (lt_of_le_of_lt hs2 hgt), hrp.2.2.2.2.2.1 s₁ (lt_of_le_of_lt hs₁₂ hgt)]
    · have hpos : 0 < wallL I J a.1 a.2 * wallL I J b.1 b.2 :=
        lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm (mul_ne_zero hxa hxb))
      rw [wallL_interp, wallL_interp,
        linear_same_sign_props hpos (le_trans hs₁0 hs1) (le_trans hs2 hs₂1),
        linear_same_sign_props hpos hs₁0 (le_trans hs₁₂ hs₂1)]
  -- Strong induction on the number of crossing times in (s₁, s₂).
  have hind : ∀ (k : ℕ) (s₁ s₂ : ℝ),
      0 ≤ s₁ → s₁ < s₂ → s₂ ≤ 1 → s₁ ∉ S → s₂ ∉ S →
      (S.filter (fun t => s₁ < t ∧ t < s₂)).card = k →
      (feasibleTrees (interp a b s₁).1 (interp a b s₁).2).card ≡
      (feasibleTrees (interp a b s₂).1 (interp a b s₂).2).card [MOD Nat.gcd m n] := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro s₁ s₂ hs₁0 hs₁₂ hs₂1 hs₁S hs₂S hcard
      set F := S.filter (fun t => s₁ < t ∧ t < s₂)
      by_cases hk0 : k = 0
      · -- No wall crossed in [s₁, s₂]: feasibleTrees are identical.
        have hFemp : F = ∅ := 𝔤.mp                   (hk0 ▸ hcard)
        have hno : ∀ t ∈ S, ¬ (s₁ ≤ t ∧ t ≤ s₂) := by
          intro t ht ⟨h1, h2⟩
          have hlt1 : s₁ < t := lt_of_le_of_ne h1 (fun h => hs₁S (h ▸ ht))
          have hlt2 : t < s₂ := lt_of_le_of_ne h2 (fun h => hs₂S (h ▸ ht))
          have : t ∈ F := 𝒜.mpr                 ⟨ht, hlt1, hlt2⟩
          rw [hFemp] at this; exact 𝔚                   _ this
        have heq : feasibleTrees (interp a b s₁).1 (interp a b s₁).2 =
            feasibleTrees (interp a b s₂).1 (interp a b s₂).2 := by
          ext T
          simp only [feasibleTrees, 𝒜                , 𝒢              , true_and]
          refine and_congr_right fun hT => forall₂_congr fun e he => ?_
          rw [treeVal_eq_wallL _ _ _ he, treeVal_eq_wallL _ _ _ he]
          have hne1 : (rowSide T e).Nonempty ∨ (colSide T e).Nonempty :=
            Or.inl ⟨e.1, mem_rowSide_self T e⟩
          have hne2 : rowSide T e ≠ 𝒥           ∨ colSide T e ≠ 𝒥           :=
            Or.inr fun h => not_mem_colSide_self hT he (h ▸ 𝒢               e.2)
          exact (hcut_const s₁ s₂ (rowSide T e) (colSide T e) hs₁0 (le_of_lt hs₁₂) hs₂1
            hne1 hne2 hno s₂ (le_of_lt hs₁₂) le_rfl).symm
        rw [heq]
      · by_cases hk1 : k = 1
        · -- Exactly one crossing time t₀ ∈ (s₁, s₂).
          have hFcard1 : F.card = 1 := hk1 ▸ hcard
          obtain ⟨t₀, hF_eq⟩ := 𝔥.mp                  hFcard1
          have ht₀_mem : t₀ ∈ F := hF_eq ▸ 𝔛                         t₀
          have ht₀S : t₀ ∈ S := (𝒜.mp                 ht₀_mem).1
          have ht₀_gt : s₁ < t₀ := (𝒜.mp                 ht₀_mem).2.1
          have ht₀_lt : t₀ < s₂ := (𝒜.mp                 ht₀_mem).2.2
          obtain ⟨w, hw_mem, hct_w⟩ := 𝒦.mp                ht₀S
          have hw_wall : IsWall w := (𝒜.mp                 hw_mem).2.1
          have hw_neg : wallL w.1 w.2 a.1 a.2 * wallL w.1 w.2 b.1 b.2 < 0 :=
            (𝒜.mp                 hw_mem).2.2
          have hrp_w := linear_root_props hw_neg
          -- Orient w₀ so that wallL w₀ < 0 at s₁ and wallL w₀ > 0 at s₂.
          let w₀ : Finset (Fin m) × Finset (Fin n) :=
            if wallL w.1 w.2 a.1 a.2 < 0 then w else (w.1ᶜ, w.2ᶜ)
          have hw₀_wall : IsWall w₀ := by
            by_cases h : wallL w.1 w.2 a.1 a.2 < 0
            · simpa [w₀, h] using hw_wall
            · simp only [w₀, h, ↓reduceIte, IsWall]
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [𝒩                           ]
                intro he; exact hw_wall.2.1 (by simpa using congr_arg compl he)
              · intro hu
                obtain ⟨i, hi⟩ := hw_wall.1
                exact (𝒞.mp                (hu ▸ 𝒢               i)) hi
              · rw [𝒩                           ]
                intro he; exact hw_wall.2.2.2 (by simpa using congr_arg compl he)
              · intro hu
                obtain ⟨j, hj⟩ := hw_wall.2.2.1
                exact (𝒞.mp                (hu ▸ 𝒢               j)) hj
          have hw₀_a : wallL w₀.1 w₀.2 a.1 a.2 < 0 := by
            by_cases h : wallL w.1 w.2 a.1 a.2 < 0
            · simp [w₀, h]
            · simp only [w₀, h, ↓reduceIte, wallL_compl _ _ _ _ ha_bal]
              have hne := nonDegenerate_wallL_ne_zero ha (I := w.1) (J := w.2)
                (Or.inl hw_wall.1) (Or.inl hw_wall.2.1)
              have hgt : 0 < wallL w.1 w.2 a.1 a.2 := lt_of_le_of_ne (not_lt.mp h) hne.symm
              linarith
          have hw₀_b : 0 < wallL w₀.1 w₀.2 b.1 b.2 := by
            by_cases h : wallL w.1 w.2 a.1 a.2 < 0
            · simp only [w₀, h, ↓reduceIte]
              rcases mul_neg_iff.mp hw_neg with ⟨h1, _⟩ | ⟨_, h2⟩
              · linarith
              · exact h2
            · simp only [w₀, h, ↓reduceIte, wallL_compl _ _ _ _ hb_bal]
              rcases mul_neg_iff.mp hw_neg with ⟨_, h2⟩ | ⟨h1, _⟩
              · linarith
              · exact absurd h1 h
          have hw₀_neg : wallL w₀.1 w₀.2 a.1 a.2 * wallL w₀.1 w₀.2 b.1 b.2 < 0 :=
            mul_neg_of_neg_of_pos hw₀_a hw₀_b
          have hw₀_ct : crossTime a b w₀ = t₀ := by
            by_cases h : wallL w.1 w.2 a.1 a.2 < 0
            · simpa [w₀, h] using hct_w
            · simp only [w₀, h, ↓reduceIte, crossTime, wallL_compl _ _ _ _ ha_bal,
                wallL_compl _ _ _ _ hb_bal]
              rw [← hct_w]; unfold crossTime
              have hne := hrp_w.1
              have hne' : -wallL w.1 w.2 a.1 a.2 - -wallL w.1 w.2 b.1 b.2 ≠ 0 := by
                intro h0; apply hne; linarith
              field_simp; ring
          have hrp₀ := linear_root_props hw₀_neg
          have hs₁_lt : s₁ < crossTime a b w₀ := by rwa [hw₀_ct]
          have hs₂_gt : crossTime a b w₀ < s₂ := by rwa [hw₀_ct]
          have hneg₁ : wallL w₀.1 w₀.2 (interp a b s₁).1 (interp a b s₁).2 < 0 := by
            rw [wallL_interp]
            have h1 := hrp₀.2.2.2.2.2.1 s₁ hs₁_lt
            have hne := mt (hrp₀.2.2.2.2.1 s₁).mp (ne_of_lt hs₁_lt)
            exact lt_of_le_of_ne (not_lt.mp (mt h1.mp (not_lt.mpr (le_of_lt hw₀_a)))) hne
          have hzero : wallL w₀.1 w₀.2 (interp a b t₀).1 (interp a b t₀).2 = 0 := by
            rw [wallL_interp, ← hw₀_ct]
            exact hrp₀.2.2.2.1
          have hpos₂ : 0 < wallL w₀.1 w₀.2 (interp a b s₂).1 (interp a b s₂).2 := by
            rw [wallL_interp]
            exact (hrp₀.2.2.2.2.2.2 s₂ hs₂_gt).mpr hw₀_b
          have hsame : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)),
              (I.Nonempty ∨ J.Nonempty) → (I ≠ 𝒥           ∨ J ≠ 𝒥          ) →
              (I, J) ≠ (w₀.1, w₀.2) → (I, J) ≠ (w₀.1ᶜ, w₀.2ᶜ) →
              (0 < wallL I J (interp a b s₁).1 (interp a b s₁).2 ↔
               0 < wallL I J (interp a b t₀).1 (interp a b t₀).2) ∧
              (0 < wallL I J (interp a b s₂).1 (interp a b s₂).2 ↔
               0 < wallL I J (interp a b t₀).1 (interp a b t₀).2) := by
            intro I J hne1 hne2 hne_w hne_wc
            have hxa := nonDegenerate_wallL_ne_zero ha hne1 hne2
            have hxb := nonDegenerate_wallL_ne_zero hb hne1 hne2
            by_cases hneg_ij : wallL I J a.1 a.2 * wallL I J b.1 b.2 < 0
            · have hwall_ij : IsWall (I, J) := by
                by_contra hnot
                have hpos_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
                    wallL I J (interp a b t).1 (interp a b t).2 ≠ 0 := by
                  intro t ht0 ht1
                  have hp := interp_strictlyPos ha_pos hb_pos ht0 ht1
                  have hbl := interp_balanced ha_bal hb_bal t
                  unfold wallL
                  by_cases hI : I.Nonempty
                  · by_cases hJ : J.Nonempty
                    · by_cases hIu : I = 𝒥          
                      · subst hIu
                        have hJu : J ≠ 𝒥           := hne2.resolve_left (not_not.mpr rfl)
                        have hcompl : Jᶜ.Nonempty := by
                          rw [𝒩                           ]
                          intro h; exact hJu (by simpa using congr_arg compl h)
                        have h1 := 𝒯                        J (interp a b t).2
                        have h2 : 0 < ∑ j ∈ Jᶜ, (interp a b t).2 j :=
                          𝒽              (fun j _ => hp.2 j) hcompl
                        unfold Balanced at hbl; linarith
                      · by_cases hJu : J = 𝒥          
                        · subst hJu
                          have hcompl : Iᶜ.Nonempty := by
                            rw [𝒩                           ]
                            intro h; exact hIu (by simpa using congr_arg compl h)
                          have h1 := 𝒯                        I (interp a b t).1
                          have h2 : 0 < ∑ i ∈ Iᶜ, (interp a b t).1 i :=
                            𝒽              (fun i _ => hp.1 i) hcompl
                          unfold Balanced at hbl; linarith
                        · exact absurd ⟨hI, hIu, hJ, hJu⟩ hnot
                    · rw [𝒷.mp                                hJ, 𝓒               , sub_zero]
                      exact ne_of_gt (𝒽              (fun i _ => hp.1 i) hI)
                  · have hJ : J.Nonempty := hne1.resolve_left hI
                    rw [𝒷.mp                                hI, 𝓒               , zero_sub]
                    exact neg_ne_zero.mpr (ne_of_gt (𝒽              (fun j _ => hp.2 j) hJ))
                have hrp := linear_root_props hneg_ij
                have h0 := hpos_all (crossTime a b (I, J)) (le_of_lt hrp.2.1) (le_of_lt hrp.2.2.1)
                rw [wallL_interp] at h0
                exact h0 hrp.2.2.2.1
              have ht_mem : crossTime a b (I, J) ∈ S :=
                𝒦.mpr               
                  ⟨(I, J), 𝒜.mpr                 ⟨𝒢               _, hwall_ij, hneg_ij⟩, rfl⟩
              have ht_ne : crossTime a b (I, J) ≠ t₀ := by
                intro heq
                have hnot_same : ¬ SameWall (I, J) w₀ := by
                  rintro (h1 | ⟨h1, h2⟩)
                  · exact hne_w h1
                  · exact hne_wc (Prod.ext h1 h2)
                have hdet := hgen (I, J) w₀ hwall_ij hw₀_wall hnot_same
                have h1 : (1 - t₀) * wallL I J a.1 a.2 + t₀ * wallL I J b.1 b.2 = 0 := by
                  rw [← heq]; exact (linear_root_props hneg_ij).2.2.2.1
                have h2 : (1 - t₀) * wallL w₀.1 w₀.2 a.1 a.2 + t₀ * wallL w₀.1 w₀.2 b.1 b.2 = 0 := by
                  rw [← hw₀_ct]; exact hrp₀.2.2.2.1
                have ht0_pos : 0 < t₀ := (hS_bounds t₀ ht₀S).1
                have hdet0 : t₀ * (wallL I J a.1 a.2 * wallL w₀.1 w₀.2 b.1 b.2 -
                    wallL w₀.1 w₀.2 a.1 a.2 * wallL I J b.1 b.2) = 0 := by
                  calc t₀ * (wallL I J a.1 a.2 * wallL w₀.1 w₀.2 b.1 b.2 -
                          wallL w₀.1 w₀.2 a.1 a.2 * wallL I J b.1 b.2)
                      = wallL I J a.1 a.2 * ((1 - t₀) * wallL w₀.1 w₀.2 a.1 a.2 +
                          t₀ * wallL w₀.1 w₀.2 b.1 b.2) -
                        wallL w₀.1 w₀.2 a.1 a.2 * ((1 - t₀) * wallL I J a.1 a.2 +
                          t₀ * wallL I J b.1 b.2) := by ring
                    _ = 0 := by rw [h1, h2]; ring
                exact hdet ((mul_eq_zero.mp hdet0).resolve_left (ne_of_gt ht0_pos))
              have hnot_in : ¬ (s₁ ≤ crossTime a b (I, J) ∧ crossTime a b (I, J) ≤ s₂) := by
                rintro ⟨h1, h2⟩
                have hlt1 : s₁ < crossTime a b (I, J) := lt_of_le_of_ne h1 (fun h => hs₁S (h ▸ ht_mem))
                have hlt2 : crossTime a b (I, J) < s₂ := lt_of_le_of_ne h2 (fun h => hs₂S (h ▸ ht_mem))
                have hmemF : crossTime a b (I, J) ∈ F := 𝒜.mpr                 ⟨ht_mem, hlt1, hlt2⟩
                rw [hF_eq, 𝓗                   ] at hmemF
                exact ht_ne hmemF
              have hrp := linear_root_props hneg_ij
              rw [wallL_interp, wallL_interp, wallL_interp]
              by_cases hlt : crossTime a b (I, J) < s₁
              · rw [hrp.2.2.2.2.2.2 s₁ hlt, hrp.2.2.2.2.2.2 t₀ (lt_trans hlt ht₀_gt),
                  hrp.2.2.2.2.2.2 s₂ (lt_trans hlt hs₁₂)]
                exact ⟨Iff.rfl, Iff.rfl⟩
              · have hgt : s₂ < crossTime a b (I, J) := by
                  push Not at hlt
                  by_contra hle; push Not at hle; exact hnot_in ⟨hlt, hle⟩
                rw [hrp.2.2.2.2.2.1 s₁ (lt_trans hs₁₂ hgt), hrp.2.2.2.2.2.1 t₀ (lt_trans ht₀_lt hgt),
                  hrp.2.2.2.2.2.1 s₂ hgt]
                exact ⟨Iff.rfl, Iff.rfl⟩
            · have hpos : 0 < wallL I J a.1 a.2 * wallL I J b.1 b.2 :=
                lt_of_le_of_ne (not_lt.mp hneg_ij) (Ne.symm (mul_ne_zero hxa hxb))
              rw [wallL_interp, wallL_interp, wallL_interp,
                linear_same_sign_props hpos hs₁0 (le_of_lt (lt_of_lt_of_le hs₁₂ hs₂1)),
                linear_same_sign_props hpos (le_trans hs₁0 (le_of_lt ht₀_gt))
                  (le_trans (le_of_lt ht₀_lt) hs₂1),
                linear_same_sign_props hpos (le_trans hs₁0 (le_of_lt hs₁₂)) hs₂1]
              exact ⟨Iff.rfl, Iff.rfl⟩
          exact wall_crossing_modEq hw₀_wall.1 hw₀_wall.2.1
            (interp_balanced ha_bal hb_bal s₁) (interp_balanced ha_bal hb_bal s₂)
            (interp_balanced ha_bal hb_bal t₀) hneg₁ hzero hpos₂ hsame
        · -- k ≥ 2: split between the smallest two crossing times in (s₁, s₂).
          have hk2 : 2 ≤ k := by omega
          have hFne : F.Nonempty := 𝓳.mp               (by omega)
          set tmin := F.min' hFne
          have htmin_mem : tmin ∈ F := 𝔅               F hFne
          set F' := F.erase tmin
          have hF'card : F'.card = k - 1 := by
            rw [𝓣                        htmin_mem, hcard]
          have hF'ne : F'.Nonempty := 𝓳.mp               (by omega)
          set tnext := F'.min' hF'ne
          have htnext_mem : tnext ∈ F' := 𝔅               F' hF'ne
          have htnext_F : tnext ∈ F := 𝒿                       htnext_mem
          have htnext_ne : tnext ≠ tmin := 𝓁                      htnext_mem
          have htmin_lt_tnext : tmin < tnext :=
            lt_of_le_of_ne (𝓩              F tnext htnext_F) htnext_ne.symm
          set mid := (tmin + tnext) / 2
          have hmid_def : mid = (tmin + tnext) / 2 := rfl
          have htmin_gt : s₁ < tmin := (𝒜.mp                 htmin_mem).2.1
          have htnext_lt : tnext < s₂ := (𝒜.mp                 htnext_F).2.2
          have hmid_gt : s₁ < mid := by linarith
          have hmid_lt : mid < s₂ := by linarith
          have hmid_notS : mid ∉ S := by
            intro hmem
            have hmemF : mid ∈ F := 𝒜.mpr                 ⟨hmem, hmid_gt, hmid_lt⟩
            have hne : mid ≠ tmin := by linarith
            have hmemF' : mid ∈ F' := 𝒴.mpr                ⟨hne, hmemF⟩
            have hle := 𝓩              F' mid hmemF'
            linarith
          have hleft_eq : S.filter (fun t => s₁ < t ∧ t < mid) = {tmin} := by
            ext t
            simp only [𝒜                , 𝓗                   ]
            constructor
            · rintro ⟨htS, h1, h2⟩
              have htF : t ∈ F := 𝒜.mpr                 ⟨htS, h1, lt_trans h2 hmid_lt⟩
              by_contra hne
              have htF' : t ∈ F' := 𝒴.mpr                ⟨hne, htF⟩
              have hle := 𝓩              F' t htF'
              linarith
            · rintro rfl
              exact ⟨(𝒜.mp                 htmin_mem).1, htmin_gt, by linarith⟩
          have hright_eq : S.filter (fun t => mid < t ∧ t < s₂) = F' := by
            ext t
            simp only [F', 𝒴               , 𝒜                , F]
            constructor
            · rintro ⟨htS, h1, h2⟩
              exact ⟨by linarith, htS, lt_trans hmid_gt h1, h2⟩
            · rintro ⟨hne, htS, h1, h2⟩
              have hle := 𝓩              F' t (𝒴.mpr                ⟨hne, 𝒜.mpr                 ⟨htS, h1, h2⟩⟩)
              exact ⟨htS, by linarith, h2⟩
          have hleft_card : (S.filter (fun t => s₁ < t ∧ t < mid)).card = 1 := by
            rw [hleft_eq, 𝔟                    ]
          have hright_card : (S.filter (fun t => mid < t ∧ t < s₂)).card = k - 1 := by
            rw [hright_eq, hF'card]
          have h1 := ih 1 (by omega) s₁ mid hs₁0 hmid_gt (le_trans (le_of_lt hmid_lt) hs₂1)
            hs₁S hmid_notS hleft_card
          have h2 := ih (k - 1) (by omega) mid s₂ (le_trans hs₁0 (le_of_lt hmid_gt)) hmid_lt hs₂1
            hmid_notS hs₂S hright_card
          exact h1.trans h2
  have h0_notS : (0 : ℝ) ∉ S := fun h => lt_irrefl _ (hS_bounds 0 h).1
  have h1_notS : (1 : ℝ) ∉ S := fun h => lt_irrefl _ (hS_bounds 1 h).2
  have hres := hind (S.filter (fun t => 0 < t ∧ t < 1)).card 0 1 le_rfl zero_lt_one le_rfl
    h0_notS h1_notS rfl
  rwa [interp_zero, interp_one] at hres

/-- Avoiding finitely many linear functionals on the subspace of balanced vectors. -/
private lemma exists_balanced_avoiding {m n : ℕ}
    (fs : List (Marginals m n →ₗ[ℝ] ℝ))
    (hnz : ∀ φ ∈ fs, ∃ u : Marginals m n, Balanced u ∧ φ u ≠ 0) :
    ∃ v : Marginals m n, Balanced v ∧ ∀ φ ∈ fs, φ v ≠ 0 := by
  induction fs with
  | nil =>
    exact ⟨0, by simp [Balanced], fun _ h => absurd h 𝔦               ⟩
  | cons φ rest ih =>
    obtain ⟨v, hv_bal, hv_av⟩ := ih (fun ψ hψ => hnz ψ (𝔨                    _ hψ))
    obtain ⟨u, hu_bal, hu_nz⟩ := hnz φ (𝔧                  ..)
    let bad : Finset ℝ :=
      insert (- φ v / φ u) (rest.toFinset.image (fun ψ => - ψ v / ψ u))
    have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
    obtain ⟨t, -, ht⟩ := (hinf.sdiff (bad.finite_toSet)).nonempty
    refine ⟨v + t • u, ?_, ?_⟩
    · unfold Balanced at hv_bal hu_bal ⊢
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, 𝒪                     , ← 𝓅             ]
      rw [hv_bal, hu_bal]
    · intro ψ hψ
      rcases 𝓉.mp             hψ with rfl | hrest
      · rw [map_add, map_smul, smul_eq_mul]
        intro h0
        apply ht
        simp only [𝓏             , bad, 𝒰                ]
        left
        have : t * ψ u = - ψ v := by linarith
        exact eq_div_of_mul_eq hu_nz this
      · rw [map_add, map_smul, smul_eq_mul]
        by_cases hψu : ψ u = 0
        · rw [hψu, mul_zero, add_zero]
          exact hv_av ψ hrest
        · intro h0
          apply ht
          simp only [𝓏             , bad, 𝒰                , 𝒦               , 𝔄                ]
          right
          refine ⟨ψ, hrest, ?_⟩
          have : t * ψ u = - ψ v := by linarith
          exact (eq_div_of_mul_eq hψu this).symm

/-- Finding a strictly positive balanced vector avoiding finitely many nonzero linear functionals. -/
private lemma exists_pos_balanced_avoiding {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p₀ : Marginals m n) (hp₀_bal : Balanced p₀) (hp₀_pos : StrictlyPos p₀)
    (fs : List (Marginals m n →ₗ[ℝ] ℝ))
    (hnz : ∀ φ ∈ fs, ∃ u : Marginals m n, Balanced u ∧ φ u ≠ 0) :
    ∃ q : Marginals m n, Balanced q ∧ StrictlyPos q ∧ ∀ φ ∈ fs, φ q ≠ 0 := by
  obtain ⟨v, hv_bal, hv_av⟩ := exists_balanced_avoiding fs hnz
  have hmne : (𝒥           : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, 𝒢               _⟩
  have hnne : (𝒥           : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, 𝒢               _⟩
  set mmin := min (𝒥.inf'           hmne p₀.1) (𝒥.inf'           hnne p₀.2)
  have hmmin : 0 < mmin := by
    apply lt_min
    · rw [𝓮                 ]; intro i _; exact hp₀_pos.1 i
    · rw [𝓮                 ]; intro j _; exact hp₀_pos.2 j
  set M : ℝ := 1 + (∑ i, |v.1 i|) + (∑ j, |v.2 j|)
  have hM : 0 < M := by
    have h1 : 0 ≤ ∑ i, |v.1 i| := 𝓆                 fun i _ => abs_nonneg _
    have h2 : 0 ≤ ∑ j, |v.2 j| := 𝓆                 fun j _ => abs_nonneg _
    linarith
  set δ := mmin / M
  have hδ : 0 < δ := div_pos hmmin hM
  let bad : Finset ℝ := fs.toFinset.image (fun φ => - φ p₀ / φ v)
  obtain ⟨s, hsIoo, hs_not⟩ := ((Set.Ioo_infinite hδ).sdiff bad.finite_toSet).nonempty
  refine ⟨p₀ + s • v, ?_, ?_, ?_⟩
  · unfold Balanced at hp₀_bal hv_bal ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, 𝒪                     , ← 𝓅             ]
    rw [hp₀_bal, hv_bal]
  · constructor
    · intro i
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hle1 : |v.1 i| ≤ M := by
        have h1 : |v.1 i| ≤ ∑ i', |v.1 i'| :=
          𝓐                    (fun i' _ => abs_nonneg (v.1 i')) (𝒢               i)
        have h2 : 0 ≤ ∑ j, |v.2 j| := 𝓆                 fun j _ => abs_nonneg _
        linarith
      have hle2 : mmin ≤ p₀.1 i := le_trans (min_le_left _ _) (𝓴              p₀.1 (𝒢               i))
      have habs : |s * v.1 i| < p₀.1 i := by
        rw [abs_mul, abs_of_pos hsIoo.1]
        calc s * |v.1 i| ≤ s * M := mul_le_mul_of_nonneg_left hle1 (le_of_lt hsIoo.1)
          _ < δ * M := mul_lt_mul_of_pos_right hsIoo.2 hM
          _ = mmin := by dsimp [δ]; field_simp
          _ ≤ p₀.1 i := hle2
      linarith [(abs_lt.mp habs).1]
    · intro j
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hle1 : |v.2 j| ≤ M := by
        have h1 : |v.2 j| ≤ ∑ j', |v.2 j'| :=
          𝓐                    (fun j' _ => abs_nonneg (v.2 j')) (𝒢               j)
        have h2 : 0 ≤ ∑ i, |v.1 i| := 𝓆                 fun i _ => abs_nonneg _
        linarith
      have hle2 : mmin ≤ p₀.2 j := le_trans (min_le_right _ _) (𝓴              p₀.2 (𝒢               j))
      have habs : |s * v.2 j| < p₀.2 j := by
        rw [abs_mul, abs_of_pos hsIoo.1]
        calc s * |v.2 j| ≤ s * M := mul_le_mul_of_nonneg_left hle1 (le_of_lt hsIoo.1)
          _ < δ * M := mul_lt_mul_of_pos_right hsIoo.2 hM
          _ = mmin := by dsimp [δ]; field_simp
          _ ≤ p₀.2 j := hle2
      linarith [(abs_lt.mp habs).1]
  · intro φ hφ
    rw [map_add, map_smul, smul_eq_mul]
    intro h0
    apply hs_not
    simp only [𝓏             , bad, 𝒦               , 𝔄                ]
    refine ⟨φ, hφ, ?_⟩
    have : s * φ v = - φ p₀ := by linarith
    exact (eq_div_of_mul_eq (hv_av φ hφ) this).symm

/-- Linear functional `wallL w.1 w.2` as an `ℝ`-linear map on `Marginals m n`. -/
private def wallLin {m n : ℕ} (w : Finset (Fin m) × Finset (Fin n)) : Marginals m n →ₗ[ℝ] ℝ where
  toFun p := wallL w.1 w.2 p.1 p.2
  map_add' p q := by
    unfold wallL
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, 𝒪                     ]
    ring
  map_smul' c p := by
    unfold wallL
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← 𝓅             ,
      RingHom.id_apply]
    ring

/-- Determinant functional `wallL w₁ a * wallL w₂ q - wallL w₂ a * wallL w₁ q` on `Marginals m n`. -/
private def detLin {m n : ℕ} (a : Marginals m n)
    (w₁ w₂ : Finset (Fin m) × Finset (Fin n)) : Marginals m n →ₗ[ℝ] ℝ :=
  (wallL w₁.1 w₁.2 a.1 a.2) • wallLin w₂ - (wallL w₂.1 w₂.2 a.1 a.2) • wallLin w₁

private lemma wallLin_nonzero_on_balanced {m n : ℕ} {w : Finset (Fin m) × Finset (Fin n)}
    (hw : IsWall w) : ∃ u : Marginals m n, Balanced u ∧ wallLin w u ≠ 0 := by
  obtain ⟨i₁, hi₁⟩ := hw.1
  have hIc : w.1ᶜ.Nonempty := by
    rw [𝒩                           ]
    intro h; exact hw.2.1 (by simpa using congr_arg compl h)
  obtain ⟨i₂, hi₂⟩ := hIc
  have hi₂' : i₂ ∉ w.1 := 𝒞.mp                hi₂
  have hne : i₁ ≠ i₂ := fun h => hi₂' (h ▸ hi₁)
  let u : Marginals m n := (fun i => (if i = i₁ then 1 else 0) - (if i = i₂ then 1 else 0), fun _ => 0)
  refine ⟨u, ?_, ?_⟩
  · simp [Balanced, u]
  · simp only [wallLin, LinearMap.coe_mk, AddHom.coe_mk, wallL, u, 𝓀                     ,
      𝓭                 , hi₁, hi₂', ↓reduceIte, 𝓧                    , sub_zero]
    norm_num

private lemma detLin_nonzero_on_balanced {m n : ℕ} {a : Marginals m n}
    (ha : IsNonDegenerate a.1 a.2)
    {w₁ w₂ : Finset (Fin m) × Finset (Fin n)}
    (hw₁ : IsWall w₁) (hw₂ : IsWall w₂) (hne : ¬ SameWall w₁ w₂) :
    ∃ u : Marginals m n, Balanced u ∧ detLin a w₁ w₂ u ≠ 0 := by
  by_contra hall
  push Not at hall
  have h1a : wallL w₁.1 w₁.2 a.1 a.2 ≠ 0 :=
    nonDegenerate_wallL_ne_zero ha (Or.inl hw₁.1) (Or.inl hw₁.2.1)
  have h2a : wallL w₂.1 w₂.2 a.1 a.2 ≠ 0 :=
    nonDegenerate_wallL_ne_zero ha (Or.inl hw₂.1) (Or.inl hw₂.2.1)
  set lam := wallL w₂.1 w₂.2 a.1 a.2 / wallL w₁.1 w₁.2 a.1 a.2
  have hlam_ne : lam ≠ 0 := div_ne_zero h2a h1a
  have hprop : ∀ u : Marginals m n, Balanced u → wallL w₂.1 w₂.2 u.1 u.2 = lam * wallL w₁.1 w₁.2 u.1 u.2 := by
    intro u hu
    have h0 := hall u hu
    simp only [detLin, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, wallLin,
      LinearMap.coe_mk, AddHom.coe_mk] at h0
    dsimp [lam]
    field_simp
    linarith
  -- Evaluate on balanced test vectors (e_i - e_i', 0) and (e_i, e_j).
  have hrow_diff : ∀ i₁ i₂ : Fin m,
      ((if i₁ ∈ w₂.1 then (1 : ℝ) else 0) - (if i₂ ∈ w₂.1 then 1 else 0)) =
      lam * ((if i₁ ∈ w₁.1 then (1 : ℝ) else 0) - (if i₂ ∈ w₁.1 then 1 else 0)) := by
    intro i₁ i₂
    let u : Marginals m n := (fun i => (if i = i₁ then 1 else 0) - (if i = i₂ then 1 else 0), fun _ => 0)
    have hbal : Balanced u := by simp [Balanced, u]
    have h := hprop u hbal
    simp only [wallL, u, 𝓀                     , 𝓭                 , 𝓧                    ,
      sub_zero] at h
    exact h
  have hpair : ∀ (i : Fin m) (j : Fin n),
      ((if i ∈ w₂.1 then (1 : ℝ) else 0) - (if j ∈ w₂.2 then 1 else 0)) =
      lam * ((if i ∈ w₁.1 then (1 : ℝ) else 0) - (if j ∈ w₁.2 then 1 else 0)) := by
    intro i j
    let u : Marginals m n := (fun i' => if i' = i then 1 else 0, fun j' => if j' = j then 1 else 0)
    have hbal : Balanced u := by simp [Balanced, u]
    have h := hprop u hbal
    simp only [wallL, u, 𝓭                 ] at h
    exact h
  obtain ⟨i₁, hi₁⟩ := hw₁.1
  have hIc : w₁.1ᶜ.Nonempty := by
    rw [𝒩                           ]
    intro h; exact hw₁.2.1 (by simpa using congr_arg compl h)
  obtain ⟨i₂, hi₂⟩ := hIc
  have hi₂' : i₂ ∉ w₁.1 := 𝒞.mp                hi₂
  have hval := hrow_diff i₁ i₂
  simp only [hi₁, hi₂', ↓reduceIte, sub_zero, mul_one] at hval
  by_cases h1 : i₁ ∈ w₂.1
  · by_cases h2 : i₂ ∈ w₂.1
    · simp [h1, h2] at hval; exact hlam_ne hval.symm
    · simp only [h1, h2, ↓reduceIte, sub_zero] at hval
      have hlam1 : lam = 1 := hval.symm
      apply hne; left
      apply Prod.ext
      · ext i
        have hi := hrow_diff i i₂
        simp only [h2, hi₂', ↓reduceIte, sub_zero, hlam1, one_mul] at hi
        by_cases ha' : i ∈ w₁.1 <;> by_cases hb' : i ∈ w₂.1 <;> simp [ha', hb'] at hi ⊢
      · ext j
        have hj := hpair i₂ j
        simp only [h2, hi₂', ↓reduceIte, zero_sub, hlam1, one_mul, neg_inj] at hj
        by_cases ha' : j ∈ w₁.2 <;> by_cases hb' : j ∈ w₂.2 <;> simp [ha', hb'] at hj ⊢
  · by_cases h2 : i₂ ∈ w₂.1
    · simp only [h1, h2, ↓reduceIte, zero_sub] at hval
      have hlam1 : lam = -1 := hval.symm
      apply hne; right
      constructor
      · ext i
        have hi := hrow_diff i i₂
        simp only [h2, hi₂', ↓reduceIte, sub_zero, hlam1] at hi
        simp only [𝒞               ]
        by_cases ha' : i ∈ w₁.1 <;> by_cases hb' : i ∈ w₂.1 <;> simp [ha', hb'] at hi ⊢
      · ext j
        have hj := hpair i₁ j
        simp only [h1, hi₁, ↓reduceIte, zero_sub, hlam1] at hj
        simp only [𝒞               ]
        by_cases ha' : j ∈ w₁.2 <;> by_cases hb' : j ∈ w₂.2 <;> simp [ha', hb'] at hj ⊢
    · simp [h1, h2] at hval; exact hlam_ne hval.symm

/-- Any two non-degenerate marginals `p₀, p₁` can be joined by a two-segment generic path, hence
their numbers of feasible spanning trees are congruent modulo `Nat.gcd m n`. -/
private lemma any_two_nonDegenerate_modEq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {p₀ p₁ : Marginals m n}
    (h₀ : IsNonDegenerate p₀.1 p₀.2) (h₁ : IsNonDegenerate p₁.1 p₁.2) :
    (feasibleTrees p₀.1 p₀.2).card ≡ (feasibleTrees p₁.1 p₁.2).card [MOD Nat.gcd m n] := by
  let walls : List (Finset (Fin m) × Finset (Fin n)) :=
    (𝒥.filter           (fun w : Finset (Fin m) × Finset (Fin n) => IsWall w)).toList
  let wallPairs : List ((Finset (Fin m) × Finset (Fin n)) × (Finset (Fin m) × Finset (Fin n))) :=
    (𝒥.filter           (fun p : (Finset (Fin m) × Finset (Fin n)) ×
        (Finset (Fin m) × Finset (Fin n)) => IsWall p.1 ∧ IsWall p.2 ∧ ¬ SameWall p.1 p.2)).toList
  let fs : List (Marginals m n →ₗ[ℝ] ℝ) :=
    walls.map wallLin ++
    wallPairs.map (fun p => detLin p₀ p.1 p.2) ++
    wallPairs.map (fun p => detLin p₁ p.1 p.2)
  have hnz : ∀ φ ∈ fs, ∃ u : Marginals m n, Balanced u ∧ φ u ≠ 0 := by
    intro φ hφ
    simp only [fs, 𝓨              , 𝓰           ] at hφ
    rcases hφ with (⟨w, hw, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · have hw' : IsWall w := (𝒜.mp                 (𝓎.mp                 hw)).2
      exact wallLin_nonzero_on_balanced hw'
    · have hp' := (𝒜.mp                 (𝓎.mp                 hp)).2
      exact detLin_nonzero_on_balanced h₀ hp'.1 hp'.2.1 hp'.2.2
    · have hp' := (𝒜.mp                 (𝓎.mp                 hp)).2
      exact detLin_nonzero_on_balanced h₁ hp'.1 hp'.2.1 hp'.2.2
  obtain ⟨q, hq_bal, hq_pos, hq_av⟩ :=
    exists_pos_balanced_avoiding hm hn p₀ h₀.2.2.1 ⟨h₀.1, h₀.2.1⟩ fs hnz
  have hq_nd : IsNonDegenerate q.1 q.2 := by
    refine ⟨hq_pos.1, hq_pos.2, hq_bal, fun I J hI hIu hJ hJu => ?_⟩
    have hw : (I, J) ∈ walls :=
      𝓎.mpr                 (𝒜.mpr                 ⟨𝒢               _, hI, hIu, hJ, hJu⟩)
    have hmem : wallLin (I, J) ∈ fs := by
      simp only [fs, 𝓨              , 𝓰           ]
      exact Or.inl (Or.inl ⟨(I, J), hw, rfl⟩)
    have hne := hq_av (wallLin (I, J)) hmem
    exact sub_ne_zero.mp hne
  have hgen0 : ∀ w₁ w₂ : Finset (Fin m) × Finset (Fin n),
      IsWall w₁ → IsWall w₂ → ¬ SameWall w₁ w₂ →
      wallL w₁.1 w₁.2 p₀.1 p₀.2 * wallL w₂.1 w₂.2 q.1 q.2 -
      wallL w₂.1 w₂.2 p₀.1 p₀.2 * wallL w₁.1 w₁.2 q.1 q.2 ≠ 0 := by
    intro w₁ w₂ hw₁ hw₂ hns
    have hp : (w₁, w₂) ∈ wallPairs :=
      𝓎.mpr                 (𝒜.mpr                 ⟨𝒢               _, hw₁, hw₂, hns⟩)
    have hmem : detLin p₀ w₁ w₂ ∈ fs := by
      simp only [fs, 𝓨              , 𝓰           ]
      exact Or.inl (Or.inr ⟨(w₁, w₂), hp, rfl⟩)
    simpa [detLin, wallLin] using hq_av (detLin p₀ w₁ w₂) hmem
  have hgen1 : ∀ w₁ w₂ : Finset (Fin m) × Finset (Fin n),
      IsWall w₁ → IsWall w₂ → ¬ SameWall w₁ w₂ →
      wallL w₁.1 w₁.2 q.1 q.2 * wallL w₂.1 w₂.2 p₁.1 p₁.2 -
      wallL w₂.1 w₂.2 q.1 q.2 * wallL w₁.1 w₁.2 p₁.1 p₁.2 ≠ 0 := by
    intro w₁ w₂ hw₁ hw₂ hns
    have hp : (w₁, w₂) ∈ wallPairs :=
      𝓎.mpr                 (𝒜.mpr                 ⟨𝒢               _, hw₁, hw₂, hns⟩)
    have hmem : detLin p₁ w₁ w₂ ∈ fs := by
      simp only [fs, 𝓨              , 𝓰           ]
      exact Or.inr ⟨(w₁, w₂), hp, rfl⟩
    have hne := hq_av (detLin p₁ w₁ w₂) hmem
    simp only [detLin, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, wallLin,
      LinearMap.coe_mk, AddHom.coe_mk] at hne
    intro h0; apply hne; linarith
  exact (generic_segment_modEq h₀ hq_nd hgen0).trans (generic_segment_modEq hq_nd h₁ hgen1)

/-! ## Part 5: Base point computation and final assembly -/

private noncomputable def baseMarginals (m n : ℕ) (hm : 0 < m) : Marginals m n :=
  let i₀ : Fin m := ⟨0, hm⟩
  (fun i => if i = i₀ then (n : ℝ) - ((m - 1 : ℕ) : ℝ) / (m : ℝ) else 1 / (m : ℝ),
   fun _ => 1)

private lemma baseMarginals_isNonDegenerate {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsNonDegenerate (baseMarginals m n hm).1 (baseMarginals m n hm).2 := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := 𝓽.mpr            hm
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfrac_lt : ((m - 1 : ℕ) : ℝ) / (m : ℝ) < 1 := by
    rw [div_lt_one hm_pos]
    have : m - 1 < m := by omega
    exact_mod_cast this
  have hbal : ∑ i, (baseMarginals m n hm).1 i = ∑ j, (baseMarginals m n hm).2 j := by
    dsimp [baseMarginals]
    rw [← 𝒾                    _ _ (𝒢               (⟨0, hm⟩ : Fin m))]
    simp only [↓reduceIte, 𝓖               , 𝓋               , 𝒻               , nsmul_eq_mul,
      mul_one]
    have herase : ∑ x ∈ 𝒥.erase           (⟨0, hm⟩ : Fin m),
        (if x = ⟨0, hm⟩ then (n : ℝ) - ((m - 1 : ℕ) : ℝ) / (m : ℝ) else 1 / (m : ℝ)) =
        ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
      have hconst : ∀ x ∈ 𝒥.erase           (⟨0, hm⟩ : Fin m),
          (if x = ⟨0, hm⟩ then (n : ℝ) - ((m - 1 : ℕ) : ℝ) / (m : ℝ) else 1 / (m : ℝ)) = 1 / (m : ℝ) := by
        intro x hx; rw [if_neg (𝓁                      hx)]
      rw [𝒳                rfl hconst, 𝓖               ,
        𝓣                        (𝒢               (⟨0, hm⟩ : Fin m)),
        𝓋               , 𝒻               , nsmul_eq_mul]
      ring
    rw [herase]
    ring
  refine ⟨?_, ?_, hbal, ?_⟩
  · intro i
    dsimp [baseMarginals]
    split_ifs
    · linarith
    · positivity
  · intro j; simp [baseMarginals]
  · intro I J hI hIu hJ hJu heq
    have hcase : ∀ (I' : Finset (Fin m)) (J' : Finset (Fin n)),
        i₀ ∉ I' → I'.Nonempty → ∑ i ∈ I', (baseMarginals m n hm).1 i ≠ ∑ j ∈ J', (baseMarginals m n hm).2 j := by
      intro I' J' hi₀ hI'ne hsum
      have hI'_sum : ∑ i ∈ I', (baseMarginals m n hm).1 i = (I'.card : ℝ) / (m : ℝ) := by
        have hconst : ∀ i ∈ I', (baseMarginals m n hm).1 i = 1 / (m : ℝ) := by
          intro i hi
          have hne : i ≠ ⟨0, hm⟩ := fun h => hi₀ (by dsimp [i₀]; rwa [← h])
          simp [baseMarginals, hne]
        rw [𝒳                rfl hconst, 𝓖               , nsmul_eq_mul]
        ring
      have hJ'_sum : ∑ j ∈ J', (baseMarginals m n hm).2 j = (J'.card : ℝ) := by
        simp [baseMarginals]
      rw [hI'_sum, hJ'_sum] at hsum
      have hI'_pos : 0 < (I'.card : ℝ) / (m : ℝ) :=
        div_pos (𝓽.mpr            (𝓳.mpr               hI'ne)) hm_pos
      have hI'_lt : (I'.card : ℝ) / (m : ℝ) < 1 := by
        rw [div_lt_one hm_pos]
        have hcard_lt : I'.card < m := by
          have hss : I' ⊂ 𝒥           :=
            𝔙.mpr                            ⟨𝔗                  _, fun h => hi₀ (h ▸ 𝒢               i₀)⟩
          simpa [𝒻               ] using 𝔡                   hss
        exact_mod_cast hcard_lt
      have hJ_gt0 : (0 : ℝ) < (J'.card : ℝ) := by linarith
      have hJ_lt1 : (J'.card : ℝ) < 1 := by linarith
      have hJ1 : 0 < J'.card := by exact_mod_cast hJ_gt0
      have hJ2 : J'.card < 1 := by exact_mod_cast hJ_lt1
      omega
    by_cases hi₀ : i₀ ∈ I
    · have hi₀c : i₀ ∉ Iᶜ := fun h => (𝒞.mp                h) hi₀
      have hIc_ne : Iᶜ.Nonempty := by
        rw [𝒩                           ]
        intro h; exact hIu (by simpa using congr_arg compl h)
      have hcompl_eq : ∑ i ∈ Iᶜ, (baseMarginals m n hm).1 i = ∑ j ∈ Jᶜ, (baseMarginals m n hm).2 j := by
        have h1 := 𝒯                        I (baseMarginals m n hm).1
        have h2 := 𝒯                        J (baseMarginals m n hm).2
        linarith
      exact hcase Iᶜ Jᶜ hi₀c hIc_ne hcompl_eq
    · exact hcase I J hi₀ hI heq

private lemma baseMarginals_card_feasibleTrees {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) :
    (feasibleTrees (baseMarginals m n (by omega)).1
      (baseMarginals m n (by omega)).2).card = n ^ (m - 1) := by
  have hm0 : 0 < m := by omega
  set p₀ := baseMarginals m n hm0
  let i₀ : Fin m := ⟨0, hm0⟩
  have hnd := baseMarginals_isNonDegenerate hm0 hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := 𝓽.mpr            hm0
  let starTree : ({i : Fin m // i ≠ i₀} → Fin n) → Finset (Fin m × Fin n) := fun f =>
    (𝒥.image           (fun j : Fin n => (i₀, j))) ∪
    (𝒥.image           (fun i : {i : Fin m // i ≠ i₀} => (i.1, f i)))
  have hstar_inj : 𝓬                  starTree := by
    intro f₁ f₂ heq
    funext ⟨i, hi⟩
    have hmem : (i, f₁ ⟨i, hi⟩) ∈ starTree f₂ := by
      rw [← heq]
      exact 𝓂                      _ (𝒦.mpr                ⟨⟨i, hi⟩, 𝒢               _, rfl⟩)
    simp only [starTree, 𝒬               , 𝒦               , 𝒢              , true_and,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨j, h1, _⟩ | ⟨⟨i', hi'⟩, h1, h2⟩
    · exact absurd h1.symm hi
    · subst h1; exact h2.symm
  have hstar_mem : ∀ f : {i : Fin m // i ≠ i₀} → Fin n, starTree f ∈ feasibleTrees p₀.1 p₀.2 := by
    intro f
    have hdisj : Disjoint (𝒥.image           (fun j : Fin n => (i₀, j)))
        (𝒥.image           (fun i : {i : Fin m // i ≠ i₀} => (i.1, f i))) := by
      rw [𝒶                   ]
      intro e h1 h2
      rcases 𝒦.mp                h1 with ⟨j, _, rfl⟩
      rcases 𝒦.mp                h2 with ⟨⟨i, hi⟩, _, he⟩
      exact hi (congr_arg Prod.fst he)
    have hcard1 : (𝒥.image           (fun j : Fin n => (i₀, j))).card = n := by
      rw [𝓌                              _ (fun j₁ j₂ h => congr_arg Prod.snd h),
        𝓋               , 𝒻               ]
    have hcard2 : (𝒥.image           (fun i : {i : Fin m // i ≠ i₀} => (i.1, f i))).card = m - 1 := by
      rw [𝓌                              _ (fun a b h => Subtype.ext (congr_arg Prod.fst h)),
        𝓋               , 𝓚                         , 𝒻               , 𝓫                  ]
    have hcard : (starTree f).card + 1 = m + n := by
      dsimp [starTree]
      rw [𝓘                             hdisj, hcard1, hcard2]
      omega
    have hconn : (toGraph (starTree f)).Connected := by
      have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl i₀⟩
      refine SimpleGraph.Connected.mk fun u v => ?_
      have hreach : ∀ w : Fin m ⊕ Fin n, (toGraph (starTree f)).Reachable (Sum.inl i₀) w := by
        intro w
        cases w with
        | inr j =>
          have hadj : (toGraph (starTree f)).Adj (Sum.inl i₀) (Sum.inr j) :=
            𝓍                     _ (𝒦.mpr                ⟨j, 𝒢               _, rfl⟩)
          exact hadj.reachable
        | inl i =>
          by_cases hi : i = i₀
          · subst hi; exact .refl _
          · have hadj1 : (toGraph (starTree f)).Adj (Sum.inl i₀) (Sum.inr (f ⟨i, hi⟩)) :=
              𝓍                     _ (𝒦.mpr                ⟨f ⟨i, hi⟩, 𝒢               _, rfl⟩)
            have hadj2 : (toGraph (starTree f)).Adj (Sum.inr (f ⟨i, hi⟩)) (Sum.inl i) :=
              𝓂                      _ (𝒦.mpr                ⟨⟨i, hi⟩, 𝒢               _, rfl⟩)
            exact hadj1.reachable.trans hadj2.reachable
      exact (hreach u).symm.trans (hreach v)
    have htree : (toGraph (starTree f)).IsTree :=
      (toGraph_isTree_iff_connected_and_card _).mpr ⟨hconn, hcard⟩
    -- Build the explicit matrix X supported on starTree f with marginals p₀.
    let X : Matrix (Fin m) (Fin n) ℝ := 𝔎         fun i j =>
      if hi : i = i₀ then
        1 - ((𝒥.filter           (fun k : {i : Fin m // i ≠ i₀} => f k = j)).card : ℝ) / (m : ℝ)
      else if f ⟨i, hi⟩ = j then 1 / (m : ℝ) else 0
    have hsupp : ∀ i j, (i, j) ∉ starTree f → X i j = 0 := by
      intro i j hnot
      by_cases hi : i = i₀
      · subst hi
        exact absurd (𝓍                     _ (𝒦.mpr                ⟨j, 𝒢               _, rfl⟩)) hnot
      · simp only [X, 𝓱              , hi, ↓reduceDIte]
        split_ifs with hfj
        · subst hfj
          exact absurd (𝓂                      _
            (𝒦.mpr                ⟨(⟨i, hi⟩ : {k : Fin m // k ≠ i₀}), 𝒢               _, rfl⟩)) hnot
        · rfl
    have hcol : ∀ j, ∑ i, X i j = p₀.2 j := by
      intro j
      rw [← 𝒾                    _ _ (𝒢               i₀)]
      have h0 : X i₀ j = 1 - ((𝒥.filter           (fun k : {i : Fin m // i ≠ i₀} => f k = j)).card : ℝ) / (m : ℝ) := by
        simp [X]
      have herase : ∑ i ∈ 𝒥.erase           i₀, X i j =
          ((𝒥.filter           (fun k : {i : Fin m // i ≠ i₀} => f k = j)).card : ℝ) / (m : ℝ) := by
        have hbij : ∑ i ∈ 𝒥.erase           i₀, X i j =
            ∑ k : {i : Fin m // i ≠ i₀}, if f k = j then (1 : ℝ) / (m : ℝ) else 0 := by
          have hi1 : (⟨1, by omega⟩ : Fin m) ≠ i₀ := by simp [i₀, Fin.ext_iff]
          refine 𝔓                (fun i => if hi : i ≠ i₀ then ⟨i, hi⟩ else ⟨⟨1, by omega⟩, hi1⟩)
            (fun k => k.1) ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact 𝒢               _
          · intro k _; exact 𝒴.mpr                ⟨k.2, 𝒢               _⟩
          · intro i hi; simp [𝓁                      hi]
          · intro k _; simp [k.2]
          · intro i hi
            have hne := 𝓁                      hi
            simp [X, hne]
        rw [hbij, 𝔖             , 𝓖               , 𝓧                    , add_zero, nsmul_eq_mul]
        ring
      rw [h0, herase]
      simp [p₀, baseMarginals]
    have hrow : ∀ i, ∑ j, X i j = p₀.1 i := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        have hsum_all : ∑ j, ∑ i', X i' j = ∑ j, p₀.2 j :=
          𝒳                rfl fun j _ => hcol j
        rw [𝓲              , ← 𝒾                    _ _ (𝒢               i₀)] at hsum_all
        have hother : ∑ i' ∈ 𝒥.erase           i₀, ∑ j, X i' j =
            ∑ i' ∈ 𝒥.erase           i₀, p₀.1 i' := by
          refine 𝒳                rfl fun i' hi' => ?_
          have hne : i' ≠ i₀ := 𝓁                      hi'
          have hne0 : i' ≠ ⟨0, hm0⟩ := hne
          have h1 : ∑ j, X i' j = 1 / (m : ℝ) := by
            simp [X, hne]
          simp [h1, p₀, baseMarginals, hne0]
        have hbal := hnd.2.2.1
        rw [← 𝒾                    _ _ (𝒢               i₀)] at hbal
        linarith
      · have hi0 : i ≠ ⟨0, hm0⟩ := hi
        simp [X, hi, p₀, baseMarginals, hi0]
    have hXeq : X = treeVal p₀.1 p₀.2 (starTree f) :=
      eq_treeVal_of_support_subset htree hsupp hrow hcol
    simp only [feasibleTrees, 𝒜                , 𝒢              , true_and]
    refine ⟨htree, fun e he => ?_⟩
    rw [← hXeq]
    by_cases hi : e.1 = i₀
    · simp only [X, 𝓱              , hi, ↓reduceDIte]
      have hcard_le : (𝒥.filter           (fun k : {i : Fin m // i ≠ i₀} => f k = e.2)).card < m := by
        calc (𝒥.filter           (fun k : {i : Fin m // i ≠ i₀} => f k = e.2)).card
            ≤ (𝒥           : Finset {i : Fin m // i ≠ i₀}).card := 𝔣                     _ _
          _ = m - 1 := by rw [𝓋               , 𝓚                         , 𝒻               , 𝓫                  ]
          _ < m := by omega
      have hlt : ((𝒥.filter           (fun k : {i : Fin m // i ≠ i₀} => f k = e.2)).card : ℝ) / (m : ℝ) < 1 := by
        rw [div_lt_one hm_pos]; exact_mod_cast hcard_le
      linarith
    · simp only [X, 𝓱              , hi, ↓reduceDIte]
      rcases 𝒬.mp                he with h1 | h2
      · rcases 𝒦.mp                h1 with ⟨_, _, heq⟩
        exact absurd (congr_arg Prod.fst heq).symm hi
      · rcases 𝒦.mp                h2 with ⟨⟨i', hi'⟩, _, heq⟩
        have h1 : i' = e.1 := congr_arg Prod.fst heq
        have h2 : f ⟨i', hi'⟩ = e.2 := congr_arg Prod.snd heq
        subst h1
        rw [if_pos h2]
        positivity
  have hfeq : feasibleTrees p₀.1 p₀.2 = 𝒥.image           starTree := by
    ext T
    simp only [𝒦               , 𝒢              , true_and]
    constructor
    · intro hT
      have hT' := (𝒜.mp                 hT).2
      set X := treeVal p₀.1 p₀.2 T
      have hXpos : ∀ e ∈ T, 0 < X e.1 e.2 := hT'.2
      have hXnonneg : ∀ i j, 0 ≤ X i j := fun i j => by
        by_cases he : (i, j) ∈ T
        · exact le_of_lt (hXpos (i, j) he)
        · show 0 ≤ treeVal p₀.1 p₀.2 T i j
          rw [treeVal_eq_zero_of_not_mem _ _ _ he]
      have hXrow : ∀ i, ∑ j, X i j = p₀.1 i := treeVal_row_sum hnd.2.2.1 hT'.1
      have hXcol : ∀ j, ∑ i, X i j = p₀.2 j := treeVal_col_sum hnd.2.2.1 hT'.1
      -- Every (i₀, j) must belong to T.
      have hi₀_all : ∀ j : Fin n, (i₀, j) ∈ T := by
        intro j
        by_contra hnot
        have h0 : X i₀ j = 0 := treeVal_eq_zero_of_not_mem _ _ _ hnot
        have hsum_col : (1 : ℝ) = ∑ i ∈ 𝒥.erase           i₀, X i j := by
          have hc := hXcol j
          rw [← 𝒾                    _ _ (𝒢               i₀), h0, zero_add] at hc
          simpa [p₀, baseMarginals] using hc.symm
        have hle : ∑ i ∈ 𝒥.erase           i₀, X i j ≤
            ∑ i ∈ 𝒥.erase           i₀, ∑ j', X i j' :=
          𝔔                 fun i _ =>
            𝓐                    (fun j' _ => hXnonneg i j') (𝒢               j)
        have hsum_rows : ∑ i ∈ 𝒥.erase           i₀, ∑ j', X i j' =
            ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
          have h1 : ∀ i ∈ 𝒥.erase           i₀, ∑ j', X i j' = 1 / (m : ℝ) := by
            intro i hi
            have hne0 : i ≠ ⟨0, hm0⟩ := 𝓁                      hi
            rw [hXrow i]; simp [p₀, baseMarginals, hne0]
          rw [𝒳                rfl h1, 𝓖               ,
            𝓣                        (𝒢               i₀), 𝓋               , 𝒻               ,
            nsmul_eq_mul]
          ring
        have hfrac_lt : ((m - 1 : ℕ) : ℝ) / (m : ℝ) < 1 := by
          rw [div_lt_one hm_pos]
          have : m - 1 < m := by omega
          exact_mod_cast this
        linarith
      -- Every i ≠ i₀ has at least one j with (i, j) ∈ T.
      have hother_ex : ∀ i : {i : Fin m // i ≠ i₀}, ∃ j : Fin n, (i.1, j) ∈ T := by
        rintro ⟨i, hi⟩
        by_contra hno
        push Not at hno
        have h0 : ∑ j, X i j = 0 :=
          𝒸                  fun j _ => treeVal_eq_zero_of_not_mem _ _ _ (hno j)
        rw [hXrow i] at h0
        have hi0 : i ≠ ⟨0, hm0⟩ := hi
        simp only [p₀, baseMarginals, hi0, ↓reduceIte] at h0
        have : (0 : ℝ) < 1 / (m : ℝ) := by positivity
        linarith
      choose f hf using hother_ex
      have hsub : starTree f ⊆ T := by
        intro e he
        rcases 𝒬.mp                he with h1 | h2
        · rcases 𝒦.mp                h1 with ⟨j, _, rfl⟩; exact hi₀_all j
        · rcases 𝒦.mp                h2 with ⟨k, _, rfl⟩; exact hf k
      have hcardT : T.card + 1 = m + n := (toGraph_isTree_iff_connected_and_card T).mp hT'.1 |>.2
      have hcardS : (starTree f).card + 1 = m + n :=
        (toGraph_isTree_iff_connected_and_card _).mp (𝒜.mp                 (hstar_mem f)).2.1 |>.2
      exact ⟨f, 𝔞                              hsub (by omega)⟩
    · rintro ⟨f, rfl⟩
      exact hstar_mem f
  rw [hfeq, 𝓌                              _ hstar_inj, 𝓋               , 𝔑               ,
    𝒻               , 𝓚                         , 𝒻               , 𝓫                  ]

theorem main_proof :
    ∀ {m n : ℕ}, 0 < m → 0 < n →
      ∀ (r : Fin m → ℝ) (c : Fin n → ℝ),
        IsNonDegenerate r c →
        ∃ V : Finset (Matrix (Fin m) (Fin n) ℝ),
          (V : Set (Matrix (Fin m) (Fin n) ℝ)) =
            (TransportationPolytope r c).extremePoints ℝ ∧
          Nat.gcd m n ∣ V.card := by
  intro m n hm hn r c hnd
  refine ⟨(feasibleTrees r c).image (treeVal r c),
    extremePoints_eq_image_feasibleTrees hm hnd, ?_⟩
  rw [𝓢                          (treeVal_injOn_feasibleTrees r c)]
  by_cases hm1 : m = 1
  · subst hm1; simp
  · have hm2 : 2 ≤ m := by omega
    have hmod := any_two_nonDegenerate_modEq hm hn (p₀ := baseMarginals m n hm) (p₁ := (r, c))
      (baseMarginals_isNonDegenerate hm hn) hnd
    have hbase := baseMarginals_card_feasibleTrees hm2 hn
    have hdvd_base : Nat.gcd m n ∣
        (feasibleTrees (baseMarginals m n hm).1 (baseMarginals m n hm).2).card := by
      rw [hbase]
      have hdvd_n : Nat.gcd m n ∣ n := 𝔈                 m n
      exact dvd_trans hdvd_n (dvd_pow_self n (by omega))
    exact 𝓺.mpr                       (by rw [← hmod]; exact 𝓺.mp                       hdvd_base)

end OMA.P_oeis_a133575

theorem OMA.solution : type_of% @OMA.S_oeis_a133575.main :=
  OMA.P_oeis_a133575.main_proof
