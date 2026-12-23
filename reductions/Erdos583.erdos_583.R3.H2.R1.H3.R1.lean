import OMAReductions.R_Erdos583_erdos_583_R3_H2_R1

/-!
# Gallai's path decomposition on `H3`: unconditional proof for all acyclic graphs and cyclic parity split

This reduction unconditionally proves Gallai's path decomposition bound for every finite simple
acyclic graph `G : SimpleGraph (Fin n)`: we prove by strong induction on `|E(G)|` that `G` admits
an edge-disjoint decomposition `D` into simple path subgraphs with `2 * D.card ≤ |Odd(G)| ≤ n`,
hence `D.card ≤ ⌈(n : ℚ) / 2⌉₊`.

On the remaining cyclic graphs (`¬ G.IsAcyclic`) inside `R3.H2.R1.H3`, we split into two disjoint,
non-vacuous residual hypotheses:
* `H1`: cyclic graphs in which every vertex has odd degree (the Lovasz 1968 odd-degree regime,
  witnessed e.g. by the Petersen graph on `n = 10`, which is connected, 3-regular, cyclic, and non-Hamiltonian),
* `H2`: cyclic graphs having at least one even-degree vertex (the open core, witnessed e.g. by
  `C_4` with a `P_4` attached on `n = 8`).
-/

namespace OMA.R_Erdos583_erdos_583_R3_H2_R1_H3_R1

open SimpleGraph Erdos583

section Helpers

private def liftSubgraph {V : Type*} {G' G : SimpleGraph V} (hle : G' ≤ G)
    (H' : G'.Subgraph) : G.Subgraph where
  verts := H'.verts
  Adj u v := H'.Adj u v
  adj_sub h := hle (H'.adj_sub h)
  edge_vert h := H'.edge_vert h
  symm := H'.symm

private lemma edgeSet_liftSubgraph {V : Type*} {G' G : SimpleGraph V} (hle : G' ≤ G)
    (H' : G'.Subgraph) : (liftSubgraph hle H').edgeSet = H'.edgeSet := by
  ext e
  induction e using Sym2.inductionOn with
  | hf u v => rfl

private lemma liftSubgraph_toSubgraph {V : Type*} {G' G : SimpleGraph V} (hle : G' ≤ G)
    {u v : V} (p : G'.Walk u v) :
    liftSubgraph hle p.toSubgraph = (p.map (SimpleGraph.Hom.ofLE hle)).toSubgraph := by
  ext x y
  · change x ∈ p.toSubgraph.verts ↔ x ∈ (p.map (SimpleGraph.Hom.ofLE hle)).toSubgraph.verts
    rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mem_verts_toSubgraph,
      SimpleGraph.Walk.support_map]
    simp
  · change p.toSubgraph.Adj x y ↔ (p.map (SimpleGraph.Hom.ofLE hle)).toSubgraph.Adj x y
    rw [← SimpleGraph.Subgraph.mem_edgeSet, ← SimpleGraph.Subgraph.mem_edgeSet,
      SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.edgeSet_toSubgraph]
    simp [SimpleGraph.Walk.edgeSet, SimpleGraph.Walk.edges_map]

private lemma isPathSubgraph_liftSubgraph {V : Type*} {G' G : SimpleGraph V} (hle : G' ≤ G)
    {H' : G'.Subgraph} (hH' : IsPathSubgraph H') :
    IsPathSubgraph (liftSubgraph hle H') := by
  rcases hH' with ⟨u, v, p, hp, rfl⟩
  refine ⟨u, v, p.map (SimpleGraph.Hom.ofLE hle), hp.map (fun _ _ h => h), ?_⟩
  exact liftSubgraph_toSubgraph hle p

private lemma degree_toSimpleGraph_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (C : G.ConnectedComponent) (x : C)
    [Fintype C] [DecidableRel C.toSimpleGraph.Adj] :
    C.toSimpleGraph.degree x = G.degree x.val := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz
    have hmem : z ∈ C.supp := by
      have hx : G.connectedComponentMk x.val = C := x.2
      have hreach : G.Reachable x.val z := hz.reachable
      exact (ConnectedComponent.eq.mpr hreach.symm).trans hx
    refine ⟨⟨z, hmem⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hz

private lemma exists_odd_pair_of_isAcyclic {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hacyc : G.IsAcyclic) (hne : G.edgeSet.Nonempty) :
    ∃ u v : Fin n, u ≠ v ∧ G.Reachable u v ∧ Odd (G.degree u) ∧ Odd (G.degree v) := by
  classical
  rcases hne with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf a b =>
    have hab : G.Adj a b := he
    let C : G.ConnectedComponent := G.connectedComponentMk a
    have htree : C.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent C
    have hbC : b ∈ C.supp := ConnectedComponent.eq.mpr hab.reachable.symm
    have hnt : Nontrivial C :=
      ⟨⟨a, rfl⟩, ⟨b, hbC⟩, fun h => hab.ne (congrArg Subtype.val h)⟩
    obtain ⟨u, hu1⟩ := htree.exists_vert_degree_one_of_nontrivial
    have hu_odd : Odd (C.toSimpleGraph.degree u) := by
      rw [hu1]
      exact odd_one
    obtain ⟨v, hvu, hv_odd⟩ :=
      C.toSimpleGraph.exists_ne_odd_degree_of_exists_odd_degree u hu_odd
    have hdu : C.toSimpleGraph.degree u = G.degree u.val := degree_toSimpleGraph_eq G C u
    have hdv : C.toSimpleGraph.degree v = G.degree v.val := degree_toSimpleGraph_eq G C v
    have hreach : G.Reachable u.val v.val :=
      ConnectedComponent.eq.mp (u.2.trans v.2.symm)
    exact ⟨u.val, v.val, fun h => hvu (Subtype.ext h.symm), hreach,
      hdu ▸ hu_odd, hdv ▸ hv_odd⟩

private lemma not_mem_edgeSet_of_not_mem_support {V : Type*} {G : SimpleGraph V}
    {u v w y : V} {p : G.Walk u v} (hw : w ∉ p.support) :
    s(w, y) ∉ p.edgeSet := by
  intro hmem
  exact hw (SimpleGraph.Walk.fst_mem_support_of_mem_edges p hmem)

open Classical in
private lemma path_incident_card {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n} (p : G.Walk u v), p.IsPath → u ≠ v → ∀ w : Fin n,
      (Finset.univ.filter (fun y : Fin n => s(w, y) ∈ p.edgeSet)).card =
        if w = u ∨ w = v then 1 else if w ∈ p.support then 2 else 0 := by
  intro u v p
  induction p with
  | nil =>
    intro _ huv
    exact absurd rfl huv
  | @cons a b c hadj q ih =>
    intro hp hac w
    have hq_path : q.IsPath := hp.of_cons
    have ha_not_q : a ∉ q.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    cases q with
    | nil =>
      have hset : ∀ y : Fin n, s(w, y) ∈ (SimpleGraph.Walk.cons hadj .nil).edgeSet ↔
          s(w, y) = s(a, b) := by
        intro y
        simp [SimpleGraph.Walk.edgeSet]
      by_cases hwa : w = a
      · subst hwa
        have hf : Finset.univ.filter (fun y : Fin n => s(w, y) ∈ (SimpleGraph.Walk.cons hadj .nil).edgeSet) = {b} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hset,
            Sym2.eq_iff]
          constructor
          · rintro (⟨_, rfl⟩ | ⟨hwb, _⟩)
            · rfl
            · exact absurd hwb hadj.ne
          · rintro rfl
            simp
        rw [hf]
        simp
      · by_cases hwb : w = b
        · subst hwb
          have hf : Finset.univ.filter (fun y : Fin n => s(w, y) ∈ (SimpleGraph.Walk.cons hadj .nil).edgeSet) = {a} := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hset,
              Sym2.eq_iff]
            constructor
            · rintro (⟨hba, _⟩ | ⟨_, rfl⟩)
              · exact absurd hba.symm hadj.ne
              · rfl
            · rintro rfl
              simp
          rw [hf]
          simp
        · have hf : Finset.univ.filter (fun y : Fin n => s(w, y) ∈ (SimpleGraph.Walk.cons hadj .nil).edgeSet) = ∅ := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, hset, Sym2.eq_iff]
            rintro (⟨h1, _⟩ | ⟨h2, _⟩)
            · exact hwa h1
            · exact hwb h2
          rw [hf]
          simp [hwa, hwb]
    | @cons _ d _ hadj' q' =>
      set q : G.Walk b c := SimpleGraph.Walk.cons hadj' q'
      have hbc : b ≠ c := by
        intro h
        subst h
        have hnd := hq_path.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (SimpleGraph.Walk.end_mem_support q')
      have h_ih := ih hq_path hbc w
      have hedge : ∀ y : Fin n, s(w, y) ∈ (SimpleGraph.Walk.cons hadj q).edgeSet ↔
          s(w, y) = s(a, b) ∨ s(w, y) ∈ q.edgeSet := by
        intro y
        simp [SimpleGraph.Walk.edgeSet]
      by_cases hwa : w = a
      · subst hwa
        have hf : Finset.univ.filter (fun y : Fin n => s(w, y) ∈ (SimpleGraph.Walk.cons hadj q).edgeSet) = {b} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hedge]
          constructor
          · rintro (heq | hmem)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, rfl⟩ | ⟨hwb, _⟩
              · rfl
              · exact absurd hwb hadj.ne
            · exact absurd hmem (not_mem_edgeSet_of_not_mem_support ha_not_q)
          · rintro rfl
            exact Or.inl rfl
        rw [hf]
        simp
      · by_cases hwb : w = b
        · subst hwb
          have ha_not_mem : a ∉ Finset.univ.filter (fun y : Fin n => s(w, y) ∈ q.edgeSet) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [Sym2.eq_swap]
            exact not_mem_edgeSet_of_not_mem_support ha_not_q
          have hf : Finset.univ.filter (fun y : Fin n => s(w, y) ∈ (SimpleGraph.Walk.cons hadj q).edgeSet) =
              insert a (Finset.univ.filter (fun y : Fin n => s(w, y) ∈ q.edgeSet)) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hedge]
            constructor
            · rintro (heq | hmem)
              · left
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨hba, _⟩ | ⟨_, rfl⟩
                · exact absurd hba.symm hadj.ne
                · rfl
              · exact Or.inr hmem
            · rintro (rfl | hmem)
              · exact Or.inl Sym2.eq_swap
              · exact Or.inr hmem
          rw [hf, Finset.card_insert_of_notMem ha_not_mem, h_ih]
          simp [hwa, hbc]
        · have hf : Finset.univ.filter (fun y : Fin n => s(w, y) ∈ (SimpleGraph.Walk.cons hadj q).edgeSet) =
              Finset.univ.filter (fun y : Fin n => s(w, y) ∈ q.edgeSet) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hedge]
            constructor
            · rintro (heq | hmem)
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact absurd h1 hwa
                · exact absurd h2 hwb
              · exact hmem
            · exact Or.inr
          rw [hf, h_ih]
          simp [hwa, hwb]

private lemma degree_deleteEdges_path {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {u v : Fin n} (p : G.Walk u v) (hp : p.IsPath)
    (huv : u ≠ v) (w : Fin n) [DecidableRel (G.deleteEdges p.edgeSet).Adj] :
    (G.deleteEdges p.edgeSet).degree w +
      (if w = u ∨ w = v then 1 else if w ∈ p.support then 2 else 0) = G.degree w := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := G.neighborFinset w) (p := fun y => s(w, y) ∈ p.edgeSet)
  have hdel : (G.deleteEdges p.edgeSet).neighborFinset w =
      (G.neighborFinset w).filter (fun y => s(w, y) ∉ p.edgeSet) := by
    ext y
    simp [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
  have hinc : (G.neighborFinset w).filter (fun y => s(w, y) ∈ p.edgeSet) =
      Finset.univ.filter (fun y : Fin n => s(w, y) ∈ p.edgeSet) := by
    ext y
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    intro hmem
    exact SimpleGraph.Walk.edges_subset_edgeSet p hmem
  rw [hdel]
  have hcard := path_incident_card p hp huv w
  rw [← hinc] at hcard
  omega

private lemma acyclic_path_decomp_aux :
    ∀ (m : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsAcyclic →
      G.edgeFinset.card ≤ m →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        2 * D.card ≤ (Finset.univ.filter (fun v : Fin n => Odd (G.degree v))).card := by
  intro m
  induction m with
  | zero =>
    intro n G _ _ hcard
    have hempty : G.edgeSet = ∅ := by
      have h0 : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      have : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr he
      rw [h0] at this
      exact Finset.notMem_empty e this
    refine ⟨∅, by simp, ?_, by simp⟩
    refine ⟨by simp, ?_⟩
    simp [hempty]
  | succ m ih =>
    intro n G _ hacyc hcard
    classical
    by_cases hempty : G.edgeSet = ∅
    · refine ⟨∅, by simp, ?_, by simp⟩
      refine ⟨by simp, ?_⟩
      simp [hempty]
    · have hne : G.edgeSet.Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨u, v, huv, hreach, hu_odd, hv_odd⟩ := exists_odd_pair_of_isAcyclic G hacyc hne
      obtain ⟨p, hp⟩ := hreach.exists_isPath
      let G' : SimpleGraph (Fin n) := G.deleteEdges p.edgeSet
      have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hp_ne : p.edgeSet.Nonempty := by
        cases p with
        | nil => exact absurd rfl huv
        | @cons _ b _ hadj q =>
          exact ⟨s(u, b), by simp [SimpleGraph.Walk.edgeSet]⟩
      have hsub_ssub : G'.edgeFinset ⊂ G.edgeFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono hle he
        · intro heq
          rcases hp_ne with ⟨e, he⟩
          have heG : e ∈ G.edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.Walk.edges_subset_edgeSet p he)
          rw [← heq, SimpleGraph.mem_edgeFinset] at heG
          dsimp only [G'] at heG
          rw [SimpleGraph.edgeSet_deleteEdges] at heG
          exact heG.2 he
      have hcard_lt : G'.edgeFinset.card < G.edgeFinset.card := Finset.card_lt_card hsub_ssub
      obtain ⟨D', hpath', hdecomp', hbound'⟩ := ih G' (hacyc.anti hle) (by omega)
      let D : Finset G.Subgraph := insert p.toSubgraph (D'.image (liftSubgraph hle))
      have hdisj_p : ∀ H' ∈ D', Disjoint p.toSubgraph.edgeSet (liftSubgraph hle H').edgeSet := by
        intro H' _
        rw [SimpleGraph.Walk.edgeSet_toSubgraph, edgeSet_liftSubgraph, Set.disjoint_left]
        intro e hep heH'
        have heG' : e ∈ G'.edgeSet := H'.edgeSet_subset heH'
        dsimp only [G'] at heG'
        rw [SimpleGraph.edgeSet_deleteEdges] at heG'
        exact heG'.2 hep
      have hodd_eq : Finset.univ.filter (fun w : Fin n => Odd (G'.degree w)) =
          ((Finset.univ.filter (fun w : Fin n => Odd (G.degree w))).erase u).erase v := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        have hdeg : G'.degree w +
            (if w = u ∨ w = v then 1 else if w ∈ p.support then 2 else 0) = G.degree w :=
          degree_deleteEdges_path G p hp huv w
        by_cases hwu : w = u
        · subst hwu
          rw [if_pos (Or.inl rfl)] at hdeg
          have hev : ¬ Odd (G'.degree w) := by
            rcases hu_odd with ⟨k, hk⟩
            intro ⟨j, hj⟩
            omega
          simp [hev]
        · by_cases hwv : w = v
          · subst hwv
            rw [if_pos (Or.inr rfl)] at hdeg
            have hev : ¬ Odd (G'.degree w) := by
              rcases hv_odd with ⟨k, hk⟩
              intro ⟨j, hj⟩
              omega
            simp [hev]
          · rw [if_neg (by tauto)] at hdeg
            simp only [ne_eq, hwu, hwv, not_false_eq_true, true_and]
            split_ifs at hdeg with hsup
            · constructor
              · rintro ⟨k, hk⟩
                exact ⟨k + 1, by omega⟩
              · rintro ⟨k, hk⟩
                exact ⟨k - 1, by omega⟩
            · simp only [add_zero] at hdeg
              rw [hdeg]
      have hodd_card : (Finset.univ.filter (fun w : Fin n => Odd (G'.degree w))).card + 2 =
          (Finset.univ.filter (fun w : Fin n => Odd (G.degree w))).card := by
        rw [hodd_eq]
        have hu_mem : u ∈ Finset.univ.filter (fun w : Fin n => Odd (G.degree w)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_odd⟩
        have hv_mem : v ∈ (Finset.univ.filter (fun w : Fin n => Odd (G.degree w))).erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_odd⟩⟩
        rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem hu_mem]
        have h2le : 2 ≤ (Finset.univ.filter (fun w : Fin n => Odd (G.degree w))).card := by
          have hpair : ({u, v} : Finset (Fin n)) ⊆ Finset.univ.filter (fun w : Fin n => Odd (G.degree w)) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu_mem
            · rw [Finset.mem_singleton.mp hx']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_odd⟩
          have hc := Finset.card_le_card hpair
          rw [Finset.card_pair huv] at hc
          exact hc
        omega
      refine ⟨D, ?_, ?_, ?_⟩
      · intro H hH
        rcases Finset.mem_insert.mp hH with rfl | hH'
        · exact ⟨u, v, p, hp, rfl⟩
        · rcases Finset.mem_image.mp hH' with ⟨H', hH'mem, rfl⟩
          exact isPathSubgraph_liftSubgraph hle (hpath' H' hH'mem)
      · refine ⟨?_, ?_⟩
        · intro H₁ hH₁ H₂ hH₂ hneH
          rcases Finset.mem_insert.mp hH₁ with rfl | hH₁'
          · rcases Finset.mem_insert.mp hH₂ with rfl | hH₂'
            · exact absurd rfl hneH
            · rcases Finset.mem_image.mp hH₂' with ⟨H₂', hH₂'mem, rfl⟩
              exact hdisj_p H₂' hH₂'mem
          · rcases Finset.mem_image.mp hH₁' with ⟨H₁', hH₁'mem, rfl⟩
            rcases Finset.mem_insert.mp hH₂ with rfl | hH₂'
            · exact (hdisj_p H₁' hH₁'mem).symm
            · rcases Finset.mem_image.mp hH₂' with ⟨H₂', hH₂'mem, rfl⟩
              have hne' : H₁' ≠ H₂' := fun heq => hneH (by rw [heq])
              dsimp only [Function.onFun]
              rw [edgeSet_liftSubgraph, edgeSet_liftSubgraph]
              exact hdecomp'.1 hH₁'mem hH₂'mem hne'
        · ext e
          simp only [Set.mem_iUnion, D, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨H, rfl | ⟨H', hH'mem, rfl⟩, heH⟩
            · rw [SimpleGraph.Walk.edgeSet_toSubgraph] at heH
              exact SimpleGraph.Walk.edges_subset_edgeSet p heH
            · rw [edgeSet_liftSubgraph] at heH
              exact SimpleGraph.edgeSet_mono hle (H'.edgeSet_subset heH)
          · intro heG
            by_cases hep : e ∈ p.edgeSet
            · exact ⟨p.toSubgraph, Or.inl rfl, by rwa [SimpleGraph.Walk.edgeSet_toSubgraph]⟩
            · have heG' : e ∈ G'.edgeSet := by
                dsimp only [G']
                rw [SimpleGraph.edgeSet_deleteEdges]
                exact ⟨heG, hep⟩
              rw [← hdecomp'.2] at heG'
              rcases Set.mem_iUnion.mp heG' with ⟨H', heH'⟩
              rcases Set.mem_iUnion.mp heH' with ⟨hH'mem, heH'⟩
              exact ⟨liftSubgraph hle H', Or.inr ⟨H', hH'mem, rfl⟩,
                by rwa [edgeSet_liftSubgraph]⟩
      · have hDcard : D.card ≤ D'.card + 1 := by
          calc
            D.card ≤ (D'.image (liftSubgraph hle)).card + 1 := Finset.card_insert_le _ _
            _ ≤ D'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        omega

private lemma acyclic_path_decomp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hacyc : G.IsAcyclic) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(n : ℚ) / 2⌉₊ := by
  obtain ⟨D, hpath, hdecomp, hbound⟩ :=
    acyclic_path_decomp_aux G.edgeFinset.card G hacyc le_rfl
  refine ⟨D, hpath, hdecomp, ?_⟩
  have hle_n : (Finset.univ.filter (fun v : Fin n => Odd (G.degree v))).card ≤ n := by
    calc
      (Finset.univ.filter (fun v : Fin n => Odd (G.degree v))).card ≤
          (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  have h2le : 2 * D.card ≤ n := hbound.trans hle_n
  have hq : (D.card : ℚ) ≤ (n : ℚ) / 2 := by
    have hq2 : (2 : ℚ) * (D.card : ℚ) ≤ (n : ℚ) := by exact_mod_cast h2le
    linarith
  exact_mod_cast hq.trans (Nat.le_ceil ((n : ℚ) / 2))

end Helpers

/-- Cyclic graphs in `R3.H2.R1.H3` where every vertex has odd degree. -/
def H1 : Prop :=
  ∀ (n : ℕ), 6 < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → Even n →
      (∀ (m : ℕ), 0 < m → ∀ e : Fin n ≃ Fin (2 * m), ∃ x y : Fin n,
        x ≠ y ∧ ¬ ((e x).val + 1 = (e y).val ∨ (e y).val + 1 = (e x).val ∨
        (e x).val + (2 * m - 1) = (e y).val ∨ (e y).val + (2 * m - 1) = (e x).val) ∧ ¬ G.Adj x y) →
      (∃ v : Fin n, 3 ≤ G.degree v) →
      ¬ G.IsAcyclic →
      (∀ v : Fin n, Odd (G.degree v)) →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ ⌈(n : ℚ) / 2⌉₊

/-- Cyclic graphs in `R3.H2.R1.H3` having at least one even-degree vertex. -/
def H2 : Prop :=
  ∀ (n : ℕ), 6 < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → Even n →
      (∀ (m : ℕ), 0 < m → ∀ e : Fin n ≃ Fin (2 * m), ∃ x y : Fin n,
        x ≠ y ∧ ¬ ((e x).val + 1 = (e y).val ∨ (e y).val + 1 = (e x).val ∨
        (e x).val + (2 * m - 1) = (e y).val ∨ (e y).val + (2 * m - 1) = (e x).val) ∧ ¬ G.Adj x y) →
      (∃ v : Fin n, 3 ≤ G.degree v) →
      ¬ G.IsAcyclic →
      (∃ v : Fin n, Even (G.degree v)) →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ ⌈(n : ℚ) / 2⌉₊

theorem main : H1 → H2 → OMA.R_Erdos583_erdos_583_R3_H2_R1.H3 := by
  intro h1 h2 n hn G _ hG hEven hP hmax
  by_cases hacyc : G.IsAcyclic
  · exact acyclic_path_decomp G hacyc
  · by_cases hodd : ∀ v : Fin n, Odd (G.degree v)
    · exact h1 n hn G hG hEven hP hmax hacyc hodd
    · push Not at hodd
      obtain ⟨v, hv⟩ := hodd
      exact h2 n hn G hG hEven hP hmax hacyc ⟨v, Nat.not_odd_iff_even.mp hv⟩

end OMA.R_Erdos583_erdos_583_R3_H2_R1_H3_R1
