import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3
import Mathlib

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R3.H1.R1
-- Credit: @cngilliland
-- Credit: @sovrana for the Veblen extraction lemmas below.

/-!
An even row can be toggled on any even block. Start with rows
covering just the edges off the blocks, using the cheaper orientation
of every row on each block. On a block B the signature of an edge is
the set of rows using it. A toggle pattern is forbidden precisely
when it is one of these signatures. The cost of toggling row i is
|B| - 2 |B ∩ row i|. Functions price and sig below are local to a
single block and computed before choosing any toggles.

The two remaining searches concern a witness with only two odd
circuits and no other circuits, and one also containing even circuits.
They only need partial rows and local cardinality bounds. The blocks
can be chosen independently of the given witness.
-/

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R1
open Finset SimpleGraph Arxiv.«2607.06396»
open scoped symmDiff

/-- A graph with an edge in which every degree is even contains a cycle: the last vertex of a
longest path has a second neighbour, which must lie on the path. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e1d319a30b74d5b55c848b376086cfef429f7e8/reductions/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.lean (via LTS Wiki)
lemma exists_cycle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hev : ∀ v, Even (G.degree v)) {a b : V} (hab : G.Adj a b) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
  classical
  by_contra hno
  push Not at hno
  have hac : G.IsAcyclic := fun u c hc => hno u c hc
  let P : ℕ → Prop := fun n => ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n
  have hbound : ∀ n, P n → n ≤ Fintype.card V := by
    rintro n ⟨u, v, p, hp, rfl⟩
    exact hp.length_lt.le
  have h1 : P 1 := ⟨a, b, Walk.cons hab Walk.nil, by simp [hab.ne], by simp⟩
  have hN : P (Nat.findGreatest P (Fintype.card V)) := Nat.findGreatest_spec (hbound 1 h1) h1
  have hN1 : 1 ≤ Nat.findGreatest P (Fintype.card V) := Nat.le_findGreatest (hbound 1 h1) h1
  obtain ⟨u, v, p, hp, hlen⟩ := hN
  have hnil : ¬ p.Nil := by
    intro h
    rw [← Walk.length_eq_zero_iff] at h
    omega
  have hpen : G.Adj p.penultimate v := p.adj_penultimate hnil
  have hmem : p.penultimate ∈ G.neighborFinset v := by
    rw [mem_neighborFinset]; exact hpen.symm
  have hpos : 0 < G.degree v := by
    rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨_, hmem⟩
  have h2 : 1 < (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    obtain ⟨k, hk⟩ := hev v
    omega
  obtain ⟨w, hw, hwne⟩ := exists_mem_ne h2 p.penultimate
  rw [mem_neighborFinset] at hw
  by_cases hws : w ∈ p.support
  · exact hwne (hac.eq_penultimate_of_adj_end hp hw hws)
  · have hp' : (p.concat hw).IsPath := hp.concat hws hw
    have hP : P (p.length + 1) := ⟨u, w, p.concat hw, hp', by simp⟩
    have hle := hbound _ hP
    exact Nat.findGreatest_is_greatest (by omega) hle hP

/-- Deleting the edges of a closed trail keeps every degree even. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e1d319a30b74d5b55c848b376086cfef429f7e8/reductions/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.lean (via LTS Wiki)
lemma even_degree_delete {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hev : ∀ v, Even (G.degree v)) {u : V} (c : G.Walk u u)
    (hc : c.IsTrail) [DecidableRel (G.deleteEdges (c.edges.toFinset : Set (Sym2 V))).Adj] (x : V) :
    Even ((G.deleteEdges (c.edges.toFinset : Set (Sym2 V))).degree x) := by
  set S : Finset (Sym2 V) := c.edges.toFinset with hS
  have hsub : S ⊆ G.edgeFinset := by
    intro e he
    rw [hS, List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (c.edges_subset_edgeSet he)
  have hcnt : Even (c.edges.countP fun e => decide (x ∈ e)) :=
    (hc.even_countP_edges_iff x).mpr (fun h => absurd rfl h)
  have hcnt' : (c.edges.countP fun e => decide (x ∈ e)) = (S.filter (x ∈ ·)).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hc.edges_nodup.filter _),
      hS, List.toFinset_filter]
    simp
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, edgeFinset_deleteEdges]
  have hfs : (G.edgeFinset \ S).filter (x ∈ ·) = (G.edgeFinset.filter (x ∈ ·)) \ (S.filter (x ∈ ·)) := by
    ext e; simp only [mem_filter, mem_sdiff]; tauto
  have hfsub : S.filter (x ∈ ·) ⊆ G.edgeFinset.filter (x ∈ ·) := filter_subset_filter _ hsub
  rw [hfs, card_sdiff_of_subset hfsub, ← hcnt']
  have hA : Even (G.edgeFinset.filter (x ∈ ·)).card := by
    rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]; exact hev x
  have hle : (c.edges.countP fun e => decide (x ∈ e)) ≤ (G.edgeFinset.filter (x ∈ ·)).card := by
    rw [hcnt']; exact card_le_card hfsub
  exact (Nat.even_sub hle).mpr (iff_of_true hA hcnt)

/-- Veblen's theorem, as a cycle cover: induction on the number of edges. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e1d319a30b74d5b55c848b376086cfef429f7e8/reductions/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.lean (via LTS Wiki)
theorem veblen {V : Type} [Fintype V] [DecidableEq V] : ∀ (n : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj], #G.edgeFinset = n → (∀ v, Even (G.degree v)) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        Arxiv.«2607.06396».totalLength C ≤ #G.edgeFinset := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ hn hev
  classical
  by_cases hE : G.edgeFinset = ∅
  · exact ⟨0, (Arxiv.«2607.06396».isCycleCover_zero_iff G).mpr hE, by simp⟩
  obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hE
  induction e using Sym2.ind with
  | _ a b =>
  have hab : G.Adj a b := mem_edgeFinset.mp he
  obtain ⟨u, c, hc⟩ := exists_cycle G hev hab
  set S : Finset (Sym2 V) := c.edges.toFinset with hS
  set G' := G.deleteEdges (S : Set (Sym2 V)) with hG'
  have hsub : S ⊆ G.edgeFinset := by
    intro e he
    rw [hS, List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (c.edges_subset_edgeSet he)
  have hScard : #S = c.length := by
    rw [hS, List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hE' : G'.edgeFinset = G.edgeFinset \ S := by
    convert edgeFinset_deleteEdges (G := G) S
  have hcard' : #G'.edgeFinset + c.length = #G.edgeFinset := by
    rw [hE', card_sdiff_of_subset hsub, hScard]
    have := card_le_card hsub
    omega
  have hev' : ∀ v, Even (G'.degree v) := fun v => even_degree_delete G hev c hc.isTrail v
  obtain ⟨C', hC', hlen'⟩ := ih #G'.edgeFinset (by omega) G' rfl hev'
  have hle : G' ≤ G := deleteEdges_le _
  let f : Cycle G' → Cycle G := fun d => ⟨d.base, d.walk.mapLe hle, (Walk.isCycle_mapLe hle).mpr d.isCycle⟩
  refine ⟨⟨u, c, hc⟩ ::ₘ C'.map f, ?_, ?_⟩
  · intro e he
    by_cases heS : e ∈ S
    · refine ⟨⟨u, c, hc⟩, Multiset.mem_cons_self _ _, ?_⟩
      rw [hS, List.mem_toFinset] at heS
      exact heS
    · have he' : e ∈ G'.edgeFinset := by rw [hE']; exact mem_sdiff.mpr ⟨he, heS⟩
      obtain ⟨d, hd, hed⟩ := hC' e he'
      refine ⟨f d, Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem f hd), ?_⟩
      show e ∈ (d.walk.mapLe hle).edges
      rw [Walk.edges_mapLe_eq_edges]; exact hed
  · have hmap : Arxiv.«2607.06396».totalLength (C'.map f) = Arxiv.«2607.06396».totalLength C' := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro d _
      exact Walk.length_mapLe hle d.walk
    have hcons : Arxiv.«2607.06396».totalLength (⟨u, c, hc⟩ ::ₘ C'.map f) =
        c.length + Arxiv.«2607.06396».totalLength (C'.map f) := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_cons, Multiset.sum_cons]
      rfl
    rw [hcons, hmap]
    omega

/-- An edge set of `G` in which every vertex meets an even number of edges is covered by cycles of
`G` of total length at most its size (Veblen applied to the spanning subgraph it forms). -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e1d319a30b74d5b55c848b376086cfef429f7e8/reductions/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.lean (via LTS Wiki)
lemma even_set_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset)
    (hev : ∀ v, Even (S.filter (v ∈ ·)).card) :
    ∃ C : Multiset (Cycle G), (∀ e ∈ S, ∃ c ∈ C, e ∈ c.edges) ∧
      Arxiv.«2607.06396».totalLength C ≤ #S := by
  classical
  obtain ⟨H, hle, hHset⟩ : ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet = (S : Set (Sym2 V)) := by
    refine ⟨SimpleGraph.fromEdgeSet (S : Set (Sym2 V)), ?_, ?_⟩
    · intro a b hab
      rw [fromEdgeSet_adj] at hab
      exact mem_edgeFinset.mp (hS hab.1)
    · ext e
      rw [edgeSet_fromEdgeSet]
      constructor
      · intro h; exact h.1
      · intro h
        refine ⟨h, ?_⟩
        exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hS h))
  have hHE : H.edgeFinset = S := by
    ext e; rw [mem_edgeFinset, hHset]; simp
  have hdeg : ∀ v, Even (H.degree v) := by
    intro v
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, hHE]
    exact hev v
  obtain ⟨C, hC, hlen⟩ := veblen _ H rfl hdeg
  let f : Cycle H → Cycle G := fun d =>
    ⟨d.base, d.walk.mapLe hle, (Walk.isCycle_mapLe hle).mpr d.isCycle⟩
  refine ⟨C.map f, ?_, ?_⟩
  · intro e he
    obtain ⟨d, hd, hed⟩ := hC e (mem_edgeFinset.mpr (by rw [hHset]; exact he))
    refine ⟨f d, Multiset.mem_map_of_mem f hd, ?_⟩
    show e ∈ (d.walk.mapLe hle).edges
    rw [Walk.edges_mapLe_eq_edges]; exact hed
  · have hmap : Arxiv.«2607.06396».totalLength (C.map f) = Arxiv.«2607.06396».totalLength C := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro d _
      exact Walk.length_mapLe hle d.walk
    rw [hmap]
    calc _ ≤ _ := hlen
      _ = #S := by congr 1

lemma toggle_card {α : Type} [DecidableEq α] (R B : Finset α) :
    (R ∆ B).card + 2*(B ∩ R).card = R.card + B.card := by
  have hd : Disjoint (R \ B) (B \ R) := by
    exact Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  rw [Finset.symmDiff_def, card_union_of_disjoint hd]
  have h := card_sdiff_add_card_inter R B
  have k := card_sdiff_add_card_inter B R
  rw [inter_comm] at h
  omega

lemma toggle_even {V : Type} [DecidableEq V] {R B : Finset (Sym2 V)}
    (v : V) (h : Even (R.filter (v ∈ ·)).card) (k : Even (B.filter (v ∈ ·)).card) :
    Even ((R ∆ B).filter (v ∈ ·)).card := by
  have he : (R ∆ B).filter (v ∈ ·) = R.filter (v ∈ ·) ∆ B.filter (v ∈ ·) := by
    ext e
    simp only [mem_filter,mem_symmDiff]
    tauto
  rw [he, Nat.even_iff]
  rw [Nat.even_iff] at h k
  have ht := toggle_card (R.filter (v ∈ ·)) (B.filter (v ∈ ·))
  omega

lemma patch {V : Type} [DecidableEq V] {r : ℕ} (R : Fin r → Finset (Sym2 V))
    (E : Finset (Sym2 V)) (w : Finset (Sym2 V) → ℕ)
    (hr : ∀ i, R i ⊆ E ∧ ∀ v, Even ((R i).filter (v ∈ ·)).card)
    (P : Finset (Finset (Sym2 V)))
    (hb : ∀ B ∈ P, B ⊆ E ∧ ∀ v, Even (B.filter (v ∈ ·)).card)
    (hd : ∀ B ∈ P, ∀ D ∈ P, B ≠ D → Disjoint B D)
    (hm : ∀ B ∈ P, ∃ T : Finset (Fin r),
      (∀ e ∈ B, univ.filter (fun i => e ∈ R i) ≠ T) ∧
      (∑ i ∈ T, (B.card - 2*(B ∩ R i).card)) ≤ w B) :
    ∃ Q : Fin r → Finset (Sym2 V),
      (∀ i, Q i ⊆ E ∧ ∀ v, Even ((Q i).filter (v ∈ ·)).card) ∧
      (∀ e, (∀ B ∈ P, e ∉ B) → ∀ i, e ∈ Q i ↔ e ∈ R i) ∧
      (∀ B ∈ P, ∀ e ∈ B, ∃ i, e ∈ Q i) ∧
      (∑ i, (Q i).card) ≤ (∑ i, (R i).card) + ∑ B ∈ P, w B := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨R,hr,by simp,by simp,by simp⟩
  | @insert B P hB ih =>
    have hi : B ∈ insert B P := mem_insert_self _ _
    have hp : ∀ D ∈ P, D ∈ insert B P := fun _ => mem_insert_of_mem
    obtain ⟨Q,hq,hout,hcov,hcost⟩ := ih (fun D h => hb D (hp D h))
      (fun D h F k => hd D (hp D h) F (hp F k)) (fun D h => hm D (hp D h))
    obtain ⟨T,hT,hw⟩ := hm B hi
    have same (e) (he : e ∈ B) (i) : e ∈ Q i ↔ e ∈ R i := by
      apply hout
      intro D hD
      exact disjoint_left.mp (hd B hi D (hp D hD) (by rintro rfl; contradiction)) he
    let W (i : Fin r) := if i ∈ T then Q i ∆ B else Q i
    have off (e) (he : e ∉ B) (i) : e ∈ W i ↔ e ∈ Q i := by
      by_cases h : i ∈ T <;> simp [W,h,mem_symmDiff,he]
    refine ⟨W,?_,?_,?_,?_⟩
    · intro i
      by_cases h : i ∈ T
      · simp only [W,if_pos h]
        exact ⟨symmDiff_subset_union.trans (union_subset (hq i).1 (hb B hi).1),
          fun v => toggle_even v ((hq i).2 v) ((hb B hi).2 v)⟩
      · simpa only [W,if_neg h] using hq i
    · intro e h i
      exact (off e (h B hi) i).trans (hout e (fun D k => h D (hp D k)) i)
    · intro D hD e he
      rcases mem_insert.mp hD with rfl | hk
      · by_contra! miss
        apply hT e he
        ext i
        have hu := same e he i
        have hv := miss i
        by_cases h : i ∈ T <;> simp [W,h,mem_symmDiff,he] at hv ⊢ <;> tauto
      · obtain ⟨i,h⟩ := hcov D hk e he
        have hy := disjoint_left.mp (hd D (hp D hk) B hi (by rintro rfl; contradiction)) he
        exact ⟨i,(off e hy i).mpr h⟩
    · have hh (i : Fin r) : (W i).card ≤ (Q i).card +
          (if i ∈ T then B.card - 2*(B ∩ R i).card else 0) := by
        by_cases h : i ∈ T
        · have hq' : B ∩ Q i = B ∩ R i := by
            ext e
            by_cases he : e ∈ B
            · simp [he,same e he i]
            · simp [he]
          simp only [W,if_pos h]
          have hcard := toggle_card (Q i) B
          rw [hq'] at hcard
          omega
        · simp [W,h]
      apply (Finset.sum_le_sum (fun i _ => hh i)).trans
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, show univ.filter (fun i => i ∈ T) = T by ext; simp,
        sum_insert hB]
      omega

lemma combine {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (Q : Fin r → Finset (Sym2 V))
    (hq : ∀ i, Q i ⊆ G.edgeFinset ∧ ∀ v, Even ((Q i).filter (v ∈ ·)).card)
    (I : Finset (Fin r)) :
    ∃ C : Multiset (Cycle G), (∀ i ∈ I, ∀ e ∈ Q i, ∃ c ∈ C, e ∈ c.edges) ∧
      totalLength C ≤ ∑ i ∈ I, (Q i).card := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨A,ha,la⟩ := even_set_cover G (Q i) (hq i).1 (hq i).2
    obtain ⟨B,hb,lb⟩ := ih
    refine ⟨A+B,?_,by rw [totalLength_add,sum_insert hi]; omega⟩
    intro j hj e he
    rcases mem_insert.mp hj with rfl | hj'
    · obtain ⟨c,hc,h⟩ := ha e he
      exact ⟨c,Multiset.mem_add.mpr (Or.inl hc),h⟩
    · obtain ⟨c,hc,h⟩ := hb j hj' e he
      exact ⟨c,Multiset.mem_add.mpr (Or.inr hc),h⟩

lemma extract {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (certificate :
    ∃ (r : ℕ) (R : Fin r → Finset (Sym2 V)) (P : Finset (Finset (Sym2 V)))
        (w : Finset (Sym2 V) → ℕ),
      (∀ i, R i ⊆ G.edgeFinset ∧ ∀ v, Even ((R i).filter (v ∈ ·)).card) ∧
      (∀ B ∈ P, B ⊆ G.edgeFinset ∧ ∀ v, Even (B.filter (v ∈ ·)).card) ∧
      (∀ B ∈ P, ∀ D ∈ P, B ≠ D → Disjoint B D) ∧
      (∀ v : V, ((P.biUnion id).filter (v ∈ ·)).card = 2) ∧
      (∀ e ∈ G.edgeFinset, (∀ B ∈ P, e ∉ B) → ∃ i, e ∈ R i) ∧
      (∀ B ∈ P, ∀ i, 2 * (B ∩ R i).card ≤ B.card) ∧
      (∀ B ∈ P,
        let sig (e : Sym2 V) := univ.filter (fun i => e ∈ R i)
        let price (T : Finset (Fin r)) := ∑ i ∈ T, (B.card - 2*(B ∩ R i).card)
        let cheap := univ.filter (fun T => price T ≤ w B)
        (cheap ∩ B.image sig).card < cheap.card) ∧
      5 * ((∑ i, (R i).card) + ∑ B ∈ P, w B) ≤ 7 * G.edgeFinset.card) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card := by
  classical
  obtain ⟨r,R,P,w,hr,hb,hd,_,hout,_,hcount,hcost⟩ := certificate
  have masks (B) (hB : B ∈ P) : ∃ T : Finset (Fin r),
      (∀ e ∈ B, univ.filter (fun i => e ∈ R i) ≠ T) ∧
      (∑ i ∈ T, (B.card - 2*(B ∩ R i).card)) ≤ w B := by
    let sig := fun e : Sym2 V => univ.filter (fun i => e ∈ R i)
    let cheap := univ.filter (fun T : Finset (Fin r) =>
      (∑ i ∈ T, (B.card - 2*(B ∩ R i).card)) ≤ w B)
    have hm : ¬ cheap ⊆ B.image sig := by
      intro h
      have hlt : (cheap ∩ B.image sig).card < cheap.card := hcount B hB
      rw [inter_eq_left.mpr h] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨T,hT,hmiss⟩ := Finset.not_subset.mp hm
    refine ⟨T,?_,(mem_filter.mp hT).2⟩
    intro e he heq
    exact hmiss (mem_image.mpr ⟨e,he,heq⟩)
  obtain ⟨Q,hq,hoff,hon,hsize⟩ := patch R _ w hr P hb hd masks
  obtain ⟨C,hc,hc'⟩ := combine G Q hq univ
  refine ⟨C,?_,(totalLength_le_seven_fifths_iff G C).mpr (by omega)⟩
  intro e he
  by_cases h : ∀ B ∈ P, e ∉ B
  · obtain ⟨i,hi⟩ := hout e he h
    exact hc i (mem_univ _) e ((hoff e h i).mpr hi)
  · push Not at h
    obtain ⟨B,hB,he'⟩ := h
    obtain ⟨i,hi⟩ := hon B hB e he'
    exact hc i (mem_univ _) e hi

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsBridgeless →
    (∀ v, G.degree v = 3) →
    ((∀ a (p : G.Walk a a), p.IsCycle → 5 ≤ p.length) ∧
    (∀ S : Finset V,
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
      5 ≤ (G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card) ∧
    (∃ F : SimpleGraph V, F ≤ G ∧
      (∀ v : V, Nat.card {u : V // F.Adj v u} = 2) ∧
      Nat.card {D : F.ConnectedComponent //
        Odd (Nat.card {v : V // F.connectedComponentMk v = D})} = 2 ∧
      Nat.card F.ConnectedComponent = 2)) →
    ∃ (r : ℕ) (R : Fin r → Finset (Sym2 V)) (P : Finset (Finset (Sym2 V)))
        (w : Finset (Sym2 V) → ℕ),
      (∀ i, R i ⊆ G.edgeFinset ∧ ∀ v, Even ((R i).filter (v ∈ ·)).card) ∧
      (∀ B ∈ P, B ⊆ G.edgeFinset ∧ ∀ v, Even (B.filter (v ∈ ·)).card) ∧
      (∀ B ∈ P, ∀ D ∈ P, B ≠ D → Disjoint B D) ∧
      (∀ v : V, ((P.biUnion id).filter (v ∈ ·)).card = 2) ∧
      (∀ e ∈ G.edgeFinset, (∀ B ∈ P, e ∉ B) → ∃ i, e ∈ R i) ∧
      (∀ B ∈ P, ∀ i, 2 * (B ∩ R i).card ≤ B.card) ∧
      (∀ B ∈ P,
        let sig (e : Sym2 V) := univ.filter (fun i => e ∈ R i)
        let price (T : Finset (Fin r)) := ∑ i ∈ T, (B.card - 2*(B ∩ R i).card)
        let cheap := univ.filter (fun T => price T ≤ w B)
        (cheap ∩ B.image sig).card < cheap.card) ∧
      5 * ((∑ i, (R i).card) + ∑ B ∈ P, w B) ≤ 7 * G.edgeFinset.card

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsBridgeless →
    (∀ v, G.degree v = 3) →
    ((∀ a (p : G.Walk a a), p.IsCycle → 5 ≤ p.length) ∧
    (∀ S : Finset V,
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
      5 ≤ (G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card) ∧
    (∃ F : SimpleGraph V, F ≤ G ∧
      (∀ v : V, Nat.card {u : V // F.Adj v u} = 2) ∧
      Nat.card {D : F.ConnectedComponent //
        Odd (Nat.card {v : V // F.connectedComponentMk v = D})} = 2 ∧
      Nat.card F.ConnectedComponent ≠ 2)) →
    ∃ (r : ℕ) (R : Fin r → Finset (Sym2 V)) (P : Finset (Finset (Sym2 V)))
        (w : Finset (Sym2 V) → ℕ),
      (∀ i, R i ⊆ G.edgeFinset ∧ ∀ v, Even ((R i).filter (v ∈ ·)).card) ∧
      (∀ B ∈ P, B ⊆ G.edgeFinset ∧ ∀ v, Even (B.filter (v ∈ ·)).card) ∧
      (∀ B ∈ P, ∀ D ∈ P, B ≠ D → Disjoint B D) ∧
      (∀ v : V, ((P.biUnion id).filter (v ∈ ·)).card = 2) ∧
      (∀ e ∈ G.edgeFinset, (∀ B ∈ P, e ∉ B) → ∃ i, e ∈ R i) ∧
      (∀ B ∈ P, ∀ i, 2 * (B ∩ R i).card ≤ B.card) ∧
      (∀ B ∈ P,
        let sig (e : Sym2 V) := univ.filter (fun i => e ∈ R i)
        let price (T : Finset (Fin r)) := ∑ i ∈ T, (B.card - 2*(B ∩ R i).card)
        let cheap := univ.filter (fun T => price T ≤ w B)
        (cheap ∩ B.image sig).card < cheap.card) ∧
      5 * ((∑ i, (R i).card) + ∑ B ∈ P, w B) ≤ 7 * G.edgeFinset.card

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3.H1 := by
  rintro h₁ h₂ V _ _ G _ hbr hc ⟨hg,hs,F,hF,h2,ho⟩
  apply extract G
  by_cases h : Nat.card F.ConnectedComponent = 2
  · exact h₁ V G hbr hc ⟨hg,hs,F,hF,h2,ho,h⟩
  · exact h₂ V G hbr hc ⟨hg,hs,F,hF,h2,ho,h⟩

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R1
