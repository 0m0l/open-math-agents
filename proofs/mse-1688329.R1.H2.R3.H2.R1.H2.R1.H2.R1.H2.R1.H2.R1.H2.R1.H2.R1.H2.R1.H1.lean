import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The new graph lives on the vertices other than `u` and `v`. Its cycle is cut open at `ac`, and the
path that remains is split at `bd` if it uses that edge. The pieces are closed through `u` and `v`. -/

namespace OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1
open OMA.S_mse_1688329

variable {V : Type}

/-- Cut a cycle open at one of its edges. -/
theorem cut_open {W : Type} [DecidableEq W] {J : SimpleGraph W} {a c u : W} (w : J.Walk u u)
    (hw : w.IsCycle) (he : s(a, c) ∈ w.edges) :
    ∃ q : J.Walk a c, q.IsPath ∧ s(a, c) ∉ q.edges ∧ q.length + 1 = w.length ∧
      ∀ e ∈ q.edges, e ∈ w.edges := by
  have ha : a ∈ w.support := w.fst_mem_support_of_mem_edges he
  have hw' := hw.rotate ha
  have he' : s(a, c) ∈ (w.rotate a ha).edges := (w.rotate_edges a ha).perm.mem_iff.mpr he
  have hl : (w.rotate a ha).length = w.length := SimpleGraph.Walk.length_rotate _ _ _
  have hsub : ∀ e ∈ (w.rotate a ha).edges, e ∈ w.edges := fun e h =>
    (w.rotate_edges a ha).perm.mem_iff.mp h
  generalize w.rotate a ha = d at hw' he' hl hsub
  cases d with
  | nil => simp at he'
  | @cons _ v _ hv p =>
    obtain ⟨hp, hvp⟩ := (SimpleGraph.Walk.cons_isCycle_iff p hv).mp hw'
    rw [SimpleGraph.Walk.length_cons] at hl
    by_cases hvc : v = c
    · subst hvc
      exact ⟨p.reverse, hp.reverse, by simpa using hvp, by simpa using hl, fun e h => hsub e (by
        rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_of_mem _ (by simpa using h))⟩
    · have hep : s(a, c) ∈ p.edges := by
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he'
        rcases he' with h | h
        · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd h.symm hvc
          · exact absurd h hv.ne
        · exact h
      have hr : p.reverse.IsPath := hp.reverse
      have hrl : p.reverse.length = p.length := p.length_reverse
      have hre : s(a, c) ∈ p.reverse.edges := by simpa using hep
      have hrs : ∀ e ∈ p.reverse.edges, e ∈ p.edges := fun e h => by simpa using h
      generalize p.reverse = r at hr hrl hre hrs
      cases r with
      | nil => simp at hre
      | @cons _ x _ hx r =>
        rw [SimpleGraph.Walk.cons_isPath_iff] at hr
        have har : s(a, c) ∉ r.edges := fun h => hr.2 (r.fst_mem_support_of_mem_edges h)
        obtain rfl : c = x := by
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hre
          rcases hre with h | h
          · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hx.ne
          · exact absurd h har
        refine ⟨.cons hv r.reverse, ?_, ?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.cons_isPath_iff]
          exact ⟨hr.1.reverse, by simpa using hr.2⟩
        · rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
          refine ⟨fun h => ?_, by simpa using har⟩
          rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
          · exact hvc h.symm
          · exact hv.ne h
        · rw [SimpleGraph.Walk.length_cons] at hrl ⊢
          rw [SimpleGraph.Walk.length_reverse]
          omega
        · intro e h
          apply hsub
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at h ⊢
          refine h.imp_right fun h => hrs e ?_
          rw [SimpleGraph.Walk.edges_cons]
          exact List.mem_cons_of_mem _ (by simpa using h)

/-- Split a path at one of its edges. -/
theorem split {W : Type} {J : SimpleGraph W} (b d : W) {x y : W} (p : J.Walk x y) (hp : p.IsPath)
    (he : s(b, d) ∈ p.edges) : ∃ (s t : W) (p1 : J.Walk x s) (p2 : J.Walk t y),
      ((s = b ∧ t = d) ∨ (s = d ∧ t = b)) ∧ p1.IsPath ∧ p2.IsPath ∧
      p1.length + p2.length + 1 = p.length ∧ (∀ z ∈ p1.support, z ∉ p2.support) ∧
      (∀ z ∈ p1.support, z ∈ p.support) ∧
      (∀ e ∈ p1.edges, e ∈ p.edges ∧ e ≠ s(b, d)) ∧ (∀ e ∈ p2.edges, e ∈ p.edges ∧ e ≠ s(b, d)) := by
  induction p with
  | nil => simp at he
  | @cons x z y h p ih =>
    obtain ⟨hp, hx⟩ := (SimpleGraph.Walk.cons_isPath_iff h p).mp hp
    by_cases hxz : s(b, d) = s(x, z)
    · refine ⟨x, z, .nil, p, ?_, .nil, hp, ?_, ?_, ?_, ?_, ?_⟩
      · rcases Sym2.eq_iff.mp hxz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
      · simp
      · intro w hw
        obtain rfl : w = x := by simpa using hw
        exact hx
      · intro w hw
        obtain rfl : w = x := by simpa using hw
        exact SimpleGraph.Walk.start_mem_support _
      · simp
      · intro e he
        rw [SimpleGraph.Walk.edges_cons]
        refine ⟨List.mem_cons_of_mem _ he, ?_⟩
        rintro rfl
        rw [hxz] at he
        exact hx (p.fst_mem_support_of_mem_edges he)
    · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      obtain ⟨s, t, p1, p2, hst, h1, h2, h3, h4, h5, h6, h7⟩ := ih hp (he.resolve_left hxz)
      refine ⟨s, t, .cons h p1, p2, hst, ?_, h2, ?_, ?_, ?_, ?_, ?_⟩
      · exact (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨h1, fun h' => hx (h5 _ h')⟩
      · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
        omega
      · intro w hw hw2
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · cases p2 with
          | nil =>
            obtain rfl : w = y := by simpa using hw2
            exact hx p.end_mem_support
          | cons h' q =>
            rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil (by simp)] at hw2
            obtain ⟨e, he1, he2⟩ := hw2
            exact hx (p.mem_support_of_mem_edges (h7 e he1).1 he2)
        · exact h4 w hw hw2
      · intro w hw
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw ⊢
        exact hw.imp_right (h5 w)
      · intro e he
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he ⊢
        rcases he with rfl | he
        · exact ⟨Or.inl rfl, fun h => hxz h.symm⟩
        · exact ⟨Or.inr (h6 e he).1, (h6 e he).2⟩
      · intro e he
        rw [SimpleGraph.Walk.edges_cons]
        exact ⟨List.mem_cons_of_mem _ (h7 e he).1, (h7 e he).2⟩

/-- `G` without `u` and `v`, with the edges `ac` and `bd`. -/
def J (G : SimpleGraph V) (u v : V) (a b c d : {x // x ≠ u ∧ x ≠ v}) :
    SimpleGraph {x // x ≠ u ∧ x ≠ v} :=
  G.comap Subtype.val ⊔ SimpleGraph.edge a c ⊔ SimpleGraph.edge b d

section
variable (G : SimpleGraph V) {u v : V} (a b c d : {x // x ≠ u ∧ x ≠ v})

theorem old (e : Sym2 {x // x ≠ u ∧ x ≠ v}) (he : e ∈ (J G u v a b c d).edgeSet)
    (h1 : e ≠ s(a, c)) (h2 : e ≠ s(b, d)) :
    e ∈ (G.comap (Subtype.val : {x // x ≠ u ∧ x ≠ v} → V)).edgeSet := by
  induction e using Sym2.ind with
  | _ x y =>
    have h : (J G u v a b c d).Adj x y := he
    rcases (SimpleGraph.sup_adj _ _ _ _).mp h with h | h
    · rcases (SimpleGraph.sup_adj _ _ _ _).mp h with h | h
      · exact h
      · exact absurd (SimpleGraph.adj_edge a c |>.mp h).1.symm h1
    · exact absurd (SimpleGraph.adj_edge b d |>.mp h).1.symm h2

/-- A path without new edges is a path of `G`. -/
theorem tr {x y : {x // x ≠ u ∧ x ≠ v}} (p : (J G u v a b c d).Walk x y) (hp : p.IsPath)
    (h1 : s(a, c) ∉ p.edges) (h2 : s(b, d) ∉ p.edges) :
    ∃ q : G.Walk x.1 y.1, q.IsPath ∧ q.length = p.length ∧
      ∀ z ∈ q.support, ∃ h, (⟨z, h⟩ : {x // x ≠ u ∧ x ≠ v}) ∈ p.support := by
  let f : G.comap (Subtype.val : {x // x ≠ u ∧ x ≠ v} → V) →g G := ⟨Subtype.val, fun h => h⟩
  have hf : Function.Injective f := Subtype.val_injective
  have ht : ∀ e ∈ p.edges, e ∈ (G.comap (Subtype.val : {x // x ≠ u ∧ x ≠ v} → V)).edgeSet :=
    fun e h => old G a b c d e (p.edges_subset_edgeSet h) (fun h' => h1 (h' ▸ h))
      (fun h' => h2 (h' ▸ h))
  refine ⟨(p.transfer _ ht).map f, (hp.transfer ht).map hf, ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_transfer]
  · intro z hz
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [SimpleGraph.Walk.support_transfer] at hy
    exact ⟨y.2, hy⟩

end

/-- Close a path with one new vertex. -/
theorem close1 (G : SimpleGraph V) {u x y : V} (p : G.Walk x y) (hp : p.IsPath) (hu : u ∉ p.support)
    (hx : G.Adj u x) (hy : G.Adj u y) (hxy : x ≠ y) :
    ∃ q : G.Walk u u, q.IsCycle ∧ q.length = p.length + 2 ∧
      ∀ z ∈ q.support, z = u ∨ z ∈ p.support := by
  refine ⟨.cons hx (p.concat hy.symm), ?_, ?_, ?_⟩
  · refine SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa using hp.concat hu hy.symm, ?_⟩
    have : p.length ≠ 0 := fun h => hxy (SimpleGraph.Walk.eq_of_length_eq_zero h)
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat]
    omega
  · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat]
  · intro z hz
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat, List.mem_cons, List.mem_append, List.mem_singleton] at hz
    tauto

/-- Close a path with the edge `uv`. -/
theorem close2 (G : SimpleGraph V) {u v x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (hu : u ∉ p.support) (hv : v ∉ p.support) (huv : G.Adj u v) (hx : G.Adj u x) (hy : G.Adj v y) :
    ∃ q : G.Walk u u, q.IsCycle ∧ v ∈ q.support ∧ q.length = p.length + 3 := by
  have h1 : (p.concat hy.symm).IsPath := hp.concat hv hy.symm
  have h2 : u ∉ (p.concat hy.symm).support := by
    rw [SimpleGraph.Walk.support_concat, List.mem_append,
      List.mem_singleton, not_or]
    exact ⟨hu, huv.ne⟩
  refine ⟨.cons hx ((p.concat hy.symm).concat huv.symm), ?_, ?_, ?_⟩
  · refine SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa using h1.concat h2 huv.symm, ?_⟩
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_concat]
    omega
  · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _))
  · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_concat]

/-- The three outcomes. -/
theorem cycles [DecidableEq V] (G : SimpleGraph V) {u v : V} (a b c d : {x // x ≠ u ∧ x ≠ v})
    (huv : G.Adj u v) (ha : G.Adj u a.1) (hb : G.Adj u b.1) (hc : G.Adj v c.1) (hd : G.Adj v d.1)
    (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1) (h : HasPowerOfTwoCycle (J G u v a b c d)) :
    HasPowerOfTwoCycle G ∨ ∃ (p : G.Walk u u) (k : ℕ), p.IsCycle ∧
      (v ∈ p.support ∧ p.length = 2 ^ k + 2 ∨ ∃ q : G.Walk v v, q.IsCycle ∧
        p.length + q.length = 2 ^ k + 2 ∧ ∀ z ∈ p.support, z ∉ q.support) := by
  obtain ⟨x, w, k, hw, hk⟩ := h
  by_cases h1 : s(a, c) ∈ w.edges
  · right
    obtain ⟨q, hq, hq1, hql, -⟩ := cut_open w hw h1
    by_cases h2 : s(b, d) ∈ q.edges
    · obtain ⟨s, t, p1, p2, hst, hp1, hp2, hl, hdis, -, he1, he2⟩ := split b d q hq h2
      obtain ⟨q1, hq1', hl1, hs1⟩ := tr G a b c d p1 hp1 (fun h => hq1 (he1 _ h).1)
        (fun h => (he1 _ h).2 rfl)
      obtain ⟨q2, hq2', hl2, hs2⟩ := tr G a b c d p2 hp2 (fun h => hq1 (he2 _ h).1)
        (fun h => (he2 _ h).2 rfl)
      have u1 : u ∉ q1.support := fun h => (hs1 _ h).1.1 rfl
      have v1 : v ∉ q1.support := fun h => (hs1 _ h).1.2 rfl
      have u2 : u ∉ q2.support := fun h => (hs2 _ h).1.1 rfl
      have v2 : v ∉ q2.support := fun h => (hs2 _ h).1.2 rfl
      have hdis' : ∀ z ∈ q1.support, z ∉ q2.support := by
        intro z hz hz'
        obtain ⟨_, h⟩ := hs1 z hz
        obtain ⟨_, h'⟩ := hs2 z hz'
        exact hdis _ h h'
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨r1, hr1, hrl1, hrs1⟩ := close1 G q1 hq1' u1 ha hb hab
        obtain ⟨r2, hr2, hrl2, hrs2⟩ := close1 G q2 hq2' v2 hd hc hcd.symm
        refine ⟨r1, k, hr1, Or.inr ⟨r2, hr2, by omega, ?_⟩⟩
        intro z hz hz'
        rcases hrs1 z hz with rfl | h <;> rcases hrs2 z hz' with rfl | h'
        · exact huv.ne rfl
        · exact u2 h'
        · exact v1 h
        · exact hdis' z h h'
      · have h1' : (q1.concat hd.symm).IsPath := hq1'.concat v1 hd.symm
        have h2' : v ∉ q2.support := v2
        have hP : ((q1.concat hd.symm).append (.cons hc q2.reverse)).IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
            SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_reverse,
            SimpleGraph.Walk.support_concat, List.nodup_append]
          refine ⟨?_, List.nodup_reverse.mpr hq2'.support_nodup, ?_⟩
          · simpa [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat] using h1'
          · intro z hz z' hz' hzz
            subst hzz
            rw [List.mem_reverse] at hz'
            rcases List.mem_append.mp hz with h | h
            · exact hdis' z h hz'
            · rw [List.mem_singleton.mp h] at hz'
              exact v2 hz'
        have hu : u ∉ ((q1.concat hd.symm).append (.cons hc q2.reverse)).support := by
          intro h
          rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_concat, List.mem_append,
            List.mem_singleton, List.mem_cons, SimpleGraph.Walk.support_reverse,
            List.mem_reverse] at h
          rcases h with (h | h) | h | h
          · exact u1 h
          · exact huv.ne h
          · exact huv.ne h
          · exact u2 h
        have hvP : v ∈ ((q1.concat hd.symm).append (.cons hc q2.reverse)).support := by
          rw [SimpleGraph.Walk.mem_support_append_iff]
          exact Or.inl (SimpleGraph.Walk.end_mem_support _)
        refine ⟨.cons ha (((q1.concat hd.symm).append (.cons hc q2.reverse)).concat hb.symm), k,
          ?_, Or.inl ⟨?_, ?_⟩⟩
        · refine SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
            ⟨by simpa using hP.concat hu hb.symm, ?_⟩
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat,
            SimpleGraph.Walk.length_append]
          omega
        · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ hvP)
        · simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat,
            SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          omega
    · obtain ⟨q1, hq1', hl1, hs1⟩ := tr G a b c d q hq hq1 h2
      obtain ⟨r, hr, hv, hrl⟩ := close2 G q1 hq1' (fun h => (hs1 _ h).1.1 rfl)
        (fun h => (hs1 _ h).1.2 rfl) huv ha hc
      exact ⟨r, k, hr, Or.inl ⟨hv, by omega⟩⟩
  · by_cases h2 : s(b, d) ∈ w.edges
    · right
      obtain ⟨q, hq, hq1, hql, hqs⟩ := cut_open w hw h2
      obtain ⟨q1, hq1', hl1, hs1⟩ := tr G a b c d q hq (fun h => h1 (hqs _ h)) hq1
      obtain ⟨r, hr, hv, hrl⟩ := close2 G q1 hq1' (fun h => (hs1 _ h).1.1 rfl)
        (fun h => (hs1 _ h).1.2 rfl) huv hb hd
      exact ⟨r, k, hr, Or.inl ⟨hv, by omega⟩⟩
    · left
      let f : G.comap (Subtype.val : {x // x ≠ u ∧ x ≠ v} → V) →g G := ⟨Subtype.val, fun h => h⟩
      have hf : Function.Injective f := Subtype.val_injective
      have ht : ∀ e ∈ w.edges, e ∈ (G.comap (Subtype.val : {x // x ≠ u ∧ x ≠ v} → V)).edgeSet :=
        fun e h => old G a b c d e (w.edges_subset_edgeSet h) (fun h' => h1 (h' ▸ h))
          (fun h' => h2 (h' ▸ h))
      exact ⟨_, (w.transfer _ ht).map f, k, (hw.transfer ht).map hf, by
        rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_transfer, hk]⟩

/-- A vertex keeps its degree if a set `T` of its size in the new graph can be given. -/
theorem deg [Fintype V] [DecidableEq V] {u v : V} (K : SimpleGraph {x // x ≠ u ∧ x ≠ v})
    [DecidableRel K.Adj] (x : {x // x ≠ u ∧ x ≠ v}) (T : Finset V)
    (hT : ∀ t ∈ T, ∃ h, K.Adj x ⟨t, h⟩) : T.card ≤ K.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype _)]
  refine Finset.card_le_card fun t ht => ?_
  obtain ⟨h, h'⟩ := hT t ht
  exact Finset.mem_map.mpr ⟨⟨t, h⟩, (K.mem_neighborFinset _ _).mpr h', rfl⟩

/-- An end of a new edge loses one neighbour and gains one. -/
theorem deg_end [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (K : SimpleGraph {x // x ≠ u ∧ x ≠ v}) [DecidableRel K.Adj]
    (hK : ∀ x y : {x // x ≠ u ∧ x ≠ v}, G.Adj x.1 y.1 → K.Adj x y) (x y : {x // x ≠ u ∧ x ≠ v})
    (hxy : K.Adj x y) (hn : ¬ G.Adj x.1 y.1) (hx : ¬ (G.Adj u x.1 ∧ G.Adj v x.1)) (h3 : 3 ≤ G.degree x.1) :
    3 ≤ K.degree x := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ t, G.Adj x.1 t → t ≠ p → t ≠ u ∧ t ≠ v := by
    by_cases h : G.Adj u x.1
    · exact ⟨u, fun t ht htu => ⟨htu, fun h' => hx ⟨h, (h' ▸ ht).symm⟩⟩⟩
    · exact ⟨v, fun t ht htv => ⟨fun h' => h (h' ▸ ht).symm, htv⟩⟩
  have hy : y.1 ∉ (G.neighborFinset x.1).erase p := fun h =>
    hn ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase h))
  have h1 := deg K x (insert y.1 ((G.neighborFinset x.1).erase p)) (by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨y.2, hxy⟩
    · obtain ⟨t1, t2⟩ := Finset.mem_erase.mp ht
      have t2 := (G.mem_neighborFinset _ _).mp t2
      exact ⟨hp t t2 t1, hK x ⟨t, hp t t2 t1⟩ t2⟩)
  rw [Finset.card_insert_of_notMem hy] at h1
  have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset x.1) (a := p)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
  omega

/-- The two other neighbours of a vertex of degree three. -/
theorem others [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) (hu : G.degree u = 3) : ∃ a b, a ≠ b ∧ G.Adj u a ∧ G.Adj u b ∧ a ≠ v ∧ b ≠ v ∧
      ∀ t, G.Adj u t → t = a ∨ t = b ∨ t = v := by
  have hm := (G.mem_neighborFinset u v).mpr huv
  have h2 : ((G.neighborFinset u).erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hm, SimpleGraph.card_neighborFinset_eq_degree, hu]
  obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.mp h2
  have key : ∀ t, (t ≠ v ∧ G.Adj u t) ↔ (t = a ∨ t = b) := by
    intro t
    rw [← G.mem_neighborFinset, ← Finset.mem_erase, h, Finset.mem_insert, Finset.mem_singleton]
  have ha := (key a).mpr (Or.inl rfl)
  have hb := (key b).mpr (Or.inr rfl)
  refine ⟨a, b, hab, ha.2, hb.2, ha.1, hb.1, fun t ht => ?_⟩
  by_cases htv : t = v
  · exact Or.inr (Or.inr htv)
  · rcases (key t).mp ⟨htv, ht⟩ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- No 4-cycle: neighbours of `u` and of `v` are not adjacent. -/
theorem nadj [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcod : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) {u v a c : V}
    (huv : G.Adj u v) (ha : G.Adj u a) (hc : G.Adj v c) (hav : a ≠ v) (hcu : c ≠ u) :
    ¬ G.Adj a c := by
  intro h
  have h1 := hcod u c hcu.symm
  have h2 : ({a, v} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset c := by
    intro t ht
    rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset]
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨ha, h.symm⟩
    · rw [Finset.mem_singleton.mp ht]
      exact ⟨huv, hc.symm⟩
  have h3 := Finset.card_le_card h2
  rw [Finset.card_pair hav] at h3
  omega

end OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ G _ hdeg hcod u v huv hu hv ht
  obtain ⟨a, b, hab, ha, hb, hav, hbv, hua⟩ := others G huv hu
  obtain ⟨c, d, hcd, hc, hd, hcu, hdu, hvc⟩ := others G huv.symm hv
  have hac := nadj G hcod huv ha hc hav hcu
  have hbd := nadj G hcod huv hb hd hbv hdu
  let A : {x // x ≠ u ∧ x ≠ v} := ⟨a, ha.ne.symm, hav⟩
  let B : {x // x ≠ u ∧ x ≠ v} := ⟨b, hb.ne.symm, hbv⟩
  let C : {x // x ≠ u ∧ x ≠ v} := ⟨c, hcu, hc.ne.symm⟩
  let D : {x // x ≠ u ∧ x ≠ v} := ⟨d, hdu, hd.ne.symm⟩
  have hAC : A ≠ C := fun h => ht a ha (by rw [show a = c from congrArg Subtype.val h]; exact hc)
  have hBD : B ≠ D := fun h => ht b hb (by rw [show b = d from congrArg Subtype.val h]; exact hd)
  have hK : ∀ x y : {x // x ≠ u ∧ x ≠ v}, G.Adj x.1 y.1 → (J G u v A B C D).Adj x y := fun x y h =>
    (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl ((SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl h)))
  have hKac : (J G u v A B C D).Adj A C := (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl
    ((SimpleGraph.sup_adj _ _ _ _).mpr (Or.inr ((SimpleGraph.adj_edge _ _).mpr ⟨rfl, hAC⟩))))
  have hKbd : (J G u v A B C D).Adj B D := (SimpleGraph.sup_adj _ _ _ _).mpr
    (Or.inr ((SimpleGraph.adj_edge _ _).mpr ⟨rfl, hBD⟩))
  have hx : ∀ x, ¬ (G.Adj u x ∧ G.Adj v x) := fun x h => ht x h.1 h.2
  refine ⟨{x // x ≠ u ∧ x ≠ v}, inferInstance, inferInstance, ⟨A⟩, J G u v A B C D,
    Classical.decRel _, ?_, ?_, cycles G A B C D huv ha hb hc hd hab hcd⟩
  · have h1 : Fintype.card {x // x ≠ u ∧ x ≠ v} = (({u, v} : Finset V)ᶜ).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp
    have h2 := Finset.card_add_card_compl ({u, v} : Finset V)
    rw [Finset.card_pair huv.ne] at h2
    omega
  · intro x
    by_cases h1 : x = A
    · subst h1
      exact deg_end G _ hK _ C hKac hac (hx _) (hdeg _)
    by_cases h2 : x = B
    · subst h2
      exact deg_end G _ hK _ D hKbd hbd (hx _) (hdeg _)
    by_cases h3 : x = C
    · subst h3
      exact deg_end G _ hK _ A hKac.symm (fun h => hac h.symm) (hx _) (hdeg _)
    by_cases h4 : x = D
    · subst h4
      exact deg_end G _ hK _ B hKbd.symm (fun h => hbd h.symm) (hx _) (hdeg _)
    refine (hdeg x.1).trans ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine deg _ x _ fun t h => ?_
    have h := (G.mem_neighborFinset _ _).mp h
    have hh : t ≠ u ∧ t ≠ v := by
      constructor
      · rintro rfl
        rcases hua x.1 h.symm with h | h | h
        · exact h1 (Subtype.ext h)
        · exact h2 (Subtype.ext h)
        · exact x.2.2 h
      · rintro rfl
        rcases hvc x.1 h.symm with h | h | h
        · exact h3 (Subtype.ext h)
        · exact h4 (Subtype.ext h)
        · exact x.2.1 h
    exact ⟨hh, hK x ⟨t, hh⟩ h⟩
