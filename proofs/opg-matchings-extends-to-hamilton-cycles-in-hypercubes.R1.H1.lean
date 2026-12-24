import OMAReductions.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1

open OMA.S_opg_matchings_extends_to_hamilton_cycles_in_hypercubes

open SimpleGraph
open scoped symmDiff

namespace HypercubeCompletion

theorem hammingDist_insertNth {d : ℕ} (i : Fin (d + 1)) (b : Bool)
    (x y : Fin d → Bool) :
    hammingDist (i.insertNth (α := fun _ => Bool) b x) (i.insertNth (α := fun _ => Bool) b y) = hammingDist x y := by
  have h : Finset.univ.filter (fun j => i.insertNth (α := fun _ => Bool) b x j ≠ i.insertNth (α := fun _ => Bool) b y j) =
      (Finset.univ.filter (fun j => x j ≠ y j)).map i.succAboveEmb := by
    ext j
    rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
    · simp
    · simp
  simp [hammingDist, h]

theorem insertNth_mem_slice_iff {d : ℕ} (i : Fin (d + 1)) (b : Bool)
    (x : Fin (d + 1) → Bool) :
    (∃ y : Fin d → Bool, i.insertNth (α := fun _ => Bool) b y = x) ↔ x i = b := by
  constructor
  · rintro ⟨y, rfl⟩
    simp
  · intro hx
    refine ⟨i.removeNth x, ?_⟩
    simp [← hx]

private theorem edge_mem_of_acyclic_delete {V : Type*} {G : SimpleGraph V}
    {e : Sym2 V} (h : (G.deleteEdges {e}).IsAcyclic)
    {a : V} {p : G.Walk a a} (hp : p.IsCycle) : e ∈ p.edges := by
  by_contra hn
  exact h (p.toDeleteEdge e hn) (hp.transfer _)

private theorem cycle_of_acyclic_delete {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsCycles)
    (hn : ∀ v, (G.neighborSet v).Nonempty)
    {x y : V} (h : (G.deleteEdges {s(x, y)}).IsAcyclic) :
    ∃ p : G.Walk x x, p.IsHamiltonianCycle ∧ ∀ e ∈ G.edgeSet, e ∈ p.edges := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let c := G.connectedComponentMk x
  obtain ⟨p, hp, hverts⟩ :=
    hG.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := c) ((ConnectedComponent.mem_supp_iff c x).2 rfl) (hn x)
  have hall (v : V) : v ∈ p.toSubgraph.verts := by
    let cv := G.connectedComponentMk v
    obtain ⟨q, hq, hqverts⟩ :=
      hG.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
        (c := cv) ((ConnectedComponent.mem_supp_iff cv v).2 rfl) (hn v)
    have hx : x ∈ cv.supp := by
      rw [← hqverts, Walk.mem_verts_toSubgraph]
      exact q.fst_mem_support_of_mem_edges (edge_mem_of_acyclic_delete h hq)
    have hc : c = cv := (ConnectedComponent.mem_supp_iff cv x).1 hx
    rw [hverts, hc]
    exact (ConnectedComponent.mem_supp_iff cv v).2 rfl
  refine ⟨p, ?_, ?_⟩
  · refine ⟨hp, hp.isPath_tail.isHamiltonian_iff.2 ?_⟩
    intro v
    by_cases hv : v = x
    · subst v
      exact p.tail.end_mem_support
    · rw [Walk.support_tail_of_not_nil _ hp.not_nil]
      have hm := (p.mem_verts_toSubgraph).1 (hall v)
      rw [← Walk.cons_tail_support p] at hm
      exact (List.mem_cons.1 hm).resolve_left hv
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      exact Walk.adj_toSubgraph_iff_mem_edges.1 <|
        (hp.adj_toSubgraph_iff_of_isCycles hG (hall a) b).2 he

theorem finish {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {P R : G.Subgraph} (hP : P.IsPerfectMatching) (hR : R.IsPerfectMatching)
    {x y z : V} (hPx : P.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hi : ∀ a b, P.Adj a b → R.Adj a b → s(a, b) = s(x, y))
    (hf : ((P.spanningCoe ⊔ R.spanningCoe).deleteEdges {s(x, y)}).IsAcyclic) :
    ∃ p : G.Walk x x, p.IsHamiltonianCycle ∧ ∀ e ∈ P.edgeSet, e ∈ p.edges := by
  classical
  let F := P.spanningCoe ⊔ R.spanningCoe
  let D := P.spanningCoe ∆ R.spanningCoe
  have hd : D.IsCycles := hP.symmDiff_isCycles hR
  have hno : ¬ R.Adj x y := by
    intro hr
    have hle : D ≤ F.deleteEdges {s(x, y)} := by
      intro a b hab
      simp only [D, symmDiff_def, sup_adj, sdiff_adj, Subgraph.spanningCoe_adj] at hab
      simp only [F, deleteEdges_adj, sup_adj, Subgraph.spanningCoe_adj, Set.mem_singleton_iff]
      refine ⟨hab.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1), ?_⟩
      intro he
      have hpab : P.Adj a b := by
        change P.spanningCoe.Adj a b
        rw [P.spanningCoe.adj_congr_of_sym2 he]
        exact hPx
      have hrab : R.Adj a b := by
        change R.spanningCoe.Adj a b
        rw [R.spanningCoe.adj_congr_of_sym2 he]
        exact hr
      exact hab.elim (fun h => h.2 hrab) (fun h => h.2 hpab)
    have hz : (D.neighborSet z).Nonempty := by
      obtain ⟨w, hw, _⟩ := hP.1 (hP.2 z)
      refine ⟨w, ?_⟩
      simp only [mem_neighborSet, D, symmDiff_def, sup_adj, sdiff_adj, Subgraph.spanningCoe_adj]
      refine Or.inl ⟨hw, fun hrw => ?_⟩
      have he := hi z w hw hrw
      exact (show z = x ∨ z = y by simpa [he] using (show z ∈ s(z, w) by simp)).elim hzx hzy
    let c := D.connectedComponentMk z
    obtain ⟨p, hp, _⟩ := hd.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := c) ((ConnectedComponent.mem_supp_iff c z).2 rfl) hz
    exact (hf.anti hle) p hp
  have hdis : Disjoint P.spanningCoe R.spanningCoe := by
    rw [disjoint_iff]
    ext a b
    simp only [inf_adj, Subgraph.spanningCoe_adj, bot_adj, iff_false]
    rintro ⟨hp, hr⟩
    exact hno ((R.spanningCoe.adj_congr_of_sym2 (hi a b hp hr)).1 hr)
  have hF : F.IsCycles := by
    change (P.spanningCoe ⊔ R.spanningCoe).IsCycles
    rw [← hdis.symmDiff_eq_sup]
    exact hd
  have hn (v : V) : (F.neighborSet v).Nonempty := by
    obtain ⟨w, hw, _⟩ := hP.1 (hP.2 v)
    exact ⟨w, Or.inl hw⟩
  obtain ⟨p, hp, hpedges⟩ := cycle_of_acyclic_delete hF hn hf
  let hFG : F ≤ G := sup_le P.spanningCoe_le R.spanningCoe_le
  refine ⟨p.mapLe hFG, hp.map (f := Hom.ofLE hFG) Function.bijective_id, ?_⟩
  intro e he
  rw [Walk.edges_mapLe_eq_edges]
  apply hpedges
  induction e using Sym2.ind with
  | h a b =>
    exact Or.inl he

theorem degreeOne_eq_endpoint {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hG : ∀ v, (G.neighborSet v).ncard ≤ 2)
    {x y z : V} (hxy : x ≠ y) (hreach : G.Reachable x y) (hzreach : G.Reachable x z)
    (hx : (G.neighborSet x).ncard = 1) (hy : (G.neighborSet y).ncard = 1)
    (hz : (G.neighborSet z).ncard = 1) :
    z = x ∨ z = y := by
  classical
  let p := hreach.some.toPath
  let w := p.val
  have hw := p.isPath
  have hn := Walk.not_nil_of_ne hxy (p := w)
  have heq (v : V) (hv : v ∈ w.toSubgraph.verts) :
      w.toSubgraph.neighborSet v = G.neighborSet v := by
    refine Set.eq_of_subset_of_ncard_le (w.toSubgraph.neighborSet_subset v) ?_
    by_cases h : v = x
    · subst v
      rw [hx, hw.neighborSet_toSubgraph_startpoint hn, Set.ncard_singleton]
    by_cases h' : v = y
    · subst v
      rw [hy, hw.neighborSet_toSubgraph_endpoint hn, Set.ncard_singleton]
    have hv' := w.mem_verts_toSubgraph.mp hv
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv'
    have h0 : i ≠ 0 := by
      intro hi
      subst i
      exact h (by simp)
    have hlt : i < w.length := by
      refine lt_of_le_of_ne hi ?_
      intro hi
      rw [hi, w.getVert_length] at h'
      exact h' rfl
    rw [hw.ncard_neighborSet_toSubgraph_internal_eq_two h0 hlt]
    exact hG _
  obtain ⟨c, hc⟩ := w.toSubgraph_connected.exists_verts_eq_connectedComponentSupp
    (fun v hv u h => by
      change u ∈ w.toSubgraph.neighborSet v
      rw [heq v hv]
      exact h)
  have hcx : G.connectedComponentMk x = c :=
    (ConnectedComponent.mem_supp_iff c x).mp (hc ▸ w.start_mem_verts_toSubgraph)
  have hzv : z ∈ w.toSubgraph.verts := by
    rw [hc, ConnectedComponent.mem_supp_iff, ← hcx, ConnectedComponent.eq]
    exact hzreach.symm
  by_contra hnz
  push Not at hnz
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (w.mem_verts_toSubgraph.mp hzv)
  have h0 : i ≠ 0 := by
    intro hi
    subst i
    exact hnz.1 (by simp)
  have hlt : i < w.length := by
    refine lt_of_le_of_ne hi ?_
    intro hi
    rw [hi, w.getVert_length] at hnz
    exact hnz.2 rfl
  have htwo := hw.ncard_neighborSet_toSubgraph_internal_eq_two h0 hlt
  rw [heq _ hzv, hz] at htwo
  contradiction

variable {V : Type*}

private def Matching (P : SimpleGraph V) : Prop :=
  ∀ ⦃x y z⦄, P.Adj x y → P.Adj x z → y = z

private def Unmatched (P : SimpleGraph V) (x : V) : Prop :=
  ∀ y, ¬ P.Adj x y

private def OnSide (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → x ∈ A ∧ y ∈ A

private def inside (G : SimpleGraph V) (A : Set V) : SimpleGraph V where
  Adj x y := x ∈ A ∧ y ∈ A ∧ G.Adj x y
  symm.symm _ _ h := ⟨h.2.1, h.1, h.2.2.symm⟩
  loopless.irrefl _ h := h.2.2.ne rfl

private theorem inside_onSide (G : SimpleGraph V) (A : Set V) : OnSide (inside G A) A :=
by
  intro x y h
  exact ⟨h.1, h.2.1⟩

private theorem inside_matching {P : SimpleGraph V} (hP : Matching P) (A : Set V) :
    Matching (inside P A) :=
by
  intro x y z h h'
  exact hP h.2.2 h'.2.2

private def shortcuts (P F : SimpleGraph V) (B : Set V) : SimpleGraph V where
  Adj b c := b ∈ B ∧ c ∈ B ∧ b ≠ c ∧
    ∃ a a', a ∉ B ∧ a' ∉ B ∧ P.Adj b a ∧ P.Adj c a' ∧ (F).Reachable a a'
  symm.symm _ _ := by
    rintro ⟨hb, hc, hne, a, a', ha, ha', hba, hca', hpath⟩
    exact ⟨hc, hb, hne.symm, a', a, ha', ha, hca', hba, hpath.symm⟩
  loopless.irrefl _ h := h.2.2.1 rfl

private def Represents (P S : SimpleGraph V) (e f : Sym2 V) : Prop :=
  (e ∉ (S).edgeSet ∧ f = e) ∨
    (e ∈ (S).edgeSet ∧ ∃ x ∈ e, ∃ z, P.Adj x z ∧ f = s(x, z))

section Compression

variable {P RA RB : SimpleGraph V} {B : Set V}

private theorem withinA (hB : OnSide RB B) {x y : V}
    (hx : x ∉ B) (hy : y ∉ B) (h : (P ⊔ (RA ⊔ RB)).Adj x y) : (inside P Bᶜ ⊔ RA).Adj x y := by
  rcases h with hp | ha | hb
  · exact Or.inl ⟨hx, hy, hp⟩
  · exact Or.inr ha
  · exact (hx (hB hb).1).elim

private theorem withinB (hA : OnSide RA Bᶜ) {x y : V}
    (hx : x ∈ B) (hy : y ∈ B) (h : (P ⊔ (RA ⊔ RB)).Adj x y) : (inside P B ⊔ RB).Adj x y := by
  rcases h with hp | ha | hb
  · exact Or.inl ⟨hx, hy, hp⟩
  · exact ((hA ha).1 hx).elim
  · exact Or.inr hb

private theorem across (hA : OnSide RA Bᶜ) (hB : OnSide RB B) {x y : V}
    (hx : x ∉ B) (hy : y ∈ B) (h : (P ⊔ (RA ⊔ RB)).Adj x y) : P.Adj x y := by
  rcases h with hp | ha | hb
  · exact hp
  · exact ((hA ha).2 hy).elim
  · exact (hx (hB hb).1).elim

private theorem not_shortcut_of_inside (hP : Matching P) {x y : V}
    (hxy : (inside P B).Adj x y) (hs : (shortcuts P RA B).Adj x y) : False := by
  obtain ⟨_, _, _, a, _, ha, _, hxa, _, _⟩ := hs
  exact ha (hP hxy.2.2 hxa ▸ hxy.2.1)

private theorem firstReturn (hA : OnSide RA Bᶜ) (hB : OnSide RB B) {u v : V}
    (p : (P ⊔ (RA ⊔ RB)).Walk u v) (hu : u ∉ B) (hv : v ∈ B) :
    ∃ a b, a ∉ B ∧ b ∈ B ∧ (inside P Bᶜ ⊔ RA).Reachable u a ∧ P.Adj b a ∧
      s(a, b) ∈ p.edges ∧ ∃ q : (P ⊔ (RA ⊔ RB)).Walk b v, q.edges.Sublist p.edges := by
  induction p with
  | nil => exact (hu hv).elim
  | @cons u w v e p ih =>
    by_cases hw : w ∈ B
    · exact ⟨u, w, hu, hw, .rfl, (across hA hB hu hw e).symm,
        List.mem_cons_self, p, (List.Sublist.refl _).cons _⟩
    · obtain ⟨a, b, ha, hb, hreach, hba, he, q, hq⟩ := ih hw hv
      exact ⟨a, b, ha, hb, (withinA hB hu hw e).reachable.trans hreach, hba,
        List.mem_cons_of_mem _ he, q, hq.cons _⟩

private theorem compressTrail (hP : Matching P) (hA : OnSide RA Bᶜ)
    (hB : OnSide RB B) (hRB : ∀ ⦃x y⦄, (inside P B ⊔ (shortcuts P (inside P Bᶜ ⊔ RA) B)).Adj x y → ¬ RB.Adj x y)
    {u v : V} (p : (P ⊔ (RA ⊔ RB)).Walk u v) (hp : p.IsTrail) (hu : u ∈ B) (hv : v ∈ B) :
    ∃ q : (inside P B ⊔ shortcuts P (inside P Bᶜ ⊔ RA) B ⊔ RB).Walk u v, q.IsTrail ∧ (q.Nil → p.Nil) ∧
      ∀ ⦃e f⦄, e ∈ q.edges → Represents P (shortcuts P (inside P Bᶜ ⊔ RA) B) e f → f ∈ p.edges := by
  generalize heq : p.length = n
  induction n using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    cases p with
    | nil =>
      exact ⟨.nil, Walk.IsTrail.nil, (fun _ => Walk.Nil.nil), by intro e f he _; exact (List.not_mem_nil he).elim⟩
    | @cons u w v e p =>
      have hnodup := List.nodup_cons.mp hp.edges_nodup
      have step : ∃ b ∈ B, ∃ q : (P ⊔ (RA ⊔ RB)).Walk b v, q.edges.Sublist p.edges ∧ (inside P B ⊔ shortcuts P (inside P Bᶜ ⊔ RA) B ⊔ RB).Adj u b ∧
          Represents P (shortcuts P (inside P Bᶜ ⊔ RA) B) s(u, b) s(u, w) ∧
          (∀ ⦃f⦄, Represents P (shortcuts P (inside P Bᶜ ⊔ RA) B) s(u, b) f → f ∈ (Walk.cons e p).edges) := by
        by_cases hw : w ∈ B
        · have hab := withinB hA hu hw e
          have hno : s(u, w) ∉ (shortcuts P (inside P Bᶜ ⊔ RA) B).edgeSet := by
            intro hs
            exact hab.elim (fun h => not_shortcut_of_inside hP h hs)
              (fun h => hRB (Or.inr hs) h)
          have hFB : (inside P B ⊔ shortcuts P (inside P Bᶜ ⊔ RA) B ⊔ RB).Adj u w := hab.elim (fun h => Or.inl (Or.inl h)) Or.inr
          refine ⟨w, hw, p, List.Sublist.refl _, hFB, Or.inl ⟨hno, rfl⟩, ?_⟩
          rintro f (⟨_, rfl⟩ | ⟨hs, _, _, _, _, _⟩)
          · exact List.mem_cons_self
          · exact (hno hs).elim
        · have hcross := (across hA hB hw hu e.symm).symm
          obtain ⟨a, b, ha, hb, hreach, hba, he, q, hq⟩ := firstReturn hA hB p hw hv
          have hub : u ≠ b := by
            rintro rfl
            have haw := hP hcross hba
            subst a
            apply hnodup.1
            change s(u, w) ∈ p.edges
            rw [Sym2.eq_swap]
            exact he
          have hs : s(u, b) ∈ (shortcuts P (inside P Bᶜ ⊔ RA) B).edgeSet := ⟨hu, hb, hub, w, a, hw, ha, hcross, hba, hreach⟩
          refine ⟨b, hb, q, hq, Or.inl (Or.inr hs),
            Or.inr ⟨hs, u, Sym2.mem_mk_left _ _, w, hcross, rfl⟩, ?_⟩
          rintro f (⟨hno, _⟩ | ⟨_, x, hx, z, hxz, rfl⟩)
          · exact (hno hs).elim
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · rw [hP hxz hcross]
            exact List.mem_cons_self
          · rw [hP hxz hba, Sym2.eq_swap]
            exact List.mem_cons_of_mem _ he
      obtain ⟨b, hb, q, hsub, hab, hs, hrepresented⟩ := step
      have hlen : q.length < n := by
        have hle := hsub.length_le
        simp only [Walk.length_edges] at hle
        rw [← heq, Walk.length_cons]
        exact Nat.lt_succ_of_le hle
      obtain ⟨t, ht, _, horigin⟩ := ih q.length hlen q ⟨hsub.nodup hnodup.2⟩ hb hv rfl
      refine ⟨.cons hab t, ht.cons hab ?_, fun h => (Walk.not_nil_cons h).elim, ?_⟩
      · intro he
        exact hnodup.1 (hsub.subset (horigin he hs))
      · intro a f ha hf
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hrepresented hf
        · exact List.mem_cons_of_mem _ (hsub.subset (horigin ha hf))

private theorem acyclic_of_compression (hP : Matching P) (hA : OnSide RA Bᶜ)
    (hB : OnSide RB B) (hRB : ∀ ⦃x y⦄, (inside P B ⊔ (shortcuts P (inside P Bᶜ ⊔ RA) B)).Adj x y → ¬ RB.Adj x y)
    (hFA : (inside P Bᶜ ⊔ RA).IsAcyclic) (hFB : (inside P B ⊔ shortcuts P (inside P Bᶜ ⊔ RA) B ⊔ RB).IsAcyclic) : (P ⊔ (RA ⊔ RB)).IsAcyclic := by
  classical
  intro u p hp
  by_cases h : ∃ v ∈ p.support, v ∈ B
  · obtain ⟨v, hv, hvB⟩ := h
    have hcycle : (p.rotate v hv).IsCycle := (Walk.isCycle_rotate hv).2 hp
    obtain ⟨q, hq, hnil, _⟩ :=
      compressTrail hP hA hB hRB (p.rotate v hv) hcycle.isTrail hvB hvB
    exact hcycle.not_nil (hnil (Walk.isPath_iff_nil.mp ((hFB.isPath_iff_isTrail q).2 hq)))
  · have htransfer : ∀ e ∈ p.edges, e ∈ (inside P Bᶜ ⊔ RA).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | h x y =>
        have hx := p.fst_mem_support_of_mem_edges he
        have hy := p.snd_mem_support_of_mem_edges he
        exact withinA hB (fun hxB => h ⟨x, hx, hxB⟩) (fun hyB => h ⟨y, hy, hyB⟩)
          (p.edges_subset_edgeSet he)
    exact hFA (p.transfer (inside P Bᶜ ⊔ RA) htransfer) (hp.transfer htransfer)

end Compression

private theorem degree_le_two [Finite V] {P R : SimpleGraph V}
    (hP : Matching P) (hR : Matching R) (x : V) :
    ((P ⊔ R).neighborSet x).ncard ≤ 2 := by
  have one (H : SimpleGraph V) (hH : Matching H) : (H.neighborSet x).ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr fun _ hy _ hz => hH hy hz
  rw [neighborSet_sup]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (one P hP) (one R hR))

private theorem crossing_degree_one {P R : SimpleGraph V} {B : Set V} {b a : V}
    (hP : Matching P) (hR : Matching R) (hb : b ∈ B) (hba : P.Adj b a)
    (hr : ∃ w, R.Adj a w) :
    ((inside P Bᶜ ⊔ R).neighborSet a).ncard = 1 := by
  obtain ⟨w, hw⟩ := hr
  have hset : (inside P Bᶜ ⊔ R).neighborSet a = {w} := by
    ext z
    constructor
    · intro hz
      rcases (show (inside P Bᶜ ⊔ R).Adj a z from hz) with hp | hRz
      · exact (hp.2.1 (hP hba.symm hp.2.2 ▸ hb)).elim
      · exact Set.mem_singleton_iff.mpr (hR hRz hw)
    · intro hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inr hw
  rw [hset, Set.ncard_singleton]

private theorem shortcuts_matching [Finite V] [DecidableEq V] {P R : SimpleGraph V}
    {B : Set V} (hP : Matching P) (hR : Matching R)
    (hcover : ∀ a ∉ B, ∃ w, R.Adj a w) :
    Matching (shortcuts P (inside P Bᶜ ⊔ R) B) := by
  intro b c d hbc hbd
  obtain ⟨hb, hc, hne, a, a', ha, ha', hba, hca', hp⟩ := hbc
  obtain ⟨_, hd, hne', aa, a'', _, ha'', hbaa, hda'', hq⟩ := hbd
  have heq := hP hba hbaa
  subst aa
  have haa' : a ≠ a' := by
    rintro rfl
    exact hne (hP hba.symm hca'.symm)
  have hend := degreeOne_eq_endpoint (degree_le_two (inside_matching hP Bᶜ) hR) haa' hp hq
    (crossing_degree_one hP hR hb hba (hcover a ha))
    (crossing_degree_one hP hR hc hca' (hcover a' ha'))
    (crossing_degree_one hP hR hd hda'' (hcover a'' ha''))
  rcases hend with h | h
  · subst a''
    exact (hne' (hP hba.symm hda''.symm)).elim
  · subst a''
    exact hP hca'.symm hda''.symm

private theorem matching_with_shortcuts {P F : SimpleGraph V} {B : Set V}
    (hP : Matching P) (hS : Matching (shortcuts P F B)) :
    Matching (inside P B ⊔ shortcuts P F B) := by
  have mixed {b c d : V} (hc : (inside P B).Adj b c) (hd : (shortcuts P F B).Adj b d) :
      False := by
    obtain ⟨_, _, _, a, _, ha, _, hba, _, _⟩ := hd
    exact ha (hP hc.2.2 hba ▸ hc.2.1)
  intro x y z hy hz
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact hP hy.2.2 hz.2.2
  · exact (mixed hy hz).elim
  · exact (mixed hz hy).elim
  · exact hS hy hz

private theorem shortcuts_onSide {P F : SimpleGraph V} {B : Set V} :
    OnSide (inside P B ⊔ shortcuts P F B) B := by
  intro x y h
  rcases h with hp | hs
  · exact ⟨hp.1, hp.2.1⟩
  · exact ⟨hs.1, hs.2.1⟩

private theorem matching_union_sides {R T : SimpleGraph V} {B : Set V}
    (hR : Matching R) (hT : Matching T) (hA : OnSide R Bᶜ) (hB : OnSide T B) :
    Matching (R ⊔ T) := by
  intro x y z hy hz
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact hR hy hz
  · exact ((hA hy).1 (hB hz).1).elim
  · exact ((hA hz).1 (hB hy).1).elim
  · exact hT hy hz

private theorem map_isAcyclic {W : Type*} (e : W ↪ V)
    {G : SimpleGraph W} (hG : G.IsAcyclic) : (G.map e).IsAcyclic := by
  let f := SimpleGraph.Embedding.map e G
  have hF := f.isoInduceRange.isAcyclic_iff.mp hG
  intro u p hp
  have hrange (x : V) (hx : x ∈ p.support) : x ∈ Set.range f := by
    obtain ⟨edge, he, hx⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp hx
    induction edge using Sym2.ind with
    | h a b =>
      obtain ⟨a', b', _, rfl, rfl⟩ := (map_adj e G a b).mp (p.edges_subset_edgeSet he)
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Set.mem_range_self a'
      · exact Set.mem_range_self b'
  have hmap := Walk.map_induce (s := Set.range f) p hrange
  rw [← hmap] at hp
  exact hF _ (Walk.IsCycle.of_map hp)

private def HasCompletion (G : SimpleGraph V) : Prop :=
  ∀ P : SimpleGraph V, Matching P → (∃ x, Unmatched P x) →
    ∃ R : SimpleGraph V, R ≤ G ∧ Matching R ∧ (∀ x, ∃ y, R.Adj x y) ∧
      (∀ ⦃x y⦄, P.Adj x y → ¬ R.Adj x y) ∧ (P ⊔ R).IsAcyclic

private theorem completeOnSide {W : Type*} {G P : SimpleGraph V} {g : SimpleGraph W}
    {A : Set V} (e : W ↪ V) (hrange : Set.range e = A) (hg : g ≤ G.comap e)
    (hcompletion : HasCompletion g) (hP : Matching P) (hside : OnSide P A)
    {u : V} (hu : u ∈ A) (huP : Unmatched P u) :
    ∃ R : SimpleGraph V, R ≤ G ∧ Matching R ∧ OnSide R A ∧
      (∀ x ∈ A, ∃ y, R.Adj x y) ∧ (∀ ⦃x y⦄, P.Adj x y → ¬ R.Adj x y) ∧
      (P ⊔ R).IsAcyclic := by
  have hmem (a : W) : e a ∈ A := hrange ▸ Set.mem_range_self a
  obtain ⟨u', hu'⟩ := hrange.symm ▸ hu
  have hP' : Matching (P.comap e) := by
    intro x y z hy hz
    exact e.injective (hP hy hz)
  have huP' : Unmatched (P.comap e) u' := by
    intro y hy
    exact huP (e y) (hu' ▸ hy)
  obtain ⟨r, hr, hm, hall, hdis, hforest⟩ := hcompletion (P.comap e) hP' ⟨u', huP'⟩
  let R := r.map e
  have hle : R ≤ G := (map_le_iff_le_comap e r G).2 (hr.trans hg)
  refine ⟨R, hle, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z hy hz
    obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj e r x y).1 hy
    obtain ⟨a', c, ha'c, ha, rfl⟩ := (map_adj e r (e a) z).1 hz
    cases e.injective ha
    exact congrArg e (hm hab ha'c)
  · intro x y h
    obtain ⟨a, b, _, rfl, rfl⟩ := (map_adj e r x y).1 h
    exact ⟨hmem a, hmem b⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := hrange.symm ▸ hx
    obtain ⟨b, hab⟩ := hall a
    exact ⟨e b, (map_adj_apply).2 hab⟩
  · intro x y hp hR
    obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj e r x y).1 hR
    exact hdis hp hab
  · refine (map_isAcyclic e hforest).anti ?_
    intro x y h
    rcases h with hp | hR
    · obtain ⟨hx, hy⟩ := hside hp
      obtain ⟨a, rfl⟩ := hrange.symm ▸ hx
      obtain ⟨b, rfl⟩ := hrange.symm ▸ hy
      exact map_adj_apply.2 (Or.inl hp)
    · obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj e r x y).1 hR
      exact map_adj_apply.2 (Or.inr hab)

private theorem two_unmatched [Finite V] (heven : Even (Nat.card V))
    {P : SimpleGraph V} (hP : Matching P) {u : V} (hu : Unmatched P u) :
    ∃ v, v ≠ u ∧ Unmatched P v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let M : P.Subgraph :=
    { verts := P.support
      Adj := P.Adj
      adj_sub := fun h => h
      edge_vert := fun h => h.left_mem_support
      symm := ⟨fun _ _ h => h.symm⟩ }
  have hm : M.IsMatching := by
    rintro a ⟨b, hb⟩
    exact ⟨b, hb, fun c hc => hP hc hb⟩
  have hs : Even P.support.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    exact hm.even_card
  have hc := (Set.even_ncard_compl_iff heven P.support).2 hs
  by_contra! h
  have hsingle : P.supportᶜ = {u} := by
    ext v
    constructor
    · intro hv
      have hv' : Unmatched P v := fun w hw => hv ⟨w, hw⟩
      exact Set.mem_singleton_iff.mpr (by_contra fun hne => h v hne hv')
    · intro hv
      obtain rfl := Set.mem_singleton_iff.mp hv
      rintro ⟨w, hw⟩
      exact hu w hw
  rw [hsingle, Set.ncard_singleton] at hc
  exact (by decide : ¬ Even (1 : ℕ)) hc

private theorem cube_adj_iff {d : ℕ} {x y : Fin d → Bool} :
    (hypercube d).Adj x y ↔ hammingDist x y = 1 := by
  rw [hypercube, fromRel_adj, hammingDist_comm y x, or_self]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h

private theorem cube_card (d : ℕ) : Fintype.card (Fin d → Bool) = 2 ^ d := by
  simp

private theorem cube_even {d : ℕ} (hd : 0 < d) : Even (Nat.card (Fin d → Bool)) := by
  rw [Nat.card_eq_fintype_card, cube_card]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  refine ⟨2 ^ k, ?_⟩
  rw [pow_succ, Nat.mul_two]

private def flip {d : ℕ} (i : Fin d) (x : Fin d → Bool) : Fin d → Bool :=
  Function.update x i (!x i)

private theorem flip_twice {d : ℕ} (i : Fin d) (x : Fin d → Bool) :
    flip i (flip i x) = x := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [flip]
  · simp [flip, Function.update_of_ne hj]

private theorem flip_ne {d : ℕ} (i : Fin d) (x : Fin d → Bool) : flip i x ≠ x := by
  intro h
  have hi := congrFun h i
  simp [flip] at hi

private def direction {d : ℕ} (i : Fin d) : SimpleGraph (Fin d → Bool) where
  Adj x y := flip i x = y
  symm.symm x y h := by rw [← h, flip_twice]
  loopless.irrefl x := flip_ne i x

private theorem direction_le {d : ℕ} (i : Fin d) : direction i ≤ hypercube d := by
  intro x y h
  change flip i x = y at h
  subst y
  apply cube_adj_iff.mpr
  unfold hammingDist
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases hj : j = i
  · subst hj
    simp [flip]
  · simp [flip, hj]

private theorem direction_matching {d : ℕ} (i : Fin d) : Matching (direction i) := by
  intro x y z hy hz
  change flip i x = y at hy
  change flip i x = z at hz
  exact hy.symm.trans hz

private theorem direction_covers {d : ℕ} (i : Fin d) (x : Fin d → Bool) :
    ∃ y, (direction i).Adj x y :=
  ⟨flip i x, rfl⟩

private theorem directions_disjoint {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {x y : Fin d → Bool} (hi : (direction i).Adj x y) (hj : (direction j).Adj x y) :
    False := by
  change flip i x = y at hi
  change flip j x = y at hj
  have h : flip i x = flip j x := hi.trans hj.symm
  have he := congrFun h i
  simp [flip, Function.update_of_ne hij] at he

private theorem matching_reachable {G : SimpleGraph V} (hG : Matching G) {x y : V}
    (h : G.Reachable x y) : x = y ∨ G.Adj x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl rfl
  | @cons x z y h p ih =>
    rcases ih with rfl | hzy
    · exact Or.inr h
    · exact Or.inl (hG h.symm hzy)

private theorem matching_isAcyclic {G : SimpleGraph V} (hG : Matching G) : G.IsAcyclic := by
  intro x p hp
  cases p with
  | nil => exact hp.not_nil .nil
  | @cons x y _ e p =>
    cases p with
    | nil => exact e.ne rfl
    | @cons y z _ f p =>
      have hxz := hG e.symm f
      subst z
      apply (List.nodup_cons.mp hp.isTrail.edges_nodup).1
      change s(x, y) ∈ s(y, x) :: p.edges
      rw [Sym2.eq_swap]
      exact List.mem_cons_self

private theorem square_completion : HasCompletion (hypercube 2) := by
  classical
  intro P hP ⟨u, hu⟩
  obtain ⟨v, hvu, hv⟩ := two_unmatched (cube_even (by decide)) hP hu
  by_cases h : ∃ a b, P.Adj a b
  · obtain ⟨a, b, hab⟩ := h
    have hua : u ≠ a := fun h => hu b (h.symm ▸ hab)
    have hub : u ≠ b := fun h => hu a (h.symm ▸ hab.symm)
    have hva : v ≠ a := fun h => hv b (h.symm ▸ hab)
    have hvb : v ≠ b := fun h => hv a (h.symm ▸ hab.symm)
    have hcard : ({u, v, a, b} : Finset (Fin 2 → Bool)).card = 4 := by
      simp [Finset.card_insert_of_notMem, hvu.symm, hua, hub, hva, hvb, hab.ne]
    have hall : ({u, v, a, b} : Finset (Fin 2 → Bool)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard]; simp)
    have hPedge : P ≤ edge a b := by
      intro x y hxy
      have hx : x ∈ ({u, v, a, b} : Finset (Fin 2 → Bool)) := by rw [hall]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [edge_adj]
      refine ⟨?_, hxy.ne⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact (hu y hxy).elim
      · exact (hv y hxy).elim
      · exact Or.inl ⟨rfl, hP hxy hab⟩
      · exact Or.inr ⟨rfl, hP hxy hab.symm⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, ¬ (direction i).Adj a b := by
      by_cases h : (direction (0 : Fin 2)).Adj a b
      · exact ⟨1, fun h' => directions_disjoint (by decide : (0 : Fin 2) ≠ 1) h h'⟩
      · exact ⟨0, h⟩
    have hunreach : ¬ (direction i).Reachable a b := fun h =>
      (matching_reachable (direction_matching i) h).elim hab.ne hi
    refine ⟨direction i, direction_le i, direction_matching i, direction_covers i, ?_, ?_⟩
    · intro x y hp hr
      have hend := ((edge_adj _ _ x y).mp (hPedge hp)).1
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hi hr
      · exact hi hr.symm
    · exact ((matching_isAcyclic (direction_matching i)).sup_edge_of_not_reachable hunreach).anti
        (sup_le (hPedge.trans le_sup_right) le_sup_left)
  · let i : Fin 2 := 0
    have hbot : P = ⊥ := le_bot_iff.mp fun x y hxy => (h ⟨x, y, hxy⟩).elim
    subst P
    exact ⟨direction i, direction_le i, direction_matching i, direction_covers i,
      (fun _ _ h => h.elim), by simpa only [bot_sup_eq] using matching_isAcyclic (direction_matching i)⟩

private def sliceEmbedding {d : ℕ} (i : Fin (d + 1)) (b : Bool) :
    (Fin d → Bool) ↪ (Fin (d + 1) → Bool) where
  toFun := i.insertNth (α := fun _ => Bool) b
  inj' := by
    intro x y h
    simpa using congrArg (fun z : Fin (d + 1) → Bool => i.removeNth z) h

private theorem slice_range {d : ℕ} (i : Fin (d + 1)) (b : Bool) :
    Set.range (sliceEmbedding i b) = {x | x i = b} :=
  Set.ext fun x => insertNth_mem_slice_iff i b x

private theorem slice_le {d : ℕ} (i : Fin (d + 1)) (b : Bool) :
    hypercube d ≤ (hypercube (d + 1)).comap (sliceEmbedding i b) := by
  intro x y h
  exact cube_adj_iff.mpr (by
    change hammingDist (i.insertNth (α := fun _ => Bool) b x)
      (i.insertNth (α := fun _ => Bool) b y) = 1
    rw [hammingDist_insertNth]
    exact cube_adj_iff.mp h)

private theorem cube_completion (d : ℕ) (hd : 2 ≤ d) : HasCompletion (hypercube d) := by
  induction d, hd using Nat.le_induction with
  | base => exact square_completion
  | succ d hd ih =>
    classical
    intro P hP ⟨u, hu⟩
    obtain ⟨v, hvu, hv⟩ := two_unmatched (cube_even (by omega)) hP hu
    have hne : ¬ ∀ i, u i = v i := fun h => hvu (funext h).symm
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    let B : Set (Fin (d + 1) → Bool) := {w | w i = v i}
    let PA := inside P Bᶜ
    let PB := inside P B
    have huA : u ∈ Bᶜ := hi
    have hvB : v ∈ B := rfl
    have hArange : Set.range (sliceEmbedding i (u i)) = Bᶜ := by
      rw [slice_range]
      ext w
      change w i = u i ↔ w i ≠ v i
      cases hu' : u i <;> cases hv' : v i <;> cases hw : w i <;> simp_all
    have hPAmiss : Unmatched PA u := fun w h => hu w h.2.2
    obtain ⟨RA, hRAle, hRAm, hRA, hRAcover, hRAdis, hFA⟩ :=
      completeOnSide (sliceEmbedding i (u i)) hArange (slice_le i (u i)) ih
        (inside_matching hP Bᶜ) (inside_onSide P Bᶜ) huA hPAmiss
    let S := shortcuts P (PA ⊔ RA) B
    have hBm : Matching (PB ⊔ S) :=
      matching_with_shortcuts hP (shortcuts_matching hP hRAm hRAcover)
    have hBmiss : Unmatched (PB ⊔ S) v := by
      intro w h
      rcases h with hp | hs
      · exact hv w hp.2.2
      · obtain ⟨_, _, _, a, _, _, _, hva, _, _⟩ := hs
        exact hv a hva
    obtain ⟨RB, hRBle, hRBm, hRB, hRBcover, hRBdis, hFB⟩ :=
      completeOnSide (sliceEmbedding i (v i)) (slice_range i (v i)) (slice_le i (v i)) ih
        hBm shortcuts_onSide hvB hBmiss
    refine ⟨RA ⊔ RB, sup_le hRAle hRBle, matching_union_sides hRAm hRBm hRA hRB, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ B
      · obtain ⟨y, hy⟩ := hRBcover x hx
        exact ⟨y, Or.inr hy⟩
      · obtain ⟨y, hy⟩ := hRAcover x hx
        exact ⟨y, Or.inl hy⟩
    · intro x y hp hR
      rcases hR with ha | hb
      · obtain ⟨hx, hy⟩ := hRA ha
        exact hRAdis ⟨hx, hy, hp⟩ ha
      · obtain ⟨hx, hy⟩ := hRB hb
        exact hRBdis (Or.inl ⟨hx, hy, hp⟩) hb
    · exact acyclic_of_compression hP hRA hRB hRBdis hFA hFB

private theorem perfect_extends {d : ℕ} (hd : 2 ≤ d) {P : (hypercube d).Subgraph}
    (hP : P.IsPerfectMatching) :
    ∃ (x : Fin d → Bool) (p : (hypercube d).Walk x x),
      p.IsHamiltonianCycle ∧ ∀ e ∈ P.edgeSet, e ∈ p.edges := by
  classical
  let x : Fin d → Bool := fun _ => false
  obtain ⟨y, hxy, _⟩ := hP.1 (hP.2 x)
  let T := P.spanningCoe.deleteEdges {s(x, y)}
  have hm : Matching T := by
    intro a b c hb hc
    exact hP.1.eq_of_adj_left (deleteEdges_adj.mp hb).1 (deleteEdges_adj.mp hc).1
  have hmiss : Unmatched T x := by
    intro w hw
    obtain ⟨hw, hn⟩ := deleteEdges_adj.mp hw
    have he := hP.1.eq_of_adj_left hw hxy
    subst w
    exact hn rfl
  obtain ⟨R, hRle, hRm, hRcover, hdis, hforest⟩ := cube_completion d hd T hm ⟨x, hmiss⟩
  let R' := (hypercube d).toSubgraph R hRle
  have hR : R'.IsPerfectMatching := Subgraph.isPerfectMatching_iff.mpr fun a => by
    obtain ⟨b, hb⟩ := hRcover a
    exact ⟨b, hb, fun c hc => hRm hc hb⟩
  have hcard : 2 < 2 ^ d := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    norm_num at h
    omega
  obtain ⟨z, hzx, hzy⟩ : ∃ z, z ≠ x ∧ z ≠ y := by
    by_contra! h
    have hall : (Finset.univ : Finset (Fin d → Bool)) ⊆ {x, y} := by
      intro z _
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr (h z hzx)
    have hle := Finset.card_le_card hall
    rw [Finset.card_univ, cube_card] at hle
    have h2 : ({x, y} : Finset (Fin d → Bool)).card ≤ 2 := Finset.card_le_two
    omega
  refine ⟨x, finish hP hR hxy hzx hzy ?_ ?_⟩
  · intro a b hp hr
    by_contra hne
    exact hdis (show T.Adj a b from deleteEdges_adj.mpr ⟨hp, hne⟩) hr
  · refine hforest.anti ?_
    intro a b hab
    obtain ⟨hab, hne⟩ := deleteEdges_adj.mp hab
    exact hab.elim (fun hp => Or.inl (deleteEdges_adj.mpr ⟨hp, hne⟩)) Or.inr

end HypercubeCompletion

theorem OMA.solution : OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1.H1 := by
  intro d hd M _ h
  obtain ⟨P, hP, hMP⟩ := h
  obtain ⟨a, p, hp, hall⟩ := HypercubeCompletion.perfect_extends hd hP
  exact ⟨a, p, hp, fun e he => hall e (Subgraph.edgeSet_mono hMP he)⟩
