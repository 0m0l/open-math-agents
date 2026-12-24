import OMAStatements.S_well_ve_covered_girth_eight

open OMA.S_well_ve_covered_girth_eight

/-!
# Proof that no connected well-ve-covered graph with `δ(G) ≥ 2` has girth eight

We follow the efficient-domination and local-exchange framework of Büyükçolak–Kuenzel
(arXiv:2612.08962):
1. Every finite well-ve-covered graph without isolated vertices and with `g(G) ≥ 8`
   admits an efficient dominating set `D`, and every minimal independent ve-dominating
   set has cardinality `|D|` (Proposition 3.4, Lemma 3.5, Corollary 3.6).
2. In such a graph (with `δ(G) ≥ 2`), every efficient dominating set contains a vertex
   of degree two (Lemma 3.8).
3. Around a degree-two center `r ∈ D` with `N(r) = {b, c}`, every pair of neighbors
   `x ∈ N(b) \ {r}`, `y ∈ N(c) \ {r}` has distinct centers `e, f ∈ D` whose blocks
   must be joined by a unique edge `pq` with `p ≠ x`, `q ≠ y`, yielding a nine-cycle
   `r-b-x-e-p-q-f-y-c-r`.
4. Strengthening Lemma 4.3 to girth `≥ 8` (via two size-`|D| - 1` exchanges eliminating
   the two girth-8 obstructions), no such nine-cycle can have `d(r) = d(e) = 2` unless
   `G ≅ C₉` (contradicting `g(G) = 8`).
5. Thus every center in `B_b ∪ B_c` has degree at least three, and the local exchange
   `S = (D \ {r, e, f}) ∪ {b, c, p, q'}` (for `q' ∈ C_f \ {y, q}`) yields a minimal
   independent ve-dominating set of size `|D| + 1`, contradicting well-ve-coveredness.
-/

section Helpers

open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-! ### 1. Short-cycle exclusion from `8 ≤ G.egirth` -/

private lemma le_length_of_isCycle (hg : (8 : ℕ∞) ≤ G.egirth)
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) : 8 ≤ p.length := by
  have hle : G.egirth ≤ (p.length : ℕ∞) := by
    change (⨅ (u : V) (p : G.Walk u u) (_ : p.IsCycle), (p.length : ℕ∞)) ≤ (p.length : ℕ∞)
    exact iInf_le_of_le u (iInf_le_of_le p (iInf_le _ hp))
  have : (8 : ℕ∞) ≤ (p.length : ℕ∞) := hg.trans hle
  exact_mod_cast this

private lemma not_mem_edges_of_isPath_end {u v : V} {p : G.Walk v u}
    (hp : p.IsPath) (hl : 2 ≤ p.length) : s(u, v) ∉ p.edges := by
  intro hmem
  cases p with
  | nil => simp at hl
  | @cons _ w _ h1 q =>
    cases q with
    | nil => simp at hl
    | @cons _ x _ h2 r =>
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      rcases hmem with heq | hmem
      · rw [Sym2.eq_iff] at heq
        exact heq.elim (fun h => G.loopless.irrefl _ (h.2 ▸ h1)) (fun h => hnd.2.1 (h.1 ▸ r.end_mem_support))
      · have hq : s(v, u) ∈ (SimpleGraph.Walk.cons h2 r).edges := by
          rw [Sym2.eq_swap, SimpleGraph.Walk.edges_cons, List.mem_cons]
          exact hmem
        exact hnd.1 (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hq)

private lemma no_c3 (hg : (8 : ℕ∞) ≤ G.egirth) {a b c : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) : False := by
  have hne_bc : b ≠ c := h2.ne
  have hne_ba : b ≠ a := h1.ne.symm
  have hne_ca : c ≠ a := h3.ne
  let q : G.Walk b a := .cons h2 (.cons h3 .nil)
  have hqp : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [q, hne_bc, hne_ba, hne_ca]
  have hcyc : (SimpleGraph.Walk.cons h1 q).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨hqp, not_mem_edges_of_isPath_end hqp (by simp [q])⟩
  have hlen := le_length_of_isCycle hg hcyc
  simp [q] at hlen

private lemma no_c4 (hg : (8 : ℕ∞) ≤ G.egirth) {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let q : G.Walk b a := .cons h2 (.cons h3 (.cons h4 .nil))
  have hqp : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [q, h1.ne.symm, h2.ne, h3.ne, h4.ne, hac.symm, hbd]
  have hcyc : (SimpleGraph.Walk.cons h1 q).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨hqp, not_mem_edges_of_isPath_end hqp (by simp [q])⟩
  have hlen := le_length_of_isCycle hg hcyc
  simp [q] at hlen

private lemma no_c5 (hg : (8 : ℕ∞) ≤ G.egirth) {a b c d e : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e a)
    (hnd : [a, b, c, d, e].Nodup) : False := by
  let q : G.Walk b a := .cons h2 (.cons h3 (.cons h4 (.cons h5 .nil)))
  have hqp : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
    tauto
  have hcyc : (SimpleGraph.Walk.cons h1 q).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨hqp, not_mem_edges_of_isPath_end hqp (by simp [q])⟩
  have hlen := le_length_of_isCycle hg hcyc
  simp [q] at hlen

private lemma no_c6 (hg : (8 : ℕ∞) ≤ G.egirth) {a b c d e f : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e)
    (h5 : G.Adj e f) (h6 : G.Adj f a)
    (hnd : [a, b, c, d, e, f].Nodup) : False := by
  let q : G.Walk b a := .cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 .nil))))
  have hqp : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
    tauto
  have hcyc : (SimpleGraph.Walk.cons h1 q).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨hqp, not_mem_edges_of_isPath_end hqp (by simp [q])⟩
  have hlen := le_length_of_isCycle hg hcyc
  simp [q] at hlen

private lemma no_c7 (hg : (8 : ℕ∞) ≤ G.egirth) {a b c d e f g : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e)
    (h5 : G.Adj e f) (h6 : G.Adj f g) (h7 : G.Adj g a)
    (hnd : [a, b, c, d, e, f, g].Nodup) : False := by
  let q : G.Walk b a := .cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 (.cons h7 .nil)))))
  have hqp : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
    tauto
  have hcyc : (SimpleGraph.Walk.cons h1 q).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨hqp, not_mem_edges_of_isPath_end hqp (by simp [q])⟩
  have hlen := le_length_of_isCycle hg hcyc
  simp [q] at hlen

/-! ### 2. Basic ve-domination and well-ve-coveredness helpers -/

private lemma mem_closedNbhd_iff {a v : V} : v ∈ closedNbhd G a ↔ v = a ∨ G.Adj a v := by
  simp [closedNbhd, SimpleGraph.mem_neighborSet]

private lemma veDom_symm {v a b : V} : VeDominates G v a b ↔ VeDominates G v b a := by
  simp [VeDominates, Set.union_comm]

private lemma veDom_of_mem_left {v a b : V} (h : v ∈ closedNbhd G a) : VeDominates G v a b :=
  Or.inl h

private lemma veDom_of_mem_right {v a b : V} (h : v ∈ closedNbhd G b) : VeDominates G v a b :=
  Or.inr h

private lemma indep_subset {S T : Set V} (hS : G.IsIndepSet S) (hTS : T ⊆ S) :
    G.IsIndepSet T :=
  fun _ ha _ hb hab => hS (hTS ha) (hTS hb) hab

private lemma exists_min_veDom_subset [Fintype V] {S : Set V} (hS : IsVeDominating G S) :
    ∃ D ⊆ S, Minimal (IsVeDominating G) D := by
  classical
  have hfin : (S.toFinset.powerset.filter (fun t : Finset V => IsVeDominating G (t : Set V))).Nonempty :=
    ⟨S.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), by simpa using hS⟩⟩
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image _ Finset.card hfin
  have htf := Finset.mem_filter.mp ht
  have htS : (t : Set V) ⊆ S := by
    intro x hx
    exact Set.mem_toFinset.mp (Finset.mem_powerset.mp htf.1 hx)
  refine ⟨(t : Set V), htS, htf.2, ?_⟩
  intro u hu hut
  have hu_mem : u.toFinset ∈ S.toFinset.powerset.filter (fun s : Finset V => IsVeDominating G (s : Set V)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, by simpa using hu⟩
    intro x hx
    exact Set.mem_toFinset.mpr (htS (hut (Set.mem_toFinset.mp hx)))
  have hcard_le : t.card ≤ u.toFinset.card := hmin _ hu_mem
  have hsub : u.toFinset ⊆ t := fun x hx => Finset.mem_coe.mp (hut (Set.mem_toFinset.mp hx))
  have heq : u.toFinset = t := Finset.eq_of_subset_of_card_le hsub hcard_le
  intro x hx
  have : x ∈ u.toFinset := by rwa [heq]
  exact Set.mem_toFinset.mp this

private lemma exists_min_indep_veDom [Fintype V] (G : SimpleGraph V) :
    ∃ D : Set V, G.IsIndepSet D ∧ Minimal (IsVeDominating G) D := by
  have hmax : ∃ I : Set V, Maximal G.IsIndepSet I := by
    classical
    let F : Finset (Finset V) := Finset.univ.filter (fun t : Finset V => G.IsIndepSet (t : Set V))
    have hne : F.Nonempty := ⟨∅, by simp [F, SimpleGraph.IsIndepSet]⟩
    obtain ⟨t, ht, hcard⟩ := Finset.exists_max_image F Finset.card hne
    refine ⟨(t : Set V), (Finset.mem_filter.mp ht).2, ?_⟩
    intro u hu htu
    have huF : u.toFinset ∈ F := by simp [F, hu]
    have hle : u.toFinset.card ≤ t.card := hcard _ huF
    have hsub : t ⊆ u.toFinset := fun x hx => Set.mem_toFinset.mpr (htu hx)
    have heq : t = u.toFinset := Finset.eq_of_subset_of_card_le hsub hle
    intro x hx
    have : x ∈ t := by rw [heq]; exact Set.mem_toFinset.mpr hx
    exact this
  obtain ⟨I, hI⟩ := hmax
  have hdom : IsVeDominating G I := by
    intro a b hab
    by_cases ha : a ∈ I
    · exact ⟨a, ha, veDom_of_mem_left (by simp [closedNbhd])⟩
    · have : ¬ G.IsIndepSet (insert a I) := fun h =>
        ha (hI.2 h (Set.subset_insert a I) (Set.mem_insert a I))
      simp only [SimpleGraph.isIndepSet_iff, Set.Pairwise, not_forall, not_not] at this
      obtain ⟨x, hx, y, hy, hxy, hadj⟩ := this
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact ⟨y, hy, veDom_of_mem_left (by simp [closedNbhd, hadj])⟩
      · rcases hy with rfl | hy
        · exact ⟨x, hx, veDom_of_mem_left (by simp [closedNbhd, hadj.symm])⟩
        · exact absurd hadj (hI.1 hx hy hxy)
  obtain ⟨D, hDI, hDmin⟩ := exists_min_veDom_subset hdom
  exact ⟨D, indep_subset hI.1 hDI, hDmin⟩

private lemma wvc_le_ncard [Fintype V] (hwvc : IsWellVeCovered G)
    {D S : Set V} (hDi : G.IsIndepSet D) (hDm : Minimal (IsVeDominating G) D)
    (hSi : G.IsIndepSet S) (hSv : IsVeDominating G S) :
    D.ncard ≤ S.ncard := by
  obtain ⟨S', hS'S, hS'm⟩ := exists_min_veDom_subset hSv
  have heq : D.ncard = S'.ncard := hwvc D S' hDi hDm (indep_subset hSi hS'S) hS'm
  rw [heq]
  exact Set.ncard_le_ncard hS'S (Set.toFinite S)

private lemma wvc_min_of_ncard_eq [Fintype V] (hwvc : IsWellVeCovered G)
    {D S : Set V} (hDi : G.IsIndepSet D) (hDm : Minimal (IsVeDominating G) D)
    (hSi : G.IsIndepSet S) (hSv : IsVeDominating G S) (hcard : S.ncard = D.ncard) :
    Minimal (IsVeDominating G) S := by
  obtain ⟨S', hS'S, hS'm⟩ := exists_min_veDom_subset hSv
  have heq : D.ncard = S'.ncard := hwvc D S' hDi hDm (indep_subset hSi hS'S) hS'm
  have hS'eq : S' = S := Set.eq_of_subset_of_ncard_le hS'S (by omega) (Set.toFinite S)
  rwa [← hS'eq]

private lemma wvc_not_veDom_of_lt [Fintype V] (hwvc : IsWellVeCovered G)
    {D S : Set V} (hDi : G.IsIndepSet D) (hDm : Minimal (IsVeDominating G) D)
    (hSi : G.IsIndepSet S) (hlt : S.ncard < D.ncard) :
    ¬ IsVeDominating G S :=
  fun hSv => not_le_of_gt hlt (wvc_le_ncard hwvc hDi hDm hSi hSv)

private lemma wvc_exists_redundant_of_gt [Fintype V] (hwvc : IsWellVeCovered G)
    {D S : Set V} (hDi : G.IsIndepSet D) (hDm : Minimal (IsVeDominating G) D)
    (hSi : G.IsIndepSet S) (hSv : IsVeDominating G S) (hgt : D.ncard < S.ncard) :
    ∃ x ∈ S, IsVeDominating G (S \ {x}) := by
  by_contra h
  push Not at h
  have hSm : Minimal (IsVeDominating G) S := by
    refine ⟨hSv, ?_⟩
    intro T hTv hTS
    by_contra hne
    have : ∃ x ∈ S, x ∉ T := by
      by_contra hall
      push Not at hall
      exact hne hall
    obtain ⟨x, hxS, hxT⟩ := this
    have hTsub : T ⊆ S \ {x} := fun y hy => ⟨hTS hy, fun hyx => hxT (hyx ▸ hy)⟩
    exact h x hxS (fun a b hab => let ⟨v, hv, hdom⟩ := hTv a b hab; ⟨v, hTsub hv, hdom⟩)
  exact (ne_of_lt hgt) (hwvc D S hDi hDm hSi hSm)

private lemma has_priv_edge_of_min {D : Set V} (hDm : Minimal (IsVeDominating G) D)
    {x : V} (hx : x ∈ D) :
    ∃ a b : V, G.Adj a b ∧ VeDominates G x a b ∧ ∀ y ∈ D, y ≠ x → ¬ VeDominates G y a b := by
  by_contra h
  push Not at h
  have hsub : IsVeDominating G (D \ {x}) := by
    intro a b hab
    obtain ⟨v, hvD, hdom⟩ := hDm.1 a b hab
    by_cases hvx : v = x
    · subst hvx
      obtain ⟨y, hyD, hyx, hydom⟩ := h a b hab hdom
      exact ⟨y, ⟨hyD, hyx⟩, hydom⟩
    · exact ⟨v, ⟨hvD, hvx⟩, hdom⟩
  have heq : D ⊆ D \ {x} := hDm.2 hsub Set.sdiff_subset
  exact (heq hx).2 rfl

private lemma is_priv_adj {D : Set V} (hDi : G.IsIndepSet D) {x p : V}
    (hx : x ∈ D) (hxp : G.Adj x p) (huniq : ∀ y ∈ D, y ≠ x → ¬ G.Adj y p) :
    ∀ y ∈ D, y ≠ x → ¬ VeDominates G y x p := by
  intro y hyD hyx hdom
  rcases hdom with h1 | h2
  · rw [mem_closedNbhd_iff] at h1
    rcases h1 with rfl | hadj
    · exact hyx rfl
    · exact hDi hx hyD hyx.symm hadj
  · rw [mem_closedNbhd_iff] at h2
    rcases h2 with rfl | hadj
    · exact hDi hx hyD hyx.symm hxp
    · exact huniq y hyD hyx hadj.symm

private lemma is_priv_edge_non_D {D : Set V} {x a b : V}
    (hxa : G.Adj x a)
    (huniq_a : ∀ y ∈ D, y ≠ x → y ≠ a ∧ ¬ G.Adj y a)
    (huniq_b : ∀ y ∈ D, y ≠ x → y ≠ b ∧ ¬ G.Adj y b) :
    VeDominates G x a b ∧ ∀ y ∈ D, y ≠ x → ¬ VeDominates G y a b := by
  refine ⟨veDom_of_mem_left (by simp [closedNbhd, hxa.symm]), ?_⟩
  intro y hyD hyx hdom
  rcases hdom with h1 | h2
  · rw [mem_closedNbhd_iff] at h1
    rcases h1 with rfl | hadj
    · exact (huniq_a y hyD hyx).1 rfl
    · exact (huniq_a y hyD hyx).2 hadj.symm
  · rw [mem_closedNbhd_iff] at h2
    rcases h2 with rfl | hadj
    · exact (huniq_b y hyD hyx).1 rfl
    · exact (huniq_b y hyD hyx).2 hadj.symm

private lemma veDom_of_undom_indep {S : Set V}
    (h : ∀ a b : V, G.Adj a b → (∃ v ∈ S, v ∈ closedNbhd G a) ∨ (∃ v ∈ S, v ∈ closedNbhd G b)) :
    IsVeDominating G S := by
  intro a b hab
  rcases h a b hab with ⟨v, hv, ha⟩ | ⟨v, hv, hb⟩
  · exact ⟨v, hv, Or.inl ha⟩
  · exact ⟨v, hv, Or.inr hb⟩

private lemma veDom_of_non_dom_indep {S : Set V}
    (h : G.IsIndepSet {x : V | ∀ v ∈ S, v ∉ closedNbhd G x}) :
    IsVeDominating G S := by
  intro a b hab
  by_contra hnone
  push Not at hnone
  have ha : ∀ v ∈ S, v ∉ closedNbhd G a := fun v hv hm => hnone v hv (Or.inl hm)
  have hb : ∀ v ∈ S, v ∉ closedNbhd G b := fun v hv hm => hnone v hv (Or.inr hm)
  exact h ha hb hab.ne hab

private lemma not_veDom_of_exists_priv {S : Set V} {x : V}
    (h : ∃ a b : V, G.Adj a b ∧ VeDominates G x a b ∧ ∀ y ∈ S, y ≠ x → ¬ VeDominates G y a b) :
    ¬ IsVeDominating G (S \ {x}) := by
  intro hvd
  obtain ⟨a, b, hab, _, hpriv⟩ := h
  obtain ⟨y, ⟨hyS, hyx⟩, hydom⟩ := hvd a b hab
  exact hpriv y hyS hyx hydom

/-! ### 3. Efficient domination (Proposition 3.4, Lemma 3.5, Corollary 3.6) -/

private def closedSet (G : SimpleGraph V) (D : Set V) : Set V :=
  ⋃ v ∈ D, closedNbhd G v

private def undomSet (G : SimpleGraph V) (D : Set V) : Set V :=
  (closedSet G D)ᶜ

private def privNbhd (G : SimpleGraph V) (D : Set V) (v : V) : Set V :=
  {p : V | p ∉ D ∧ G.Adj v p ∧ ∀ d ∈ D, d ≠ v → ¬ G.Adj d p}

private def frontNbhd (G : SimpleGraph V) (D : Set V) (v : V) : Set V :=
  {p ∈ privNbhd G D v | ∃ z ∈ undomSet G D, G.Adj p z}

private def IsDomMax (G : SimpleGraph V) (D : Set V) : Prop :=
  G.IsIndepSet D ∧ Minimal (IsVeDominating G) D ∧
    ∀ D' : Set V, G.IsIndepSet D' → Minimal (IsVeDominating G) D' →
      (closedSet G D').ncard ≤ (closedSet G D).ncard

private lemma mem_closedSet_iff {D : Set V} {x : V} :
    x ∈ closedSet G D ↔ ∃ v ∈ D, v ∈ closedNbhd G x := by
  simp only [closedSet, Set.mem_iUnion, mem_closedNbhd_iff]
  constructor
  · rintro ⟨v, hv, rfl | hadj⟩
    · exact ⟨x, hv, Or.inl rfl⟩
    · exact ⟨v, hv, Or.inr hadj.symm⟩
  · rintro ⟨w, hw, rfl | hadj⟩
    · exact ⟨w, hw, Or.inl rfl⟩
    · exact ⟨w, hw, Or.inr hadj.symm⟩

private lemma mem_undomSet_iff {D : Set V} {x : V} :
    x ∈ undomSet G D ↔ ∀ v ∈ D, v ∉ closedNbhd G x := by
  simp [undomSet, mem_closedSet_iff]

private lemma undomSet_indep {D : Set V} (hD : IsVeDominating G D) :
    G.IsIndepSet (undomSet G D) := by
  intro a ha b hb _ hab
  obtain ⟨v, hv, hdom⟩ := hD a b hab
  rw [mem_undomSet_iff] at ha hb
  exact hdom.elim (ha v hv) (hb v hv)

private lemma privNbhd_indep (hg : (8 : ℕ∞) ≤ G.egirth) {D : Set V} {v : V} :
    G.IsIndepSet (privNbhd G D v) := by
  intro a ha b hb _ hab
  exact no_c3 hg ha.2.1 hab hb.2.1.symm

private lemma privNbhd_nonempty {D : Set V} (hDi : G.IsIndepSet D) (hDm : Minimal (IsVeDominating G) D)
    {v : V} (hv : v ∈ D) : (privNbhd G D v).Nonempty := by
  obtain ⟨a, b, hab, hdom, hpriv⟩ := has_priv_edge_of_min hDm hv
  have step : ∀ a b : V, G.Adj a b → v ∈ closedNbhd G a →
      (∀ y ∈ D, y ≠ v → ¬ VeDominates G y a b) → (privNbhd G D v).Nonempty := by
    intro a b hab hna hpr
    rw [mem_closedNbhd_iff] at hna
    rcases hna with rfl | hadj
    · refine ⟨b, ?_, hab, ?_⟩
      · intro hbD; exact hDi hv hbD hab.ne hab
      · intro d hdD hdv hdb
        exact hpr d hdD hdv (veDom_of_mem_right (by simp [closedNbhd, hdb.symm]))
    · refine ⟨a, ?_, hadj.symm, ?_⟩
      · intro haD; exact hDi hv haD hadj.ne.symm hadj.symm
      · intro d hdD hdv hda
        exact hpr d hdD hdv (veDom_of_mem_left (by simp [closedNbhd, hda.symm]))
  rcases hdom with ha | hb
  · exact step a b hab ha hpriv
  · exact step b a hab.symm hb (fun y hy hyne hd => hpriv y hy hyne (veDom_symm.mp hd))

private lemma exists_domMax [Fintype V] (G : SimpleGraph V) :
    ∃ D : Set V, IsDomMax G D := by
  classical
  let F : Finset (Finset V) := Finset.univ.filter
    (fun t : Finset V => G.IsIndepSet (t : Set V) ∧ Minimal (IsVeDominating G) (t : Set V))
  obtain ⟨D0, hD0i, hD0m⟩ := exists_min_indep_veDom G
  have hne : F.Nonempty := ⟨D0.toFinset, by simp [F, hD0i, hD0m]⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image F (fun s : Finset V => (closedSet G (s : Set V)).ncard) hne
  have htf := (Finset.mem_filter.mp ht).2
  refine ⟨(t : Set V), htf.1, htf.2, ?_⟩
  intro D' hD'i hD'm
  have hmem : D'.toFinset ∈ F := by simp [F, hD'i, hD'm]
  simpa using hmax _ hmem

private lemma singleton_swap [Fintype V] (hwvc : IsWellVeCovered G)
    {D : Set V} (hD : IsDomMax G D) {v p : V} (hv : v ∈ D) (hE : privNbhd G D v = {p}) :
    IsDomMax G (insert p (D \ {v})) ∧
    closedSet G (insert p (D \ {v})) = closedSet G D ∧
    ∀ z ∈ undomSet G D, ¬ G.Adj p z := by
  have hpE : p ∈ privNbhd G D v := by rw [hE]; rfl
  let D' : Set V := insert p (D \ {v})
  have hD'i : G.IsIndepSet D' := by
    intro a ha b hb hab hadj
    rcases ha with rfl | ⟨haD, hav⟩
    · rcases hb with rfl | ⟨hbD, hbv⟩
      · exact hab rfl
      · exact hpE.2.2 b hbD hbv hadj.symm
    · rcases hb with rfl | ⟨hbD, hbv⟩
      · exact hpE.2.2 a haD hav hadj
      · exact hD.1 haD hbD hab hadj
  have hcl_sub : closedSet G D ⊆ closedSet G D' := by
    intro x hx
    rw [mem_closedSet_iff] at hx ⊢
    obtain ⟨w, hwD, hwx⟩ := hx
    by_cases hwv : w = v
    · rw [hwv] at hwx
      rw [mem_closedNbhd_iff] at hwx
      rcases hwx with rfl | hadj
      · exact ⟨p, Set.mem_insert _ _, by rw [mem_closedNbhd_iff]; exact Or.inr hpE.2.1⟩
      · by_cases hxp : x = p
        · exact ⟨p, Set.mem_insert _ _, by simp [closedNbhd, hxp]⟩
        · have hx_not_priv : x ∉ privNbhd G D v := by rw [hE]; exact hxp
          have hxD : x ∉ D := fun h => hD.1 hv h hadj.ne.symm hadj.symm
          simp only [privNbhd, Set.mem_ofPred_eq, not_and, not_forall, not_not] at hx_not_priv
          obtain ⟨d, hdD, hdv, hdx⟩ := hx_not_priv hxD hadj.symm
          exact ⟨d, Set.mem_insert_of_mem _ ⟨hdD, hdv⟩, by simp [closedNbhd, hdx.symm]⟩
    · exact ⟨w, Set.mem_insert_of_mem _ ⟨hwD, hwv⟩, hwx⟩
  have hD'v : IsVeDominating G D' := by
    intro a b hab
    obtain ⟨w, hwD, hwdom⟩ := hD.2.1.1 a b hab
    rcases hwdom with ha | hb
    · have : a ∈ closedSet G D := mem_closedSet_iff.mpr ⟨w, hwD, ha⟩
      obtain ⟨w', hw', ha'⟩ := mem_closedSet_iff.mp (hcl_sub this)
      exact ⟨w', hw', Or.inl ha'⟩
    · have : b ∈ closedSet G D := mem_closedSet_iff.mpr ⟨w, hwD, hb⟩
      obtain ⟨w', hw', hb'⟩ := mem_closedSet_iff.mp (hcl_sub this)
      exact ⟨w', hw', Or.inr hb'⟩
  have hcard : D'.ncard = D.ncard := by
    have hp_not : p ∉ D \ {v} := fun h => hpE.1 h.1
    rw [Set.ncard_insert_of_notMem hp_not (Set.toFinite _), Set.ncard_sdiff_singleton_of_mem hv]
    have hpos : 0 < D.ncard := Set.ncard_pos (Set.toFinite D) |>.mpr ⟨v, hv⟩
    omega
  have hD'm : Minimal (IsVeDominating G) D' :=
    wvc_min_of_ncard_eq hwvc hD.1 hD.2.1 hD'i hD'v hcard
  have hcl_eq : closedSet G D' = closedSet G D :=
    (Set.eq_of_subset_of_ncard_le hcl_sub (hD.2.2 D' hD'i hD'm) (Set.toFinite _)).symm
  refine ⟨⟨hD'i, hD'm, fun D'' hD''i hD''m => by rw [hcl_eq]; exact hD.2.2 D'' hD''i hD''m⟩, hcl_eq, ?_⟩
  intro z hz hadj
  have hzD' : z ∈ closedSet G D' := mem_closedSet_iff.mpr ⟨p, Set.mem_insert _ _, by simp [closedNbhd, hadj.symm]⟩
  rw [hcl_eq] at hzD'
  exact hz hzD'

private lemma privNbhd_after_singleton_swap (hg : (8 : ℕ∞) ≤ G.egirth)
    {D : Set V} (hDi : G.IsIndepSet D) {v d t q : V}
    (hv : v ∈ D) (hd : d ∈ D) (hdv : d ≠ v) (hEd : privNbhd G D d = {t})
    (hq : q ∈ privNbhd G D v) (hqt : G.Adj q t) :
    privNbhd G (insert t (D \ {d})) v = privNbhd G D v \ {q} := by
  have htE : t ∈ privNbhd G D d := by rw [hEd]; rfl
  ext s
  constructor
  · intro hs
    have hs_ne_q : s ≠ q := by
      intro hsq; subst hsq
      exact hs.2.2 t (Set.mem_insert _ _) (fun h => htE.1 (h ▸ hv)) hqt.symm
    have hs_not_D : s ∉ D := by
      intro hsD
      by_cases hsd : s = d
      · subst hsd; exact hDi hd hv hdv hs.2.1.symm
      · exact hs.1 (Set.mem_insert_of_mem _ ⟨hsD, hsd⟩)
    refine ⟨⟨hs_not_D, hs.2.1, ?_⟩, hs_ne_q⟩
    intro w hwD hwv hws
    by_cases hwd : w = d
    · rw [hwd] at hws
      exact no_c5 hg hs.2.1 hws.symm htE.2.1 hqt.symm hq.2.1.symm (by
        have h1 : v ≠ s := fun h => hs_not_D (h ▸ hv)
        have h2 : v ≠ d := hdv.symm
        have h3 : v ≠ t := fun h => htE.1 (h ▸ hv)
        have h4 : v ≠ q := fun h => hq.1 (h ▸ hv)
        have h5 : s ≠ d := fun h => hs_not_D (h ▸ hd)
        have h6 : s ≠ t := fun h => htE.2.2 v hv hdv.symm (h ▸ hs.2.1)
        have h7 : s ≠ q := hs_ne_q
        have h8 : d ≠ t := fun h => htE.1 (h ▸ hd)
        have h9 : d ≠ q := fun h => hq.1 (h ▸ hd)
        have h10 : t ≠ q := hqt.ne.symm
        simp [List.nodup_cons, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
    · exact hs.2.2 w (Set.mem_insert_of_mem _ ⟨hwD, hwd⟩) hwv hws
  · rintro ⟨hs, hsq⟩
    have hs_ne_t : s ≠ t := fun h => htE.2.2 v hv hdv.symm (h ▸ hs.2.1)
    refine ⟨?_, hs.2.1, ?_⟩
    · rintro (rfl | ⟨hsD, _⟩)
      · exact hs_ne_t rfl
      · exact hs.1 hsD
    · intro w hwD' hwv hws
      rcases hwD' with rfl | ⟨hwD, _⟩
      · exact no_c4 hg hs.2.1 hws.symm hqt.symm hq.2.1.symm
          (fun h => htE.1 (h ▸ hv)) hsq
      · exact hs.2.2 w hwD hwv hws

private lemma exists_dom_set [Fintype V] (hwvc : IsWellVeCovered G) (hg : (8 : ℕ∞) ≤ G.egirth)
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∃ D : Set V, G.IsIndepSet D ∧ Minimal (IsVeDominating G) D ∧ undomSet G D = ∅ := by
  classical
  -- Step 2a: no (D, v) with IsDomMax G D, v ∈ D, (frontNbhd G D v).ncard = 1
  have hno_one : ∀ (D : Set V) (v : V), IsDomMax G D → v ∈ D → (frontNbhd G D v).ncard ≠ 1 := by
    by_contra h
    push Not at h
    let F : Finset ℕ := (Finset.univ.filter (fun p : Finset V × V =>
      IsDomMax G (p.1 : Set V) ∧ p.2 ∈ (p.1 : Set V) ∧ (frontNbhd G (p.1 : Set V) p.2).ncard = 1)).image
      (fun p => (privNbhd G (p.1 : Set V) p.2).ncard)
    have hFne : F.Nonempty := by
      obtain ⟨D, v, hD, hv, hc⟩ := h
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (D.toFinset, v), ?_⟩)⟩
      rw [Set.coe_toFinset]
      exact ⟨hD, hv, hc⟩
    obtain ⟨m, hmF, hmmin⟩ := Finset.exists_min_image F id hFne
    obtain ⟨⟨Df, v⟩, hmem, hm_eq⟩ := Finset.mem_image.mp hmF
    obtain ⟨hD, hv, hA1⟩ := (Finset.mem_filter.mp hmem).2
    dsimp only at hD hv hA1
    set D : Set V := (Df : Set V)
    obtain ⟨p, hAp⟩ := Set.ncard_eq_one.mp hA1
    have hpA : p ∈ frontNbhd G D v := by rw [hAp]; rfl
    have hpE : p ∈ privNbhd G D v := hpA.1
    obtain ⟨z, hzZ, hpz⟩ := hpA.2
    -- |E_v| ≥ 2 by Step 1
    have hE_ge2 : 2 ≤ (privNbhd G D v).ncard := by
      by_contra hlt
      have hpos : 0 < (privNbhd G D v).ncard :=
        Set.ncard_pos (Set.toFinite _) |>.mpr ⟨p, hpE⟩
      have h1 : (privNbhd G D v).ncard = 1 := by omega
      obtain ⟨p', hp'⟩ := Set.ncard_eq_one.mp h1
      have hpp' : p = p' := by
        have : p ∈ ({p'} : Set V) := hp' ▸ hpE
        exact this
      subst hpp'
      exact (singleton_swap hwvc hD hv hp').2.2 z hzZ hpz
    -- There exists q ∈ E_v \ {p}
    have hq_ex : ∃ q ∈ privNbhd G D v, q ≠ p := by
      have : (privNbhd G D v \ {p}).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _), Set.ncard_sdiff_singleton_of_mem hpE]
        omega
      obtain ⟨q, hqE, hqp⟩ := this
      exact ⟨q, hqE, hqp⟩
    obtain ⟨q, hqE, hqp⟩ := hq_ex
    -- Claim: q has no neighbor t with E_d = {t} for d ∈ D \ {v}
    have hq_no_sing : ∀ d ∈ D, d ≠ v → ∀ t : V, privNbhd G D d = {t} → ¬ G.Adj q t := by
      intro d hdD hdv t hEd hqt
      have hsw := singleton_swap hwvc hD hdD hEd
      let D' : Set V := insert t (D \ {d})
      have hvD' : v ∈ D' := Set.mem_insert_of_mem _ ⟨hv, hdv.symm⟩
      have hE' : privNbhd G D' v = privNbhd G D v \ {q} :=
        privNbhd_after_singleton_swap hg hD.1 hv hdD hdv hEd hqE hqt
      have hZ' : undomSet G D' = undomSet G D := by
        show undomSet G (insert t (D \ {d})) = undomSet G D
        simp [undomSet, hsw.2.1]
      have hA' : frontNbhd G D' v = {p} := by
        ext s
        simp only [frontNbhd, Set.mem_ofPred_eq, hE', hZ', Set.mem_diff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨hsE, _⟩, hex⟩
          have : s ∈ frontNbhd G D v := ⟨hsE, hex⟩
          rwa [hAp] at this
        · rintro rfl
          exact ⟨⟨hpE, hqp.symm⟩, z, hzZ, hpz⟩
      have hcard_A' : (frontNbhd G D' v).ncard = 1 := by simp [hA']
      have hcard_E' : (privNbhd G D' v).ncard < m := by
        have hm2 : 2 ≤ m := by rw [← hm_eq]; exact hE_ge2
        rw [hE', Set.ncard_sdiff_singleton_of_mem hqE]
        change (privNbhd G D v).ncard - 1 < m
        have : (privNbhd G D v).ncard = m := hm_eq
        omega
      have hmem' : (privNbhd G D' v).ncard ∈ F := by
        refine Finset.mem_image.mpr ⟨(D'.toFinset, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only; rw [Set.coe_toFinset]; exact ⟨hsw.1, hvD', hcard_A'⟩
        · dsimp only; rw [Set.coe_toFinset]
      exact not_le_of_gt hcard_E' (hmmin _ hmem')
    -- Put D* = insert z (insert q (D \ {v}))
    let Ds : Set V := insert z (insert q (D \ {v}))
    have hz_not_D : z ∉ D := fun h => hzZ (mem_closedSet_iff.mpr ⟨z, h, by simp [closedNbhd]⟩)
    have hzv : z ≠ v := fun h => hz_not_D (h ▸ hv)
    have hzq : ¬ G.Adj z q := fun h =>
      no_c4 hg hpE.2.1 hpz h hqE.2.1.symm
        (fun h' => hz_not_D (h' ▸ hv)) hqp.symm
    have hDsi : G.IsIndepSet Ds := by
      intro a ha b hb hab hadj
      rcases ha with rfl | rfl | ⟨haD, hav⟩
      · rcases hb with rfl | rfl | ⟨hbD, _⟩
        · exact hab rfl
        · exact hzq hadj
        · exact hzZ (mem_closedSet_iff.mpr ⟨b, hbD, by simp [closedNbhd, hadj]⟩)
      · rcases hb with rfl | rfl | ⟨hbD, hbv⟩
        · exact hzq hadj.symm
        · exact hab rfl
        · exact hqE.2.2 b hbD hbv hadj.symm
      · rcases hb with rfl | rfl | ⟨hbD, _⟩
        · exact hzZ (mem_closedSet_iff.mpr ⟨a, haD, by simp [closedNbhd, hadj.symm]⟩)
        · exact hqE.2.2 a haD hav hadj
        · exact hD.1 haD hbD hab hadj
    have hDsv : IsVeDominating G Ds := by
      apply veDom_of_non_dom_indep
      intro a ha b hb _ hab
      have hsub : ∀ x, (∀ w ∈ Ds, w ∉ closedNbhd G x) → x ∈ undomSet G D ∨ (x ∈ privNbhd G D v ∧ x ≠ p ∧ x ≠ q) := by
        intro x hx
        by_cases hxZ : x ∈ undomSet G D
        · exact Or.inl hxZ
        · right
          rw [mem_undomSet_iff] at hxZ; push Not at hxZ
          obtain ⟨w, hwD, hwx⟩ := hxZ
          by_cases hwv : w = v
          · rw [hwv] at hwx
            rw [mem_closedNbhd_iff] at hwx
            rcases hwx with rfl | hadj
            · exact absurd (by rw [mem_closedNbhd_iff]; exact Or.inr hqE.2.1) (hx q (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
            · have hxp : x ≠ p := fun h => by
                rw [h] at hx; exact hx z (Set.mem_insert _ _) (by rw [mem_closedNbhd_iff]; exact Or.inr hpz)
              have hxq : x ≠ q := fun h => by
                rw [h] at hx; exact hx q (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by simp [closedNbhd])
              refine ⟨⟨fun hxD => hD.1 hv hxD hadj.ne.symm hadj.symm, hadj.symm, ?_⟩, hxp, hxq⟩
              intro d hdD hdv hdx
              exact hx d (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hdD, hdv⟩)) (by simp [closedNbhd, hdx.symm])
          · exact absurd hwx (hx w (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hwD, hwv⟩)))
      rcases hsub a ha with haZ | ⟨haE, hap, _⟩
      · rcases hsub b hb with hbZ | ⟨hbE, hbp, _⟩
        · exact undomSet_indep hD.2.1.1 haZ hbZ hab.ne hab
        · have hbA : b ∈ frontNbhd G D v := ⟨hbE, a, haZ, hab.symm⟩
          rw [hAp] at hbA; exact hbp hbA
      · rcases hsub b hb with hbZ | ⟨hbE, _, _⟩
        · have haA : a ∈ frontNbhd G D v := ⟨haE, b, hbZ, hab⟩
          rw [hAp] at haA; exact hap haA
        · exact privNbhd_indep hg haE hbE hab.ne hab
    have hDs_card : D.ncard < Ds.ncard := by
      have hz_not : z ∉ insert q (D \ {v}) := by
        rintro (rfl | ⟨hzD, _⟩)
        · exact hzZ (mem_closedSet_iff.mpr ⟨v, hv, by simp [closedNbhd, hqE.2.1.symm]⟩)
        · exact hz_not_D hzD
      have hq_not : q ∉ D \ {v} := fun h => hqE.1 h.1
      rw [Set.ncard_insert_of_notMem hz_not (Set.toFinite _),
          Set.ncard_insert_of_notMem hq_not (Set.toFinite _),
          Set.ncard_sdiff_singleton_of_mem hv]
      have hpos : 0 < D.ncard := Set.ncard_pos (Set.toFinite D) |>.mpr ⟨v, hv⟩
      omega
    obtain ⟨w, hwDs, hwred⟩ := wvc_exists_redundant_of_gt hwvc hD.1 hD.2.1 hDsi hDsv hDs_card
    have hz_priv : ¬ IsVeDominating G (Ds \ {z}) :=
      not_veDom_of_exists_priv ⟨p, z, hpz, veDom_of_mem_right (by simp [closedNbhd]), by
        intro y hy hyz hdom
        rcases hy with rfl | rfl | ⟨hyD, hyv⟩
        · exact hyz rfl
        · rcases hdom with h1 | h2
          · exact (mem_closedNbhd_iff.mp h1).elim hqp (fun h => privNbhd_indep hg hpE hqE hqp.symm h)
          · exact (mem_closedNbhd_iff.mp h2).elim (fun h => hzZ (h ▸ mem_closedSet_iff.mpr ⟨v, hv, by rw [mem_closedNbhd_iff]; exact Or.inr hqE.2.1.symm⟩)) (fun h => hzq h)
        · rcases hdom with h1 | h2
          · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hpE.1 (h ▸ hyD)) (fun h => hpE.2.2 y hyD hyv h.symm)
          · exact hzZ (mem_closedSet_iff.mpr ⟨y, hyD, h2⟩)⟩
    rcases hwDs with hw_z | hw_q | ⟨hwD, hwv⟩
    · subst hw_z; exact hz_priv hwred
    · subst hw_q
      exact not_veDom_of_exists_priv ⟨v, w, hqE.2.1,
        veDom_of_mem_right (by simp [closedNbhd]),
        by
          intro y hy hyq hdom
          rcases hy with rfl | rfl | ⟨hyD, hyv⟩
          · rcases hdom with h1 | h2
            · rw [mem_closedNbhd_iff] at h1
              rcases h1 with h1 | h1
              · exact hzv h1
              · exact hzZ (mem_closedSet_iff.mpr ⟨v, hv, by rw [mem_closedNbhd_iff]; exact Or.inr h1.symm⟩)
            · rw [mem_closedNbhd_iff] at h2
              rcases h2 with h2 | h2
              · exact hyq h2
              · exact hzq h2.symm
          · exact hyq rfl
          · rw [Set.mem_singleton_iff] at hyv
            rcases hdom with h1 | h2
            · rw [mem_closedNbhd_iff] at h1
              rcases h1 with h1 | h1
              · exact hyv h1
              · exact hD.1 hv hyD (Ne.symm hyv) h1
            · rw [mem_closedNbhd_iff] at h2
              rcases h2 with h2 | h2
              · exact hqE.1 (h2 ▸ hyD)
              · exact hqE.2.2 y hyD hyv h2.symm⟩ hwred
    · -- w ∈ D \ {v} keeps a private edge w u for some u ∈ privNbhd G D w
      rw [Set.mem_singleton_iff] at hwv
      have hcov : ∀ u ∈ privNbhd G D w, G.Adj u z ∨ G.Adj u q := by
        intro u huE
        by_contra hnu; push Not at hnu
        exact not_veDom_of_exists_priv ⟨w, u, huE.2.1,
          veDom_of_mem_left (by simp [closedNbhd]),
          by
            intro y hy hyw hdom
            rcases hy with rfl | rfl | ⟨hyD, _⟩
            · rcases hdom with h1 | h2
              · rw [mem_closedNbhd_iff] at h1
                rcases h1 with rfl | h1
                · exact hz_not_D hwD
                · exact hzZ (mem_closedSet_iff.mpr ⟨w, hwD, by simp [closedNbhd, h1.symm]⟩)
              · rw [mem_closedNbhd_iff] at h2
                rcases h2 with rfl | h2
                · exact hzZ (mem_closedSet_iff.mpr ⟨w, hwD, by simp [closedNbhd, huE.2.1.symm]⟩)
                · exact hnu.1 h2
            · rcases hdom with h1 | h2
              · rw [mem_closedNbhd_iff] at h1
                rcases h1 with rfl | h1
                · exact hqE.1 hwD
                · exact hqE.2.2 w hwD hwv h1
              · rw [mem_closedNbhd_iff] at h2
                rcases h2 with rfl | h2
                · exact huE.2.2 v hv (Ne.symm hwv) hqE.2.1
                · exact hnu.2 h2
            · rcases hdom with h1 | h2
              · rw [mem_closedNbhd_iff] at h1
                rcases h1 with rfl | h1
                · exact hyw rfl
                · exact hD.1 hwD hyD hyw.symm h1
              · rw [mem_closedNbhd_iff] at h2
                rcases h2 with rfl | h2
                · exact huE.1 hyD
                · exact huE.2.2 y hyD hyw h2.symm⟩ hwred
      have hno_two : ∀ x ∈ ({z, q} : Set V), ∀ u₁ ∈ privNbhd G D w, ∀ u₂ ∈ privNbhd G D w,
          G.Adj u₁ x → G.Adj u₂ x → u₁ = u₂ := by
        intro x _ u₁ hu₁ u₂ hu₂ h1 h2
        by_contra hne
        exact no_c4 hg hu₁.2.1 h1 h2.symm hu₂.2.1.symm
          (by
            intro hwx
            rcases ‹x ∈ ({z, q} : Set V)› with rfl | rfl
            · exact hz_not_D (hwx ▸ hwD)
            · exact hqE.1 (hwx ▸ hwD)) hne
      obtain ⟨t, htE⟩ := privNbhd_nonempty hD.1 hD.2.1 hwD
      have hE_ge2' : ∃ s ∈ privNbhd G D w, s ≠ t := by
        by_contra hsing; push Not at hsing
        have hEw : privNbhd G D w = {t} := Set.ext fun u =>
          ⟨fun hu => hsing u hu, fun hu => hu ▸ htE⟩
        rcases hcov t htE with htz | htq
        · exact (singleton_swap hwvc hD hwD hEw).2.2 z hzZ htz
        · exact hq_no_sing w hwD hwv t hEw htq.symm
      obtain ⟨s, hsE, hst⟩ := hE_ge2'
      have hcase : (G.Adj s z ∧ G.Adj t q) ∨ (G.Adj s q ∧ G.Adj t z) := by
        rcases hcov s hsE with hsz | hsq <;> rcases hcov t htE with htz | htq
        · exact absurd (hno_two z (by simp) s hsE t htE hsz htz) hst
        · exact Or.inl ⟨hsz, htq⟩
        · exact Or.inr ⟨hsq, htz⟩
        · exact absurd (hno_two q (by simp) s hsE t htE hsq htq) hst
      have kill7 : ∀ a b : V, a ∈ privNbhd G D w → b ∈ privNbhd G D w → a ≠ b →
          G.Adj a q → G.Adj b z → False := by
        intro a b ha hb hab haq hbz
        exact no_c7 hg hqE.2.1 haq.symm ha.2.1.symm hb.2.1 hbz hpz.symm hpE.2.1.symm (by
          have ha_not_D := ha.1; have hb_not_D := hb.1
          have hq_not_D := hqE.1; have hp_not_D := hpE.1
          have ha_ne_q : a ≠ q := haq.ne
          have hb_ne_z : b ≠ z := hbz.ne
          have ha_ne_z : a ≠ z := fun h => hzZ (mem_closedSet_iff.mpr ⟨w, hwD, by simp [closedNbhd, h ▸ ha.2.1.symm]⟩)
          have hb_ne_q : b ≠ q := fun h => hb.2.2 v hv (Ne.symm hwv) (h ▸ hqE.2.1)
          have ha_ne_p : a ≠ p := fun h => ha.2.2 v hv (Ne.symm hwv) (h ▸ hpE.2.1)
          have hb_ne_p : b ≠ p := fun h => hb.2.2 v hv (Ne.symm hwv) (h ▸ hpE.2.1)
          have hv_ne_z : v ≠ z := hzv.symm
          have hw_ne_z : w ≠ z := fun h => hz_not_D (h ▸ hwD)
          have hva : v ≠ a := fun h => ha_not_D (h ▸ hv)
          have hvb : v ≠ b := fun h => hb_not_D (h ▸ hv)
          have hvq : v ≠ q := fun h => hq_not_D (h ▸ hv)
          have hvp : v ≠ p := fun h => hp_not_D (h ▸ hv)
          have hwa : w ≠ a := fun h => ha_not_D (h ▸ hwD)
          have hwb : w ≠ b := fun h => hb_not_D (h ▸ hwD)
          have hwq : w ≠ q := fun h => hq_not_D (h ▸ hwD)
          have hwp : w ≠ p := fun h => hp_not_D (h ▸ hwD)
          have hqz : q ≠ z := fun h => hzZ (mem_closedSet_iff.mpr ⟨v, hv, by simp [closedNbhd, h ▸ hqE.2.1.symm]⟩)
          have hpz_ne : p ≠ z := fun h => hzZ (mem_closedSet_iff.mpr ⟨v, hv, by simp [closedNbhd, h ▸ hpE.2.1.symm]⟩)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
          exact ⟨⟨hvq, hva, Ne.symm hwv, hvb, hv_ne_z, hvp⟩,
                 ⟨ha_ne_q.symm, hwq.symm, hb_ne_q.symm, hqz, hqp⟩,
                 ⟨hwa.symm, hab, ha_ne_z, ha_ne_p⟩,
                 ⟨hwb, hw_ne_z, hwp⟩,
                 ⟨hb_ne_z, hb_ne_p⟩,
                 hpz_ne.symm⟩)
      rcases hcase with ⟨hsz, htq⟩ | ⟨hsq, htz⟩
      · exact kill7 t s htE hsE hst.symm htq hsz
      · exact kill7 s t hsE htE hst hsq htz
  -- Step 2b: no (D, v) with IsDomMax G D, v ∈ D, (frontNbhd G D v).Nonempty
  have hno_pos : ∀ (D : Set V) (v : V), IsDomMax G D → v ∈ D → frontNbhd G D v = ∅ := by
    by_contra h
    push Not at h
    let F : Finset ℕ := (Finset.univ.filter (fun p : Finset V × V =>
      IsDomMax G (p.1 : Set V) ∧ p.2 ∈ (p.1 : Set V) ∧ (frontNbhd G (p.1 : Set V) p.2).Nonempty)).image
      (fun p => (frontNbhd G (p.1 : Set V) p.2).ncard)
    have hFne : F.Nonempty := by
      obtain ⟨D, v, hD, hv, hne⟩ := h
      refine ⟨_, Finset.mem_image.mpr ⟨(D.toFinset, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩⟩
      dsimp only; rw [Set.coe_toFinset]
      exact ⟨hD, hv, hne⟩
    obtain ⟨k, hkF, hkmin⟩ := Finset.exists_min_image F id hFne
    obtain ⟨⟨Df, v⟩, hmem, hk_eq⟩ := Finset.mem_image.mp hkF
    obtain ⟨hD, hv, hAne⟩ := (Finset.mem_filter.mp hmem).2
    dsimp only at hD hv hAne
    set D : Set V := (Df : Set V)
    have hk_ge2 : 2 ≤ k := by
      have hk1 : k ≠ 1 := by rw [← hk_eq]; exact hno_one D v hD hv
      have hk0 : 0 < k := by rw [← hk_eq]; exact (Set.ncard_pos (Set.toFinite _)).mpr hAne
      omega
    obtain ⟨p₁, hp₁A⟩ := hAne
    let A' : Set V := frontNbhd G D v \ {p₁}
    have hA'_ne : A'.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), Set.ncard_sdiff_singleton_of_mem hp₁A, hk_eq]
      omega
    classical
    let zf : V → V := fun p =>
      if h : ∃ z ∈ undomSet G D, G.Adj p z then h.choose else p
    have hzf_Z : ∀ p ∈ A', zf p ∈ undomSet G D := fun p hp => by
      simp only [zf, dif_pos hp.1.2]; exact hp.1.2.choose_spec.1
    have hzf_adj : ∀ p ∈ A', G.Adj p (zf p) := fun p hp => by
      simp only [zf, dif_pos hp.1.2]; exact hp.1.2.choose_spec.2
    have hzf_inj : Set.InjOn zf A' := by
      intro a ha b hb hab
      by_contra hne
      exact no_c4 hg ha.1.1.2.1 (hzf_adj a ha) (hab ▸ hzf_adj b hb).symm hb.1.1.2.1.symm
        (fun hvz => (hzf_Z a ha) (mem_closedSet_iff.mpr ⟨v, hv, by simp [closedNbhd, hvz.symm]⟩)) hne
    have hzf_not_p₁ : ∀ p ∈ A', ¬ G.Adj p₁ (zf p) := by
      intro p hp hadj
      exact no_c4 hg hp₁A.1.2.1 hadj (hzf_adj p hp).symm hp.1.1.2.1.symm
        (fun hvz => (hzf_Z p hp) (mem_closedSet_iff.mpr ⟨v, hv, by simp [closedNbhd, hvz.symm]⟩)) (Ne.symm hp.2)
    have hzf_not_other : ∀ a ∈ A', ∀ b ∈ A', a ≠ b → ¬ G.Adj a (zf b) := by
      intro a ha b hb hab hadj
      exact no_c4 hg ha.1.1.2.1 hadj (hzf_adj b hb).symm hb.1.1.2.1.symm
        (fun hvz => (hzf_Z b hb) (mem_closedSet_iff.mpr ⟨v, hv, by simp [closedNbhd, hvz.symm]⟩)) hab
    let X : Set V := insert p₁ (zf '' A')
    let Ds : Set V := (D \ {v}) ∪ X
    have hX_indep : G.IsIndepSet X := by
      intro a ha b hb hab hadj
      rcases ha with rfl | ⟨pa, hpa, rfl⟩
      · rcases hb with rfl | ⟨pb, hpb, rfl⟩
        · exact hab rfl
        · exact hzf_not_p₁ pb hpb hadj
      · rcases hb with rfl | ⟨pb, hpb, rfl⟩
        · exact hzf_not_p₁ pa hpa hadj.symm
        · exact undomSet_indep hD.2.1.1 (hzf_Z pa hpa) (hzf_Z pb hpb) hab hadj
    have hDsi : G.IsIndepSet Ds := by
      intro a ha b hb hab hadj
      rcases ha with ⟨haD, hav⟩ | haX
      · rcases hb with ⟨hbD, _⟩ | hbX
        · exact hD.1 haD hbD hab hadj
        · rcases hbX with rfl | ⟨pb, hpb, rfl⟩
          · exact hp₁A.1.2.2 a haD hav hadj
          · exact (hzf_Z pb hpb) (mem_closedSet_iff.mpr ⟨a, haD, by simp [closedNbhd, hadj.symm]⟩)
      · rcases hb with ⟨hbD, hbv⟩ | hbX
        · rcases haX with rfl | ⟨pa, hpa, rfl⟩
          · exact hp₁A.1.2.2 b hbD hbv hadj.symm
          · exact (hzf_Z pa hpa) (mem_closedSet_iff.mpr ⟨b, hbD, by simp [closedNbhd, hadj]⟩)
        · exact hX_indep haX hbX hab hadj
    have hDsv : IsVeDominating G Ds := by
      apply veDom_of_non_dom_indep
      intro a ha b hb _ hab
      have hsub : ∀ x, (∀ w ∈ Ds, w ∉ closedNbhd G x) →
          x ∈ undomSet G D ∨ (x ∈ privNbhd G D v ∧ x ∉ frontNbhd G D v) := by
        intro x hx
        by_cases hxZ : x ∈ undomSet G D
        · exact Or.inl hxZ
        · right
          rw [mem_undomSet_iff] at hxZ; push Not at hxZ
          obtain ⟨w, hwD, hwx⟩ := hxZ
          by_cases hwv : w = v
          · rw [hwv] at hwx
            rw [mem_closedNbhd_iff] at hwx
            rcases hwx with hxv | hadj
            · exact absurd (by rw [← hxv]; simp [closedNbhd, hp₁A.1.2.1]) (hx p₁ (Or.inr (Set.mem_insert _ _)))
            · have hxE : x ∈ privNbhd G D v :=
                ⟨fun h => hD.1 hv h hadj.ne.symm hadj.symm, hadj.symm, fun d hdD hdv hdx =>
                  hx d (Or.inl ⟨hdD, hdv⟩) (by simp [closedNbhd, hdx.symm])⟩
              refine ⟨hxE, fun hxA => ?_⟩
              by_cases hxp : x = p₁
              · subst hxp; exact hx x (Or.inr (Set.mem_insert _ _)) (by simp [closedNbhd])
              · have hxA' : x ∈ A' := ⟨hxA, hxp⟩
                exact hx (zf x) (Or.inr (Set.mem_insert_of_mem _ ⟨x, hxA', rfl⟩))
                  (by simp [closedNbhd, hzf_adj x hxA'])
          · exact absurd hwx (hx w (Or.inl ⟨hwD, hwv⟩))
      rcases hsub a ha with haZ | ⟨haE, ha_nA⟩
      · rcases hsub b hb with hbZ | ⟨hbE, hb_nA⟩
        · exact undomSet_indep hD.2.1.1 haZ hbZ hab.ne hab
        · exact hb_nA ⟨hbE, a, haZ, hab.symm⟩
      · rcases hsub b hb with hbZ | ⟨hbE, _⟩
        · exact ha_nA ⟨haE, b, hbZ, hab⟩
        · exact privNbhd_indep hg haE hbE hab.ne hab
    have hX_card : X.ncard = k := by
      have hp₁_not : p₁ ∉ zf '' A' := by
        rintro ⟨pa, hpa, hEq⟩
        exact (hzf_Z pa hpa) (hEq ▸ mem_closedSet_iff.mpr ⟨v, hv, by simp [closedNbhd, hp₁A.1.2.1.symm]⟩)
      rw [Set.ncard_insert_of_notMem hp₁_not (Set.toFinite _),
          Set.ncard_image_of_injOn hzf_inj,
          Set.ncard_sdiff_singleton_of_mem hp₁A, hk_eq]
      omega
    have hdisj : Disjoint (D \ {v}) X := by
      rw [Set.disjoint_left]
      rintro a ⟨haD, _⟩ (rfl | ⟨pa, hpa, rfl⟩)
      · exact hp₁A.1.1 haD
      · exact (hzf_Z pa hpa) (mem_closedSet_iff.mpr ⟨zf pa, haD, by simp [closedNbhd]⟩)
    have hDs_card : D.ncard < Ds.ncard := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
          Set.ncard_sdiff_singleton_of_mem hv, hX_card]
      have hpos : 0 < D.ncard := Set.ncard_pos (Set.toFinite D) |>.mpr ⟨v, hv⟩
      omega
    obtain ⟨w, hwDs, hwred⟩ := wvc_exists_redundant_of_gt hwvc hD.1 hD.2.1 hDsi hDsv hDs_card
    rcases hwDs with ⟨hwD, hwv⟩ | hwX
    · -- w ∈ D \ {v}: some u ∈ privNbhd G D w has no neighbor in X
      rw [Set.mem_singleton_iff] at hwv
      have hcov : ∀ u ∈ privNbhd G D w, ∃ x ∈ X, G.Adj u x := by
        intro u huE
        by_contra hnu; push Not at hnu
        exact not_veDom_of_exists_priv ⟨w, u, huE.2.1,
          veDom_of_mem_left (by simp [closedNbhd]),
          by
            intro y hy hyw hdom
            rcases hy with ⟨hyD, _⟩ | hyX
            · rcases hdom with h1 | h2
              · rw [mem_closedNbhd_iff] at h1
                exact h1.elim hyw (fun h1 => hD.1 hwD hyD hyw.symm h1)
              · rw [mem_closedNbhd_iff] at h2
                exact h2.elim (fun h2 => huE.1 (h2 ▸ hyD)) (fun h2 => huE.2.2 y hyD hyw h2.symm)
            · rcases hdom with h1 | h2
              · rw [mem_closedNbhd_iff] at h1
                rcases h1 with rfl | h1
                · rcases hyX with rfl | ⟨pa, hpa, rfl⟩
                  · exact hp₁A.1.1 hwD
                  · exact (hzf_Z pa hpa) (mem_closedSet_iff.mpr ⟨zf pa, hwD, by simp [closedNbhd]⟩)
                · rcases hyX with rfl | ⟨pa, hpa, rfl⟩
                  · exact hp₁A.1.2.2 w hwD hwv h1
                  · exact (hzf_Z pa hpa) (mem_closedSet_iff.mpr ⟨w, hwD, by simp [closedNbhd, h1.symm]⟩)
              · rw [mem_closedNbhd_iff] at h2
                rcases h2 with rfl | h2
                · rcases hyX with rfl | ⟨pa, hpa, rfl⟩
                  · exact huE.2.2 v hv (Ne.symm hwv) hp₁A.1.2.1
                  · exact (hzf_Z pa hpa) (mem_closedSet_iff.mpr ⟨w, hwD, by simp [closedNbhd, huE.2.1.symm]⟩)
                · exact hnu y hyX h2⟩ hwred
      have hno_two : ∀ x ∈ X, ∀ u₁ ∈ privNbhd G D w, ∀ u₂ ∈ privNbhd G D w,
          G.Adj u₁ x → G.Adj u₂ x → u₁ = u₂ := by
        intro x hxX u₁ hu₁ u₂ hu₂ h1 h2
        by_contra hne
        exact no_c4 hg hu₁.2.1 h1 h2.symm hu₂.2.1.symm
          (fun hwx => by
            rcases hxX with rfl | ⟨pa, hpa, rfl⟩
            · exact hp₁A.1.1 (hwx ▸ hwD)
            · exact (hzf_Z pa hpa) (mem_closedSet_iff.mpr ⟨w, hwD, by simp [closedNbhd, hwx]⟩)) hne
      obtain ⟨t, htE⟩ := privNbhd_nonempty hD.1 hD.2.1 hwD
      by_cases hsing : ∀ u ∈ privNbhd G D w, u = t
      · -- E_w = {t}
        have hEw : privNbhd G D w = {t} := Set.ext fun u => ⟨fun hu => hsing u hu, fun hu => hu ▸ htE⟩
        have hsw := singleton_swap hwvc hD hwD hEw
        obtain ⟨x, hxX, htx⟩ := hcov t htE
        rcases hxX with hxp₁ | ⟨pa, hpa, rfl⟩
        · rw [hxp₁] at htx
          let D' : Set V := insert t (D \ {w})
          have hvD' : v ∈ D' := Set.mem_insert_of_mem _ ⟨hv, Ne.symm hwv⟩
          have hE' : privNbhd G D' v = privNbhd G D v \ {p₁} :=
            privNbhd_after_singleton_swap hg hD.1 hv hwD hwv hEw hp₁A.1 htx.symm
          have hZ' : undomSet G D' = undomSet G D := by
            show undomSet G (insert t (D \ {w})) = undomSet G D
            simp [undomSet, hsw.2.1]
          have hA' : frontNbhd G D' v = A' := by
            ext s
            constructor
            · rintro ⟨hsE', hsZ'⟩
              rw [hE'] at hsE'; rw [hZ'] at hsZ'
              exact ⟨⟨hsE'.1, hsZ'⟩, hsE'.2⟩
            · rintro ⟨⟨hsE, hsZ⟩, hsp⟩
              exact ⟨hE' ▸ ⟨hsE, hsp⟩, hZ' ▸ hsZ⟩
          have hcard_lt : (frontNbhd G D' v).ncard < k := by
            rw [hA', Set.ncard_sdiff_singleton_of_mem hp₁A, hk_eq]; omega
          have hmem' : (frontNbhd G D' v).ncard ∈ F := by
            refine Finset.mem_image.mpr ⟨(D'.toFinset, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · dsimp only; rw [Set.coe_toFinset]; exact ⟨hsw.1, hvD', hA' ▸ hA'_ne⟩
            · dsimp only; rw [Set.coe_toFinset]
          exact not_le_of_gt hcard_lt (hkmin _ hmem')
        · exact hsw.2.2 (zf pa) (hzf_Z pa hpa) htx
      · -- |E_w| ≥ 2
        push Not at hsing
        obtain ⟨s, hsE, hst⟩ := hsing
        -- p₁ has no neighbor in E_w
        have hp₁_none : ∀ u ∈ privNbhd G D w, ¬ G.Adj u p₁ := by
          intro u huE hup₁
          have hother : ∃ u' ∈ privNbhd G D w, u' ≠ u := by
            by_cases htu : t = u
            · exact ⟨s, hsE, htu ▸ hst⟩
            · exact ⟨t, htE, htu⟩
          obtain ⟨u', hu'E, hu'u⟩ := hother
          obtain ⟨x, hxX, hu'x⟩ := hcov u' hu'E
          rcases hxX with hxp₁ | ⟨pa, hpa, rfl⟩
          · rw [hxp₁] at hu'x
            exact hu'u (hno_two p₁ (Set.mem_insert _ _) u' hu'E u huE hu'x hup₁)
          · exact no_c7 hg hp₁A.1.2.1 hup₁.symm huE.2.1.symm hu'E.2.1 hu'x (hzf_adj pa hpa).symm hpa.1.1.2.1.symm (by
              have hne_z : ∀ a ∈ privNbhd G D w, a ≠ zf pa := fun a ha h =>
                (hzf_Z pa hpa) (h ▸ mem_closedSet_iff.mpr ⟨w, hwD, by simp [closedNbhd, ha.2.1.symm]⟩)
              have hne_pa : ∀ a ∈ privNbhd G D w, a ≠ pa := fun a ha h =>
                ha.2.2 v hv (Ne.symm hwv) (h ▸ hpa.1.1.2.1)
              have hne_p₁ : ∀ a ∈ privNbhd G D w, a ≠ p₁ := fun a ha h =>
                ha.2.2 v hv (Ne.symm hwv) (h ▸ hp₁A.1.2.1)
              have hv_p₁ : v ≠ p₁ := fun h => hp₁A.1.1 (h ▸ hv)
              have hv_u : v ≠ u := fun h => huE.1 (h ▸ hv)
              have hv_u' : v ≠ u' := fun h => hu'E.1 (h ▸ hv)
              have hv_z : v ≠ zf pa := fun h => (hzf_Z pa hpa) (h ▸ mem_closedSet_iff.mpr ⟨v, hv, by simp [closedNbhd]⟩)
              have hv_pa : v ≠ pa := fun h => hpa.1.1.1 (h ▸ hv)
              have hw_p₁ : w ≠ p₁ := fun h => hp₁A.1.1 (h ▸ hwD)
              have hw_u : w ≠ u := fun h => huE.1 (h ▸ hwD)
              have hw_u' : w ≠ u' := fun h => hu'E.1 (h ▸ hwD)
              have hw_z : w ≠ zf pa := fun h => (hzf_Z pa hpa) (h ▸ mem_closedSet_iff.mpr ⟨w, hwD, by simp [closedNbhd]⟩)
              have hw_pa : w ≠ pa := fun h => hpa.1.1.1 (h ▸ hwD)
              have hp₁_z : p₁ ≠ zf pa := fun h => (hzf_Z pa hpa) (h ▸ mem_closedSet_iff.mpr ⟨v, hv, by simp [closedNbhd, hp₁A.1.2.1.symm]⟩)
              have hpa_z : pa ≠ zf pa := fun h => (hzf_Z pa hpa) (h ▸ mem_closedSet_iff.mpr ⟨v, hv, by simp [closedNbhd, hpa.1.1.2.1.symm]⟩)
              have hpap₁ : pa ≠ p₁ := hpa.2
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
              exact ⟨⟨hv_p₁, hv_u, Ne.symm hwv, hv_u', hv_z, hv_pa⟩,
                     ⟨(hne_p₁ u huE).symm, hw_p₁.symm, (hne_p₁ u' hu'E).symm, hp₁_z, hpap₁.symm⟩,
                     ⟨hw_u.symm, hu'u.symm, hne_z u huE, hne_pa u huE⟩,
                     ⟨hw_u', hw_z, hw_pa⟩,
                     ⟨hne_z u' hu'E, hne_pa u' hu'E⟩,
                     hpa_z.symm⟩)
        -- Hence every u ∈ E_w has a neighbor in zf '' A', and injectively!
        have hAw_eq : frontNbhd G D w = privNbhd G D w := by
          ext u
          refine ⟨fun h => h.1, fun huE => ?_⟩
          obtain ⟨x, hxX, hux⟩ := hcov u huE
          rcases hxX with rfl | ⟨pa, hpa, rfl⟩
          · exact absurd hux (hp₁_none u huE)
          · exact ⟨huE, zf pa, hzf_Z pa hpa, hux⟩
        have hAw_ne : (frontNbhd G D w).Nonempty := hAw_eq ▸ ⟨t, htE⟩
        have hAw_le : (frontNbhd G D w).ncard ≤ A'.ncard := by
          rw [hAw_eq]
          classical
          let φ : V → V := fun u =>
            if h : ∃ y ∈ zf '' A', G.Adj u y then h.choose else u
          have hφ_mem : ∀ u ∈ privNbhd G D w, φ u ∈ zf '' A' := by
            intro u huE
            have hex : ∃ y ∈ zf '' A', G.Adj u y := by
              obtain ⟨x, hxX, hux⟩ := hcov u huE
              rcases hxX with rfl | hy
              · exact absurd hux (hp₁_none u huE)
              · exact ⟨x, hy, hux⟩
            simp only [φ, dif_pos hex]; exact hex.choose_spec.1
          have hφ_adj : ∀ u ∈ privNbhd G D w, G.Adj u (φ u) := by
            intro u huE
            have hex : ∃ y ∈ zf '' A', G.Adj u y := by
              obtain ⟨x, hxX, hux⟩ := hcov u huE
              rcases hxX with rfl | hy
              · exact absurd hux (hp₁_none u huE)
              · exact ⟨x, hy, hux⟩
            simp only [φ, dif_pos hex]; exact hex.choose_spec.2
          have hφ_inj : Set.InjOn φ (privNbhd G D w) := by
            intro u₁ hu₁ u₂ hu₂ heq
            exact hno_two (φ u₁) (Set.mem_insert_of_mem _ (hφ_mem u₁ hu₁))
              u₁ hu₁ u₂ hu₂ (hφ_adj u₁ hu₁) (heq ▸ hφ_adj u₂ hu₂)
          calc (privNbhd G D w).ncard
              = (φ '' privNbhd G D w).ncard := (Set.ncard_image_of_injOn hφ_inj).symm
            _ ≤ (zf '' A').ncard := Set.ncard_le_ncard (Set.image_subset_iff.mpr hφ_mem) (Set.toFinite _)
            _ = A'.ncard := Set.ncard_image_of_injOn hzf_inj
        have hlt : (frontNbhd G D w).ncard < k := by
          have : A'.ncard = k - 1 := by
            rw [Set.ncard_sdiff_singleton_of_mem hp₁A, hk_eq]
          omega
        have hmem' : (frontNbhd G D w).ncard ∈ F := by
          refine Finset.mem_image.mpr ⟨(D.toFinset, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp only; rw [Set.coe_toFinset]; exact ⟨hD, hwD, hAw_ne⟩
          · dsimp only; rw [Set.coe_toFinset]
        exact not_le_of_gt hlt (hkmin _ hmem')
    · rcases hwX with rfl | ⟨pa, hpa, rfl⟩
      · -- p₁ has private edge v p₁
        exact not_veDom_of_exists_priv ⟨v, w, hp₁A.1.2.1,
          veDom_of_mem_right (by simp [closedNbhd]),
          by
            intro y hy hyp₁ hdom
            rcases hy with ⟨hyD, hyv⟩ | hyX
            · rw [Set.mem_singleton_iff] at hyv
              rcases hdom with h1 | h2
              · rw [mem_closedNbhd_iff] at h1
                exact h1.elim hyv (fun h1 => hD.1 hv hyD (Ne.symm hyv) h1)
              · rw [mem_closedNbhd_iff] at h2
                exact h2.elim (fun h2 => hp₁A.1.1 (h2 ▸ hyD)) (fun h2 => hp₁A.1.2.2 y hyD hyv h2.symm)
            · rcases hyX with hy_eq | ⟨pb, hpb, rfl⟩
              · exact hyp₁ hy_eq
              · rcases hdom with h1 | h2
                · rw [mem_closedNbhd_iff] at h1
                  exact (hzf_Z pb hpb) (mem_closedSet_iff.mpr ⟨v, hv, by
                    rw [mem_closedNbhd_iff]; exact h1.imp Eq.symm SimpleGraph.Adj.symm⟩)
                · rw [mem_closedNbhd_iff] at h2
                  exact h2.elim (fun h2 => (hzf_Z pb hpb) (h2 ▸ mem_closedSet_iff.mpr ⟨v, hv, by simp [closedNbhd, hp₁A.1.2.1.symm]⟩))
                    (fun h2 => hzf_not_p₁ pb hpb h2)⟩ hwred
      · -- zf pa has private edge pa (zf pa)
        exact not_veDom_of_exists_priv ⟨pa, zf pa, hzf_adj pa hpa,
          veDom_of_mem_right (by simp [closedNbhd]),
          by
            intro y hy hyz hdom
            rcases hy with ⟨hyD, hyv⟩ | hyX
            · rcases hdom with h1 | h2
              · rw [mem_closedNbhd_iff] at h1
                exact h1.elim (fun h1 => hpa.1.1.1 (h1 ▸ hyD)) (fun h1 => hpa.1.1.2.2 y hyD hyv h1.symm)
              · rw [mem_closedNbhd_iff] at h2
                exact (hzf_Z pa hpa) (mem_closedSet_iff.mpr ⟨y, hyD, h2⟩)
            · rcases hyX with rfl | ⟨pb, hpb, rfl⟩
              · rcases hdom with h1 | h2
                · rw [mem_closedNbhd_iff] at h1
                  exact h1.elim (Ne.symm hpa.2) (fun h1 => privNbhd_indep hg hp₁A.1 hpa.1.1 (Ne.symm hpa.2) h1.symm)
                · rw [mem_closedNbhd_iff] at h2
                  exact h2.elim hyz (fun h2 => hzf_not_p₁ pa hpa h2.symm)
              · by_cases hpab : pb = pa
                · subst hpab; exact hyz rfl
                · rcases hdom with h1 | h2
                  · rw [mem_closedNbhd_iff] at h1
                    exact h1.elim (fun h1 => (hzf_Z pb hpb) (h1 ▸ mem_closedSet_iff.mpr ⟨v, hv, by simp [closedNbhd, hpa.1.1.2.1.symm]⟩))
                      (fun h1 => hzf_not_other pa hpa pb hpb (Ne.symm hpab) h1)
                  · rw [mem_closedNbhd_iff] at h2
                    exact h2.elim (fun h2 => hyz h2)
                      (fun h2 => undomSet_indep hD.2.1.1 (hzf_Z pb hpb) (hzf_Z pa hpa)
                        (fun h => hpab (hzf_inj hpb hpa h)) h2.symm)⟩ hwred
  -- Step 3: force undomSet G D = ∅
  obtain ⟨D, hD⟩ := exists_domMax G
  refine ⟨D, hD.1, hD.2.1, ?_⟩
  by_contra hne
  obtain ⟨z, hzZ⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨q, hzq⟩ := hnoiso z
  have hq_not_Z : q ∉ undomSet G D := fun hqZ => undomSet_indep hD.2.1.1 hzZ hqZ hzq.ne hzq
  have hq_not_D : q ∉ D := fun hqD => hzZ (mem_closedSet_iff.mpr ⟨q, hqD, by simp [closedNbhd, hzq]⟩)
  let U : Set V := {d ∈ D | G.Adj d q}
  have hU_ne : U.Nonempty := by
    rw [mem_undomSet_iff] at hq_not_Z; push Not at hq_not_Z
    obtain ⟨d, hdD, hdq⟩ := hq_not_Z
    rw [mem_closedNbhd_iff] at hdq
    exact ⟨d, hdD, hdq.resolve_left (fun h => hq_not_D (h ▸ hdD)) |>.symm⟩
  have hU_ge2 : 2 ≤ U.ncard := by
    by_contra hlt
    obtain ⟨v, hvU⟩ := hU_ne
    have h1 : U.ncard = 1 := by
      have hpos := (Set.ncard_pos (Set.toFinite U)).mpr ⟨v, hvU⟩
      omega
    have hqA : q ∈ frontNbhd G D v := by
      refine ⟨⟨hq_not_D, hvU.2, ?_⟩, z, hzZ, hzq.symm⟩
      intro d hdD hdv hdq
      have hsub : U = {v} := by
        obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp h1
        have : v = u := by have := hu ▸ hvU; exact this
        rwa [this]
      have hdU : d ∈ U := ⟨hdD, hdq⟩
      rw [hsub] at hdU; exact hdv hdU
    rw [hno_pos D v hD hvU.1] at hqA; exact hqA
  let D'' : Set V := insert q (D \ U)
  have hD''i : G.IsIndepSet D'' := by
    intro a ha b hb hab hadj
    rcases ha with rfl | ⟨haD, haU⟩
    · rcases hb with rfl | ⟨hbD, hbU⟩
      · exact hab rfl
      · exact hbU ⟨hbD, hadj.symm⟩
    · rcases hb with rfl | ⟨hbD, hbU⟩
      · exact haU ⟨haD, hadj⟩
      · exact hD.1 haD hbD hab hadj
  have hD''v : IsVeDominating G D'' := by
    apply veDom_of_non_dom_indep
    intro a ha b hb _ hab
    have hclass : ∀ x, (∀ w ∈ D'', w ∉ closedNbhd G x) →
        x ∈ undomSet G D ∨ ∃ d ∈ U, x ∈ privNbhd G D d := by
      intro x hx
      by_cases hxZ : x ∈ undomSet G D
      · exact Or.inl hxZ
      · right
        rw [mem_undomSet_iff] at hxZ; push Not at hxZ
        obtain ⟨d, hdD, hdx⟩ := hxZ
        by_cases hdU : d ∈ U
        · refine ⟨d, hdU, ?_⟩
          rw [mem_closedNbhd_iff] at hdx
          rcases hdx with rfl | hadj
          · exact absurd (by simp [closedNbhd, hdU.2]) (hx q (Set.mem_insert _ _))
          · refine ⟨fun hxD => hD.1 hdD hxD hadj.ne.symm hadj.symm, hadj.symm, ?_⟩
            intro e heD hed hex
            by_cases heU : e ∈ U
            · have hxq : x ≠ q := fun h => hx q (Set.mem_insert _ _) (by simp [closedNbhd, h])
              exact no_c4 hg hdU.2 heU.2.symm hex hadj
                (Ne.symm hed) hxq.symm
            · exact hx e (Set.mem_insert_of_mem _ ⟨heD, heU⟩) (by simp [closedNbhd, hex.symm])
        · exact absurd hdx (hx d (Set.mem_insert_of_mem _ ⟨hdD, hdU⟩))
    rcases hclass a ha with haZ | ⟨da, hdaU, haE⟩
    · rcases hclass b hb with hbZ | ⟨db, hdbU, hbE⟩
      · exact undomSet_indep hD.2.1.1 haZ hbZ hab.ne hab
      · have : b ∈ frontNbhd G D db := ⟨hbE, a, haZ, hab.symm⟩
        rw [hno_pos D db hD hdbU.1] at this; exact this
    · rcases hclass b hb with hbZ | ⟨db, hdbU, hbE⟩
      · have : a ∈ frontNbhd G D da := ⟨haE, b, hbZ, hab⟩
        rw [hno_pos D da hD hdaU.1] at this; exact this
      · by_cases hdeq : da = db
        · subst hdeq; exact privNbhd_indep hg haE hbE hab.ne hab
        · exact no_c5 hg haE.2.1 hab hbE.2.1.symm hdbU.2 hdaU.2.symm (by
            have ha_not_D := haE.1; have hb_not_D := hbE.1
            have ha_ne_q : a ≠ q := fun h => haE.2.2 db hdbU.1 (Ne.symm hdeq) (h ▸ hdbU.2)
            have hb_ne_q : b ≠ q := fun h => hbE.2.2 da hdaU.1 hdeq (h ▸ hdaU.2)
            have h1 : da ≠ a := fun h => ha_not_D (h ▸ hdaU.1)
            have h2 : da ≠ b := fun h => hb_not_D (h ▸ hdaU.1)
            have h3 : da ≠ q := fun h => hq_not_D (h ▸ hdaU.1)
            have h4 : db ≠ a := fun h => ha_not_D (h ▸ hdbU.1)
            have h5 : db ≠ b := fun h => hb_not_D (h ▸ hdbU.1)
            have h6 : db ≠ q := fun h => hq_not_D (h ▸ hdbU.1)
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
            exact ⟨⟨h1, h2, hdeq, h3⟩, ⟨hab.ne, h4.symm, ha_ne_q⟩, ⟨h5.symm, hb_ne_q⟩, h6⟩)
  have hD''_lt : D''.ncard < D.ncard := by
    have hq_not : q ∉ D \ U := fun h => hq_not_D h.1
    have hUsub : U ⊆ D := fun _ h => h.1
    rw [Set.ncard_insert_of_notMem hq_not (Set.toFinite _),
        Set.ncard_diff hUsub (Set.toFinite _)]
    have hUle : U.ncard ≤ D.ncard := Set.ncard_le_ncard hUsub (Set.toFinite D)
    omega
  exact wvc_not_veDom_of_lt hwvc hD.1 hD.2.1 hD''i hD''_lt hD''v

/-! ### 4. Efficient dominating sets and neighborhood blocks -/

private def IsEffDom (G : SimpleGraph V) (D : Set V) : Prop :=
  G.IsIndepSet D ∧
    (∀ x : V, ∃ d ∈ D, d ∈ closedNbhd G x) ∧
    (∀ x : V, ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ∈ closedNbhd G x → d₂ ∈ closedNbhd G x → d₁ = d₂)

private lemma effDom_of_indep_dom [Fintype V] (hwvc : IsWellVeCovered G) (hg : (8 : ℕ∞) ≤ G.egirth)
    {D₀ D : Set V} (hD₀i : G.IsIndepSet D₀) (hD₀m : Minimal (IsVeDominating G) D₀)
    (hDi : G.IsIndepSet D) (hdom : ∀ x : V, ∃ d ∈ D, d ∈ closedNbhd G x)
    (hcard : D.ncard = D₀.ncard) : IsEffDom G D := by
  refine ⟨hDi, hdom, ?_⟩
  intro x d₁ hd₁ d₂ hd₂ h1 h2
  by_contra hne
  have hx_not_D : x ∉ D := fun hxD => by
    rw [mem_closedNbhd_iff] at h1 h2
    rcases h1 with rfl | h1
    · rcases h2 with rfl | h2
      · exact hne rfl
      · exact hDi hd₁ hd₂ hne h2
    · exact hDi hxD hd₁ (by intro h; subst h; exact G.loopless.irrefl _ h1) h1
  have h1' : G.Adj d₁ x := (mem_closedNbhd_iff.mp h1).resolve_left (fun h => hx_not_D (h ▸ hd₁)) |>.symm
  have h2' : G.Adj d₂ x := (mem_closedNbhd_iff.mp h2).resolve_left (fun h => hx_not_D (h ▸ hd₂)) |>.symm
  let U : Set V := {d ∈ D | G.Adj d x}
  have hUsub : U ⊆ D := fun _ h => h.1
  have hU_ge2 : 2 ≤ U.ncard := by
    have : ({d₁, d₂} : Set V) ⊆ U := by
      rintro y (rfl | rfl)
      · exact ⟨hd₁, h1'⟩
      · exact ⟨hd₂, h2'⟩
    have := Set.ncard_le_ncard this (Set.toFinite U)
    rwa [Set.ncard_pair hne] at this
  let S : Set V := insert x (D \ U)
  have hSi : G.IsIndepSet S := by
    intro a ha b hb hab hadj
    rcases ha with rfl | ⟨haD, haU⟩
    · rcases hb with rfl | ⟨hbD, hbU⟩
      · exact hab rfl
      · exact hbU ⟨hbD, hadj.symm⟩
    · rcases hb with rfl | ⟨hbD, hbU⟩
      · exact haU ⟨haD, hadj⟩
      · exact hDi haD hbD hab hadj
  have hSv : IsVeDominating G S := by
    apply veDom_of_non_dom_indep
    intro a ha b hb _ hab
    have hcov : ∀ w, (∀ s ∈ S, s ∉ closedNbhd G w) → ∃ d ∈ U, G.Adj d w := by
      intro w hw
      obtain ⟨d, hdD, hdw⟩ := hdom w
      by_cases hdU : d ∈ U
      · refine ⟨d, hdU, ?_⟩
        rw [mem_closedNbhd_iff] at hdw
        exact hdw.resolve_left (fun h => hw x (Set.mem_insert _ _) (by simp [closedNbhd, h ▸ hdU.2])) |>.symm
      · exact absurd hdw (hw d (Set.mem_insert_of_mem _ ⟨hdD, hdU⟩))
    obtain ⟨da, hdaU, hda⟩ := hcov a ha
    obtain ⟨db, hdbU, hdb⟩ := hcov b hb
    by_cases hdeq : da = db
    · subst hdeq; exact no_c3 hg hda hab hdb.symm
    · have ha_not_D : a ∉ D := fun h => hDi hdaU.1 h hda.ne hda
      have hb_not_D : b ∉ D := fun h => hDi hdbU.1 h hdb.ne hdb
      have hax : a ≠ x := fun h => ha x (Set.mem_insert _ _) (by simp [closedNbhd, h])
      have hbx : b ≠ x := fun h => hb x (Set.mem_insert _ _) (by simp [closedNbhd, h])
      exact no_c5 hg hda hab hdb.symm hdbU.2 hdaU.2.symm (by
        have h1 : da ≠ a := fun h => ha_not_D (h ▸ hdaU.1)
        have h2 : da ≠ b := fun h => hb_not_D (h ▸ hdaU.1)
        have h3 : da ≠ x := fun h => hx_not_D (h ▸ hdaU.1)
        have h4 : db ≠ a := fun h => ha_not_D (h ▸ hdbU.1)
        have h5 : db ≠ b := fun h => hb_not_D (h ▸ hdbU.1)
        have h6 : db ≠ x := fun h => hx_not_D (h ▸ hdbU.1)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
        exact ⟨⟨h1, h2, hdeq, h3⟩, ⟨hab.ne, h4.symm, hax⟩, ⟨h5.symm, hbx⟩, h6⟩)
  have hS_lt : S.ncard < D₀.ncard := by
    rw [← hcard, Set.ncard_insert_of_notMem (fun h => hx_not_D h.1) (Set.toFinite _),
        Set.ncard_diff hUsub (Set.toFinite _)]
    have hUle : U.ncard ≤ D.ncard := Set.ncard_le_ncard hUsub (Set.toFinite D)
    omega
  exact wvc_not_veDom_of_lt hwvc hD₀i hD₀m hSi hS_lt hSv

private lemma effDom_veDom {D : Set V} (hD : IsEffDom G D) : IsVeDominating G D := by
  intro a _ _
  obtain ⟨d, hdD, hda⟩ := hD.2.1 a
  exact ⟨d, hdD, Or.inl hda⟩

private lemma effDom_min {D : Set V} (hD : IsEffDom G D) (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    Minimal (IsVeDominating G) D := by
  refine ⟨effDom_veDom hD, ?_⟩
  intro T hTv hTD d hdD
  obtain ⟨w, hdw⟩ := hnoiso d
  obtain ⟨d', hd'T, hdom⟩ := hTv d w hdw
  have hd'D : d' ∈ D := hTD hd'T
  have heq : d' = d := by
    rcases hdom with h1 | h2
    · exact hD.2.2 d d' hd'D d hdD h1 (by simp [closedNbhd])
    · exact hD.2.2 w d' hd'D d hdD h2 (by simp [closedNbhd, hdw.symm])
  exact heq ▸ hd'T

private lemma exists_effDom [Fintype V] (hwvc : IsWellVeCovered G) (hg : (8 : ℕ∞) ≤ G.egirth)
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∃ D : Set V, IsEffDom G D := by
  obtain ⟨D, hDi, hDm, hZ⟩ := exists_dom_set hwvc hg hnoiso
  have hdom : ∀ x : V, ∃ d ∈ D, d ∈ closedNbhd G x := by
    intro x
    have : x ∈ closedSet G D := by
      by_contra h
      have : x ∈ undomSet G D := h
      rw [hZ] at this; exact this
    exact mem_closedSet_iff.mp this
  exact ⟨D, effDom_of_indep_dom hwvc hg hDi hDm hDi hdom rfl⟩

private lemma effDom_center_of {D : Set V} (hD : IsEffDom G D) {x : V} (hx : x ∉ D) :
    ∃ d ∈ D, G.Adj d x ∧ ∀ d' ∈ D, G.Adj d' x → d' = d := by
  obtain ⟨d, hdD, hdx⟩ := hD.2.1 x
  rw [mem_closedNbhd_iff] at hdx
  have hadj : G.Adj d x := (hdx.resolve_left (fun h => hx (h ▸ hdD))).symm
  refine ⟨d, hdD, hadj, ?_⟩
  intro d' hd'D hd'x
  exact hD.2.2 x d' hd'D d hdD (by simp [closedNbhd, hd'x.symm]) (by simp [closedNbhd, hadj.symm])

private lemma effDom_not_mem_of_adj {D : Set V} (hD : IsEffDom G D) {d x : V}
    (hd : d ∈ D) (hdx : G.Adj d x) : x ∉ D :=
  fun hx => hD.1 hd hx hdx.ne hdx

private lemma effDom_uniq_adj {D : Set V} (hD : IsEffDom G D) {d d' x : V}
    (hd : d ∈ D) (hd' : d' ∈ D) (hdx : G.Adj d x) (hd'x : G.Adj d' x) : d = d' :=
  hD.2.2 x d hd d' hd' (by simp [closedNbhd, hdx.symm]) (by simp [closedNbhd, hd'x.symm])

private lemma block_indep (hg : (8 : ℕ∞) ≤ G.egirth) {h a b : V}
    (ha : G.Adj h a) (hb : G.Adj h b) : ¬ G.Adj a b :=
  fun hab => no_c3 hg ha hab hb.symm

private lemma block_unique_edge' (hg : (8 : ℕ∞) ≤ G.egirth) {D : Set V} (hD : IsEffDom G D)
    {h₁ h₂ a₁ b₁ a₂ b₂ : V}
    (hh₁ : h₁ ∈ D) (hh₂ : h₂ ∈ D) (hne : h₁ ≠ h₂)
    (ha₁ : G.Adj h₁ a₁) (hb₁ : G.Adj h₂ b₁) (ha₂ : G.Adj h₁ a₂) (hb₂ : G.Adj h₂ b₂)
    (e₁ : G.Adj a₁ b₁) (e₂ : G.Adj a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha1D := effDom_not_mem_of_adj hD hh₁ ha₁
  have ha2D := effDom_not_mem_of_adj hD hh₁ ha₂
  have hb1D := effDom_not_mem_of_adj hD hh₂ hb₁
  have hb2D := effDom_not_mem_of_adj hD hh₂ hb₂
  have hdisj : ∀ a b : V, G.Adj h₁ a → G.Adj h₂ b → a ≠ b :=
    fun a b ha hb heq => hne (effDom_uniq_adj hD hh₁ hh₂ ha (heq ▸ hb))
  by_cases ha : a₁ = a₂
  · refine ⟨ha, ?_⟩
    by_contra hb
    subst ha
    exact no_c4 hg e₁ hb₁.symm hb₂ e₂.symm (fun h => ha1D (h ▸ hh₂)) hb
  · by_cases hb : b₁ = b₂
    · subst hb
      exact False.elim (no_c4 hg ha₁ e₁ e₂.symm ha₂.symm (fun h => hb1D (h ▸ hh₁)) ha)
    · exact False.elim (no_c6 hg ha₁ e₁ hb₁.symm hb₂ e₂.symm ha₂.symm (by
        have hh1b1 : h₁ ≠ b₁ := fun h => hb1D (h ▸ hh₁)
        have hh1b2 : h₁ ≠ b₂ := fun h => hb2D (h ▸ hh₁)
        have hh2a1 : h₂ ≠ a₁ := fun h => ha1D (h ▸ hh₂)
        have hh2a2 : h₂ ≠ a₂ := fun h => ha2D (h ▸ hh₂)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
        exact ⟨⟨ha₁.ne, hh1b1, hne, hh1b2, ha₂.ne⟩,
               ⟨hdisj a₁ b₁ ha₁ hb₁, hh2a1.symm, hdisj a₁ b₂ ha₁ hb₂, ha⟩,
               ⟨hb₁.ne.symm, hb, (hdisj a₂ b₁ ha₂ hb₁).symm⟩,
               ⟨hb₂.ne, hh2a2⟩,
               (hdisj a₂ b₂ ha₂ hb₂).symm⟩))

private lemma effDom_card_eq_sum_deg [Fintype V] [DecidableRel G.Adj]
    {D : Set V} (hD : IsEffDom G D) :
    ∑ h ∈ D.toFinset, (G.degree h + 1) = Fintype.card V := by
  classical
  have hpart : (Finset.univ : Finset V) = D.toFinset.biUnion (fun h => insert h (G.neighborFinset h)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, Set.mem_toFinset, Finset.mem_insert,
               SimpleGraph.mem_neighborFinset, true_iff]
    obtain ⟨d, hdD, hdx⟩ := hD.2.1 x
    rw [mem_closedNbhd_iff] at hdx
    exact ⟨d, hdD, hdx.imp Eq.symm SimpleGraph.Adj.symm⟩
  have hdisj : (D.toFinset : Set V).PairwiseDisjoint (fun h => insert h (G.neighborFinset h)) := by
    intro h₁ hh₁ h₂ hh₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hx1 hx2
    have h1 : h₁ ∈ closedNbhd G x := by
      rw [mem_closedNbhd_iff]; exact hx1.imp Eq.symm SimpleGraph.Adj.symm
    have h2 : h₂ ∈ closedNbhd G x := by
      rw [mem_closedNbhd_iff]; exact hx2.imp Eq.symm SimpleGraph.Adj.symm
    exact hne (hD.2.2 x h₁ (Set.mem_toFinset.mp hh₁) h₂ (Set.mem_toFinset.mp hh₂) h1 h2)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_univ, Finset.card_biUnion hdisj] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.card_insert_of_notMem (by simp [G.loopless.irrefl]), G.card_neighborFinset_eq_degree]

private lemma effDom_deg_sum_diff [Fintype V] [DecidableRel G.Adj]
    {D₁ D₂ : Set V} (hD₁ : IsEffDom G D₁) (hD₂ : IsEffDom G D₂) (hcard : D₁.ncard = D₂.ncard) :
    ∑ h ∈ (D₁ \ D₂).toFinset, G.degree h = ∑ h ∈ (D₂ \ D₁).toFinset, G.degree h := by
  classical
  have h1 := effDom_card_eq_sum_deg hD₁
  have h2 := effDom_card_eq_sum_deg hD₂
  have hfin : D₁.toFinset.card = D₂.toFinset.card := by
    simpa [Set.ncard_eq_toFinset_card'] using hcard
  have hsum1 : ∑ h ∈ D₁.toFinset, G.degree h = ∑ h ∈ D₂.toFinset, G.degree h := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1 h2
    omega
  have split1 : ∑ h ∈ D₁.toFinset, G.degree h =
      ∑ h ∈ (D₁ \ D₂).toFinset, G.degree h + ∑ h ∈ (D₁ ∩ D₂).toFinset, G.degree h := by
    rw [← Finset.sum_union (by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Set.mem_toFinset.mp hx1).2 (Set.mem_toFinset.mp hx2).2)]
    congr 1; ext x; simp; tauto
  have split2 : ∑ h ∈ D₂.toFinset, G.degree h =
      ∑ h ∈ (D₂ \ D₁).toFinset, G.degree h + ∑ h ∈ (D₁ ∩ D₂).toFinset, G.degree h := by
    rw [← Finset.sum_union (by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Set.mem_toFinset.mp hx1).2 (Set.mem_toFinset.mp hx2).1)]
    congr 1; ext x; simp; tauto
  omega

private lemma deg_eq_neighborSet_ncard [Fintype V] [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [Set.ncard_eq_toFinset_card', ← G.card_neighborFinset_eq_degree]
  congr 1

private lemma exists_other_nbr [Fintype V] [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree)
    (v a : V) : ∃ b : V, G.Adj v b ∧ b ≠ a := by
  have hdeg : 2 ≤ (G.neighborSet v).ncard := by
    rw [deg_eq_neighborSet_ncard]; exact hδ.trans (G.minDegree_le_degree v)
  have hne : (G.neighborSet v \ {a}).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]
    by_cases ha : a ∈ G.neighborSet v
    · rw [Set.ncard_sdiff_singleton_of_mem ha]; omega
    · rw [Set.diff_singleton_eq_self ha]; omega
  obtain ⟨b, hb, hba⟩ := hne
  exact ⟨b, hb, hba⟩

private lemma exists_third_nbr [Fintype V] [DecidableRel G.Adj]
    {v a b : V} (hd : 3 ≤ G.degree v) : ∃ c : V, G.Adj v c ∧ c ≠ a ∧ c ≠ b := by
  have hcard : 3 ≤ (G.neighborSet v).ncard := by rw [deg_eq_neighborSet_ncard]; exact hd
  have hle : ({a, b} : Set V).ncard ≤ 2 := by
    by_cases hab : a = b
    · subst hab; simp
    · rw [Set.ncard_pair hab]
  have hne : (G.neighborSet v \ {a, b}).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]
    have hsub := Set.ncard_diff_add_ncard_of_subset (Set.inter_subset_left (s := G.neighborSet v) (t := {a, b})) (Set.toFinite _)
    have hle2 : (G.neighborSet v ∩ {a, b}).ncard ≤ 2 :=
      (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans hle
    have hdiff_eq : G.neighborSet v \ (G.neighborSet v ∩ {a, b}) = G.neighborSet v \ {a, b} := by
      ext x; simp
    rw [hdiff_eq] at hsub
    omega
  obtain ⟨c, hc, hcab⟩ := hne
  exact ⟨c, hc, fun h => hcab (Or.inl h), fun h => hcab (Or.inr h)⟩

private lemma eq_of_deg_two [Fintype V] [DecidableRel G.Adj]
    {v a b c : V} (hd : G.degree v = 2) (ha : G.Adj v a) (hb : G.Adj v b)
    (hab : a ≠ b) (hc : G.Adj v c) : c = a ∨ c = b := by
  by_contra h; push Not at h
  have hsub : ({a, b, c} : Set V) ⊆ G.neighborSet v := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have h3 : ({a, b, c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, h.1.symm]),
        Set.ncard_pair h.2.symm]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [h3, deg_eq_neighborSet_ncard, hd] at hle
  omega

/-! ### 5. Lemma 3.8: every efficient dominating set contains a degree-2 vertex -/

private lemma exists_deg_two_in_effDom [Fintype V] [DecidableRel G.Adj]
    (hwvc : IsWellVeCovered G) (hg : (8 : ℕ∞) ≤ G.egirth) (hδ : 2 ≤ G.minDegree)
    {D : Set V} (hD : IsEffDom G D) (hDne : D.Nonempty) :
    ∃ r ∈ D, G.degree r = 2 := by
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v =>
    let ⟨b, hb, _⟩ := exists_other_nbr hδ v v; ⟨b, hb⟩
  have hDm : Minimal (IsVeDominating G) D := effDom_min hD hnoiso
  by_contra h
  push Not at h
  have hdeg3 : ∀ d ∈ D, 3 ≤ G.degree d := fun d hd => by
    have h2 : 2 ≤ G.degree d := hδ.trans (G.minDegree_le_degree d)
    have hne := h d hd; omega
  obtain ⟨d, hdD⟩ := hDne
  obtain ⟨a, hda, _⟩ := exists_other_nbr hδ d d
  obtain ⟨b, hdb, hba⟩ := exists_other_nbr hδ d a
  obtain ⟨x, hax, hxd⟩ := exists_other_nbr hδ a d
  obtain ⟨y, hby, hyd⟩ := exists_other_nbr hδ b d
  have hx_not_D' : x ∉ D := fun hxD => by
    have : d = x := effDom_uniq_adj hD hdD hxD hda hax.symm
    exact hxd this.symm
  have hy_not_D' : y ∉ D := fun hyD => by
    have : d = y := effDom_uniq_adj hD hdD hyD hdb hby.symm
    exact hyd this.symm
  obtain ⟨e, heD, hex, _⟩ := effDom_center_of hD hx_not_D'
  obtain ⟨f, hfD, hfy, _⟩ := effDom_center_of hD hy_not_D'
  have hed : e ≠ d := fun he => by
    subst he; exact no_c3 hg hda hax hex.symm
  have hfd : f ≠ d := fun hf => by
    subst hf; exact no_c3 hg hdb hby hfy.symm
  have hef : e ≠ f := fun he => by
    subst he
    have := block_unique_edge' hg hD hdD heD hed.symm hda hex hdb hfy hax hby
    exact hba this.1.symm
  -- Choose z ∈ N(e) \ {x}, w ∈ N(f) \ {y} with ¬ G.Adj z w and covering any C_e-C_f edge
  have hzw_ex : ∃ z w : V, G.Adj e z ∧ z ≠ x ∧ G.Adj f w ∧ w ≠ y ∧ ¬ G.Adj z w ∧
      (∀ z₀ w₀ : V, G.Adj e z₀ → G.Adj f w₀ → G.Adj z₀ w₀ → z₀ = z ∨ w₀ = w) := by
    by_cases hce : ∃ z₀ w₀ : V, G.Adj e z₀ ∧ G.Adj f w₀ ∧ G.Adj z₀ w₀
    · obtain ⟨z₀, w₀, hez₀, hfw₀, hz₀w₀⟩ := hce
      have hz₀_ne_x : z₀ ≠ x := fun h => by
        subst h
        have haD := effDom_not_mem_of_adj hD hdD hda
        have hxD := effDom_not_mem_of_adj hD heD hex
        have hw0D := effDom_not_mem_of_adj hD hfD hfw₀
        have hyD := effDom_not_mem_of_adj hD hfD hfy
        have hbD := effDom_not_mem_of_adj hD hdD hdb
        by_cases hw₀y : w₀ = y
        · subst hw₀y
          have hdz0 : d ≠ z₀ := fun h => hxD (h ▸ hdD)
          have hdw0 : d ≠ w₀ := fun h => hyD (h ▸ hdD)
          have haw0 : a ≠ w₀ := fun h => hfd (effDom_uniq_adj hD hfD hdD hfw₀ (h ▸ hda))
          have hz0b : z₀ ≠ b := fun h => hed (effDom_uniq_adj hD heD hdD hex (h ▸ hdb))
          exact no_c5 hg hda hax hz₀w₀ hby.symm hdb.symm (by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
            exact ⟨⟨hda.ne, hdz0, hdw0, hdb.ne⟩, ⟨hax.ne, haw0, hba.symm⟩, ⟨hz₀w₀.ne, hz0b⟩, hby.ne.symm⟩)
        · exact no_c7 hg hda hax hz₀w₀ hfw₀.symm hfy hby.symm hdb.symm (by
            have haxf : a ≠ w₀ := fun h => hfd (effDom_uniq_adj hD hfD hdD hfw₀ (h ▸ hda))
            have hxf : z₀ ≠ w₀ := hz₀w₀.ne
            have hxy : z₀ ≠ y := fun h => hef (effDom_uniq_adj hD heD hfD hex (h ▸ hfy))
            have hxb : z₀ ≠ b := fun h => hed (effDom_uniq_adj hD heD hdD hex (h ▸ hdb))
            have hay : a ≠ y := fun h => hfd (effDom_uniq_adj hD hfD hdD hfy (h ▸ hda))
            have hwb : w₀ ≠ b := fun h => hfd (effDom_uniq_adj hD hfD hdD hfw₀ (h ▸ hdb))
            have hdz0 : d ≠ z₀ := fun h => hxD (h ▸ hdD)
            have hdw0 : d ≠ w₀ := fun h => hw0D (h ▸ hdD)
            have hdy : d ≠ y := fun h => hyD (h ▸ hdD)
            have hfa : f ≠ a := fun h => haD (h ▸ hfD)
            have hfz0 : f ≠ z₀ := fun h => hxD (h ▸ hfD)
            have hfb : f ≠ b := fun h => hbD (h ▸ hfD)
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
            exact ⟨⟨hda.ne, hdz0, hdw0, hfd.symm, hdy, hdb.ne⟩,
                   ⟨hax.ne, haxf, hfa.symm, hay, hba.symm⟩,
                   ⟨hxf, hfz0.symm, hxy, hxb⟩,
                   ⟨hfw₀.ne.symm, hw₀y, hwb⟩,
                   ⟨hfy.ne, hfb⟩,
                   hby.ne.symm⟩)
      obtain ⟨w, hfw, hwy, hww₀⟩ := exists_third_nbr (hdeg3 f hfD) (a := y) (b := w₀)
      refine ⟨z₀, w, hez₀, hz₀_ne_x, hfw, hwy, ?_, ?_⟩
      · intro hzw
        have := block_unique_edge' hg hD heD hfD hef hez₀ hfw₀ hez₀ hfw hz₀w₀ hzw
        exact hww₀ this.2.symm
      · intro z' w' hez' hfw' hz'w'
        have := block_unique_edge' hg hD heD hfD hef hez' hfw' hez₀ hfw₀ hz'w' hz₀w₀
        exact Or.inl this.1
    · push Not at hce
      obtain ⟨z, hez, hzx⟩ := exists_other_nbr hδ e x
      obtain ⟨w, hfw, hwy⟩ := exists_other_nbr hδ f y
      exact ⟨z, w, hez, hzx, hfw, hwy, hce z w hez hfw, fun z₀ w₀ hez₀ hfw₀ hz₀w₀ => absurd hz₀w₀ (hce z₀ w₀ hez₀ hfw₀)⟩
  obtain ⟨z, w, hez, hzx, hfw, hwy, hzw, hce_cov⟩ := hzw_ex
  let T : Set V := {a, b, z, w}
  let U : Set V := {d, e, f}
  let S : Set V := (D \ U) ∪ T
  have ha_not_D := effDom_not_mem_of_adj hD hdD hda
  have hb_not_D := effDom_not_mem_of_adj hD hdD hdb
  have hz_not_D := effDom_not_mem_of_adj hD heD hez
  have hw_not_D := effDom_not_mem_of_adj hD hfD hfw
  have hdisj_b : ∀ {h₁ h₂ u₁ u₂ : V}, h₁ ∈ D → h₂ ∈ D → h₁ ≠ h₂ →
      G.Adj h₁ u₁ → G.Adj h₂ u₂ → u₁ ≠ u₂ :=
    fun hh₁ hh₂ hne hu₁ hu₂ heq => hne (effDom_uniq_adj hD hh₁ hh₂ hu₁ (heq ▸ hu₂))
  have haz : ¬ G.Adj a z := fun h =>
    hzx (block_unique_edge' hg hD hdD heD hed.symm hda hez hda hex h hax).2
  have hbw : ¬ G.Adj b w := fun h =>
    hwy (block_unique_edge' hg hD hdD hfD hfd.symm hdb hfw hdb hfy h hby).2
  have haw : ¬ G.Adj a w := fun h => by
    have := block_unique_edge' hg hD hdD hfD hfd.symm hda hfw hdb hfy h hby
    exact hba this.1.symm
  have hbz : ¬ G.Adj b z := fun h => by
    have := block_unique_edge' hg hD hdD heD hed.symm hdb hez hda hex h hax
    exact hba this.1
  have hT_indep : G.IsIndepSet T := by
    intro u hu v hv huv hadj
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    all_goals first
      | exact huv rfl
      | exact block_indep hg hda hdb hadj
      | exact block_indep hg hdb hda hadj
      | exact haz hadj | exact haz hadj.symm
      | exact haw hadj | exact haw hadj.symm
      | exact hbz hadj | exact hbz hadj.symm
      | exact hbw hadj | exact hbw hadj.symm
      | exact hzw hadj | exact hzw hadj.symm
  have hT_no_D : ∀ t ∈ T, ∀ h ∈ D \ U, ¬ G.Adj t h := by
    rintro t (rfl | rfl | rfl | rfl) h ⟨hhD, hhU⟩ hadj
    · exact hhU (Or.inl (effDom_uniq_adj hD hhD hdD hadj.symm hda))
    · exact hhU (Or.inl (effDom_uniq_adj hD hhD hdD hadj.symm hdb))
    · exact hhU (Or.inr (Or.inl (effDom_uniq_adj hD hhD heD hadj.symm hez)))
    · exact hhU (Or.inr (Or.inr (effDom_uniq_adj hD hhD hfD hadj.symm hfw)))
  have hSi : G.IsIndepSet S := by
    intro u hu v hv huv hadj
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact hD.1 hu.1 hv.1 huv hadj
    · exact hT_no_D v hv u hu hadj.symm
    · exact hT_no_D u hu v hv hadj
    · exact hT_indep hu hv huv hadj
  have hSv : IsVeDominating G S := by
    intro u v huv
    by_cases huc : ∃ h ∈ D \ U, h ∈ closedNbhd G u
    · obtain ⟨h, hh, hmem⟩ := huc; exact ⟨h, Or.inl hh, Or.inl hmem⟩
    by_cases hvc : ∃ h ∈ D \ U, h ∈ closedNbhd G v
    · obtain ⟨h, hh, hmem⟩ := hvc; exact ⟨h, Or.inl hh, Or.inr hmem⟩
    have hmemU : ∀ s, (¬ ∃ h ∈ D \ U, h ∈ closedNbhd G s) →
        s ∈ closedNbhd G d ∨ s ∈ closedNbhd G e ∨ s ∈ closedNbhd G f := by
      intro s hs
      obtain ⟨h, hhD, hhs⟩ := hD.2.1 s
      by_cases hhU : h ∈ U
      · rcases hhU with rfl | rfl | rfl
        · exact Or.inl (by rw [mem_closedNbhd_iff] at hhs ⊢; exact hhs.imp Eq.symm SimpleGraph.Adj.symm)
        · exact Or.inr (Or.inl (by rw [mem_closedNbhd_iff] at hhs ⊢; exact hhs.imp Eq.symm SimpleGraph.Adj.symm))
        · exact Or.inr (Or.inr (by rw [mem_closedNbhd_iff] at hhs ⊢; exact hhs.imp Eq.symm SimpleGraph.Adj.symm))
      · exact absurd ⟨h, ⟨hhD, hhU⟩, hhs⟩ hs
    have huU := hmemU u huc
    have hvU := hmemU v hvc
    have hcov_pair : ∀ s t : V, G.Adj s t →
        (s ∈ closedNbhd G d ∨ s ∈ closedNbhd G e ∨ s ∈ closedNbhd G f) →
        (t ∈ closedNbhd G d ∨ t ∈ closedNbhd G e ∨ t ∈ closedNbhd G f) →
        ∃ q ∈ T, VeDominates G q s t := by
      intro s t hst hs ht
      have hcd : ∀ {s' t'}, G.Adj s' t' → s' = d → ∃ q ∈ T, VeDominates G q s' t' := fun _ h =>
        ⟨a, Or.inl rfl, Or.inl (by simp [closedNbhd, h, hda])⟩
      have hce' : ∀ {s' t'}, G.Adj s' t' → s' = e → ∃ q ∈ T, VeDominates G q s' t' := fun _ h =>
        ⟨z, Or.inr (Or.inr (Or.inl rfl)), Or.inl (by simp [closedNbhd, h, hez])⟩
      have hcf' : ∀ {s' t'}, G.Adj s' t' → s' = f → ∃ q ∈ T, VeDominates G q s' t' := fun _ h =>
        ⟨w, Or.inr (Or.inr (Or.inr rfl)), Or.inl (by simp [closedNbhd, h, hfw])⟩
      rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht
      · rcases mem_closedNbhd_iff.mp hs with rfl | hds
        · exact hcd hst rfl
        · rcases mem_closedNbhd_iff.mp ht with rfl | hdt
          · exact let ⟨q, hq, hd⟩ := hcd hst.symm rfl; ⟨q, hq, veDom_symm.mp hd⟩
          · exact absurd hst (block_indep hg hds hdt)
      · rcases mem_closedNbhd_iff.mp hs with rfl | hds
        · exact hcd hst rfl
        · rcases mem_closedNbhd_iff.mp ht with rfl | het
          · exact let ⟨q, hq, hd⟩ := hce' hst.symm rfl; ⟨q, hq, veDom_symm.mp hd⟩
          · have heq := (block_unique_edge' hg hD hdD heD hed.symm hds het hda hex hst hax).1
            exact ⟨a, Or.inl rfl, Or.inl (by simp [closedNbhd, heq])⟩
      · rcases mem_closedNbhd_iff.mp hs with rfl | hds
        · exact hcd hst rfl
        · rcases mem_closedNbhd_iff.mp ht with rfl | hft
          · exact let ⟨q, hq, hd⟩ := hcf' hst.symm rfl; ⟨q, hq, veDom_symm.mp hd⟩
          · have heq := (block_unique_edge' hg hD hdD hfD hfd.symm hds hft hdb hfy hst hby).1
            exact ⟨b, Or.inr (Or.inl rfl), Or.inl (by simp [closedNbhd, heq])⟩
      · rcases mem_closedNbhd_iff.mp hs with rfl | hes
        · exact hce' hst rfl
        · rcases mem_closedNbhd_iff.mp ht with rfl | hdt
          · exact let ⟨q, hq, hd⟩ := hcd hst.symm rfl; ⟨q, hq, veDom_symm.mp hd⟩
          · have heq := (block_unique_edge' hg hD hdD heD hed.symm hdt hes hda hex hst.symm hax).1
            exact ⟨a, Or.inl rfl, Or.inr (by simp [closedNbhd, heq])⟩
      · rcases mem_closedNbhd_iff.mp hs with rfl | hes
        · exact hce' hst rfl
        · rcases mem_closedNbhd_iff.mp ht with rfl | het
          · exact let ⟨q, hq, hd⟩ := hce' hst.symm rfl; ⟨q, hq, veDom_symm.mp hd⟩
          · exact absurd hst (block_indep hg hes het)
      · rcases mem_closedNbhd_iff.mp hs with rfl | hes
        · exact hce' hst rfl
        · rcases mem_closedNbhd_iff.mp ht with rfl | hft
          · exact let ⟨q, hq, hd⟩ := hcf' hst.symm rfl; ⟨q, hq, veDom_symm.mp hd⟩
          · rcases hce_cov s t hes hft hst with rfl | rfl
            · exact ⟨s, Or.inr (Or.inr (Or.inl rfl)), Or.inl (by simp [closedNbhd])⟩
            · exact ⟨t, Or.inr (Or.inr (Or.inr rfl)), Or.inr (by simp [closedNbhd])⟩
      · rcases mem_closedNbhd_iff.mp hs with rfl | hfs
        · exact hcf' hst rfl
        · rcases mem_closedNbhd_iff.mp ht with rfl | hdt
          · exact let ⟨q, hq, hd⟩ := hcd hst.symm rfl; ⟨q, hq, veDom_symm.mp hd⟩
          · have heq := (block_unique_edge' hg hD hdD hfD hfd.symm hdt hfs hdb hfy hst.symm hby).1
            exact ⟨b, Or.inr (Or.inl rfl), Or.inr (by simp [closedNbhd, heq])⟩
      · rcases mem_closedNbhd_iff.mp hs with rfl | hfs
        · exact hcf' hst rfl
        · rcases mem_closedNbhd_iff.mp ht with rfl | het
          · exact let ⟨q, hq, hd⟩ := hce' hst.symm rfl; ⟨q, hq, veDom_symm.mp hd⟩
          · rcases hce_cov t s het hfs hst.symm with rfl | rfl
            · exact ⟨t, Or.inr (Or.inr (Or.inl rfl)), Or.inr (by simp [closedNbhd])⟩
            · exact ⟨s, Or.inr (Or.inr (Or.inr rfl)), Or.inl (by simp [closedNbhd])⟩
      · rcases mem_closedNbhd_iff.mp hs with rfl | hfs
        · exact hcf' hst rfl
        · rcases mem_closedNbhd_iff.mp ht with rfl | hft
          · exact let ⟨q, hq, hd⟩ := hcf' hst.symm rfl; ⟨q, hq, veDom_symm.mp hd⟩
          · exact absurd hst (block_indep hg hfs hft)
    obtain ⟨q, hqT, hdom⟩ := hcov_pair u v huv huU hvU
    exact ⟨q, Or.inr hqT, hdom⟩
  have hT_card : T.ncard = 4 := by
    have h1 := hdisj_b hdD heD hed.symm hda hez
    have h2 := hdisj_b hdD hfD hfd.symm hda hfw
    have h3 := hdisj_b hdD heD hed.symm hdb hez
    have h4 := hdisj_b hdD hfD hfd.symm hdb hfw
    have h5 := hdisj_b heD hfD hef hez hfw
    simp [T, hba.symm, h1, h2, h3, h4, h5]
  have hU_card : U.ncard = 3 := by simp [U, hed.symm, hfd.symm, hef]
  have hU_sub : U ⊆ D := by
    rintro q (rfl | rfl | rfl)
    · exact hdD
    · exact heD
    · exact hfD
  have hdisj_ST : Disjoint (D \ U) T := by
    rw [Set.disjoint_left]
    rintro q ⟨hqD, _⟩ (rfl | rfl | rfl | rfl)
    · exact ha_not_D hqD
    · exact hb_not_D hqD
    · exact hz_not_D hqD
    · exact hw_not_D hqD
  have hS_gt : D.ncard < S.ncard := by
    rw [Set.ncard_union_eq hdisj_ST (Set.toFinite _) (Set.toFinite _),
        Set.ncard_diff hU_sub (Set.toFinite _), hT_card, hU_card]
    have hUle : U.ncard ≤ D.ncard := Set.ncard_le_ncard hU_sub (Set.toFinite D)
    omega
  obtain ⟨r, hrS, hrred⟩ := wvc_exists_redundant_of_gt hwvc hD.1 hDm hSi hSv hS_gt
  rcases hrS with ⟨hrD, hrU⟩ | hrT
  · -- r ∈ D \ U keeps a private edge since |N(r)| ≥ 3 and ≤ 2 neighbors in N(r) hit T
    have hno_az : ¬ (∃ u u' : V, G.Adj r u ∧ G.Adj r u' ∧ G.Adj a u ∧ G.Adj z u') := by
      rintro ⟨u, u', hru, hru', hau, hzu'⟩
      have hre : r ≠ e := fun h => hrU (Or.inr (Or.inl h))
      have hrd : r ≠ d := fun h => hrU (Or.inl h)
      by_cases huu' : u = u'
      · subst huu'
        exact no_c5 hg hax hex.symm hez hzu' hau.symm (by
          have huD := effDom_not_mem_of_adj hD hrD hru
          have hea : e ≠ a := fun h => ha_not_D (h ▸ heD)
          have heu : e ≠ u := fun h => huD (h ▸ heD)
          have hxe : x ≠ e := hex.ne.symm
          have hez_ne : e ≠ z := hez.ne
          simp [List.nodup_cons, hzx.symm, hax.ne, hax.ne.symm, hxe, hxe.symm,
                hez_ne, hez_ne.symm, hau.ne, hau.ne.symm, hzu'.ne, hzu'.ne.symm,
                hdisj_b hdD heD hed.symm hda hex, (hdisj_b hdD heD hed.symm hda hex).symm,
                hdisj_b hdD heD hed.symm hda hez, (hdisj_b hdD heD hed.symm hda hez).symm,
                hdisj_b hdD hrD hrd.symm hda hru, (hdisj_b hdD hrD hrd.symm hda hru).symm,
                hdisj_b heD hrD hre.symm hex hru, (hdisj_b heD hrD hre.symm hex hru).symm,
                hdisj_b heD hrD hre.symm hez hru, (hdisj_b heD hrD hre.symm hez hru).symm,
                hea, hea.symm, heu, heu.symm])
      · exact no_c7 hg hax hex.symm hez hzu' hru'.symm hru hau.symm (by
          have huD := effDom_not_mem_of_adj hD hrD hru
          have hu'D := effDom_not_mem_of_adj hD hrD hru'
          have hea : e ≠ a := fun h => ha_not_D (h ▸ heD)
          have hra : r ≠ a := fun h => ha_not_D (h ▸ hrD)
          have hrx : r ≠ x := fun h => effDom_not_mem_of_adj hD heD hex (h ▸ hrD)
          have hrz : r ≠ z := fun h => hz_not_D (h ▸ hrD)
          have heu : e ≠ u := fun h => huD (h ▸ heD)
          have heu' : e ≠ u' := fun h => hu'D (h ▸ heD)
          have hru_ne : r ≠ u := fun h => huD (h ▸ hrD)
          have hru'_ne : r ≠ u' := fun h => hu'D (h ▸ hrD)
          have hxe : x ≠ e := hex.ne.symm
          have hez_ne : e ≠ z := hez.ne
          simp [List.nodup_cons, hzx.symm, hre, hre.symm, huu', Ne.symm huu', hxe, hxe.symm, hez_ne, hez_ne.symm,
                hdisj_b hdD heD hed.symm hda hex, (hdisj_b hdD heD hed.symm hda hex).symm,
                hdisj_b hdD heD hed.symm hda hez, (hdisj_b hdD heD hed.symm hda hez).symm,
                hdisj_b hdD hrD hrd.symm hda hru, (hdisj_b hdD hrD hrd.symm hda hru).symm,
                hdisj_b hdD hrD hrd.symm hda hru', (hdisj_b hdD hrD hrd.symm hda hru').symm,
                hdisj_b heD hrD hre.symm hex hru, (hdisj_b heD hrD hre.symm hex hru).symm,
                hdisj_b heD hrD hre.symm hex hru', (hdisj_b heD hrD hre.symm hex hru').symm,
                hdisj_b heD hrD hre.symm hez hru, (hdisj_b heD hrD hre.symm hez hru).symm,
                hdisj_b heD hrD hre.symm hez hru', (hdisj_b heD hrD hre.symm hez hru').symm,
                hea, hea.symm, hra, hra.symm, hrx, hrx.symm, hrz, hrz.symm,
                heu, heu.symm, heu', heu'.symm, hru_ne, hru_ne.symm, hru'_ne, hru'_ne.symm])
    have hno_bw : ¬ (∃ u u' : V, G.Adj r u ∧ G.Adj r u' ∧ G.Adj b u ∧ G.Adj w u') := by
      rintro ⟨u, u', hru, hru', hbu, hwu'⟩
      have hrf : r ≠ f := fun h => hrU (Or.inr (Or.inr h))
      have hrd : r ≠ d := fun h => hrU (Or.inl h)
      by_cases huu' : u = u'
      · subst huu'
        exact no_c5 hg hby hfy.symm hfw hwu' hbu.symm (by
          have huD := effDom_not_mem_of_adj hD hrD hru
          have hfb : f ≠ b := fun h => hb_not_D (h ▸ hfD)
          have hfu : f ≠ u := fun h => huD (h ▸ hfD)
          have hyf : y ≠ f := hfy.ne.symm
          have hfw_ne : f ≠ w := hfw.ne
          simp [List.nodup_cons, hwy.symm, hby.ne, hby.ne.symm, hyf, hyf.symm,
                hfw_ne, hfw_ne.symm, hbu.ne, hbu.ne.symm, hwu'.ne, hwu'.ne.symm,
                hdisj_b hdD hfD hfd.symm hdb hfy, (hdisj_b hdD hfD hfd.symm hdb hfy).symm,
                hdisj_b hdD hfD hfd.symm hdb hfw, (hdisj_b hdD hfD hfd.symm hdb hfw).symm,
                hdisj_b hdD hrD hrd.symm hdb hru, (hdisj_b hdD hrD hrd.symm hdb hru).symm,
                hdisj_b hfD hrD hrf.symm hfy hru, (hdisj_b hfD hrD hrf.symm hfy hru).symm,
                hdisj_b hfD hrD hrf.symm hfw hru, (hdisj_b hfD hrD hrf.symm hfw hru).symm,
                hfb, hfb.symm, hfu, hfu.symm])
      · exact no_c7 hg hby hfy.symm hfw hwu' hru'.symm hru hbu.symm (by
          have huD := effDom_not_mem_of_adj hD hrD hru
          have hu'D := effDom_not_mem_of_adj hD hrD hru'
          have hfb : f ≠ b := fun h => hb_not_D (h ▸ hfD)
          have hrb : r ≠ b := fun h => hb_not_D (h ▸ hrD)
          have hry : r ≠ y := fun h => effDom_not_mem_of_adj hD hfD hfy (h ▸ hrD)
          have hrw : r ≠ w := fun h => hw_not_D (h ▸ hrD)
          have hfu : f ≠ u := fun h => huD (h ▸ hfD)
          have hfu' : f ≠ u' := fun h => hu'D (h ▸ hfD)
          have hru_ne : r ≠ u := fun h => huD (h ▸ hrD)
          have hru'_ne : r ≠ u' := fun h => hu'D (h ▸ hrD)
          have hyf : y ≠ f := hfy.ne.symm
          have hfw_ne : f ≠ w := hfw.ne
          simp [List.nodup_cons, hwy.symm, hrf, hrf.symm, huu', Ne.symm huu', hyf, hyf.symm, hfw_ne, hfw_ne.symm,
                hdisj_b hdD hfD hfd.symm hdb hfy, (hdisj_b hdD hfD hfd.symm hdb hfy).symm,
                hdisj_b hdD hfD hfd.symm hdb hfw, (hdisj_b hdD hfD hfd.symm hdb hfw).symm,
                hdisj_b hdD hrD hrd.symm hdb hru, (hdisj_b hdD hrD hrd.symm hdb hru).symm,
                hdisj_b hdD hrD hrd.symm hdb hru', (hdisj_b hdD hrD hrd.symm hdb hru').symm,
                hdisj_b hfD hrD hrf.symm hfy hru, (hdisj_b hfD hrD hrf.symm hfy hru).symm,
                hdisj_b hfD hrD hrf.symm hfy hru', (hdisj_b hfD hrD hrf.symm hfy hru').symm,
                hdisj_b hfD hrD hrf.symm hfw hru, (hdisj_b hfD hrD hrf.symm hfw hru).symm,
                hdisj_b hfD hrD hrf.symm hfw hru', (hdisj_b hfD hrD hrf.symm hfw hru').symm,
                hfb, hfb.symm, hrb, hrb.symm, hry, hry.symm, hrw, hrw.symm,
                hfu, hfu.symm, hfu', hfu'.symm, hru_ne, hru_ne.symm, hru'_ne, hru'_ne.symm])
    have hhit_le2 : ({u ∈ G.neighborSet r | ∃ t ∈ T, G.Adj t u}).ncard ≤ 2 := by
      have hrd : r ≠ d := fun h => hrU (Or.inl h)
      have hre : r ≠ e := fun h => hrU (Or.inr (Or.inl h))
      have hrf : r ≠ f := fun h => hrU (Or.inr (Or.inr h))
      by_cases hab_hit : ∃ u ∈ G.neighborSet r, G.Adj a u ∨ G.Adj b u
      · obtain ⟨u₁, hu₁, h1⟩ := hab_hit
        rcases h1 with ha1 | hb1
        · -- no z hits N(r), no b hits N(r) \ {u₁}; only w can hit one other vertex
          by_cases hw_hit : ∃ u₂ ∈ G.neighborSet r, G.Adj w u₂
          · obtain ⟨u₂, hu₂, hw2⟩ := hw_hit
            have hsub : {u ∈ G.neighborSet r | ∃ t ∈ T, G.Adj t u} ⊆ {u₁, u₂} := by
              rintro u ⟨hu, t, ht, htu⟩
              rcases ht with rfl | rfl | rfl | rfl
              · exact Or.inl (block_unique_edge' hg hD hdD hrD hrd.symm hda hu hda hu₁ htu ha1).2
              · exact Or.inl (block_unique_edge' hg hD hdD hrD hrd.symm hdb hu hda hu₁ htu ha1).2
              · exact absurd ⟨u₁, u, hu₁, hu, ha1, htu⟩ hno_az
              · exact Or.inr (block_unique_edge' hg hD hfD hrD hrf.symm hfw hu hfw hu₂ htu hw2).2
            calc _ ≤ ({u₁, u₂} : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
              _ ≤ 2 := by by_cases h : u₁ = u₂ <;> simp [h]
          · push Not at hw_hit
            have hsub : {u ∈ G.neighborSet r | ∃ t ∈ T, G.Adj t u} ⊆ {u₁} := by
              rintro u ⟨hu, t, ht, htu⟩
              rcases ht with rfl | rfl | rfl | rfl
              · exact (block_unique_edge' hg hD hdD hrD hrd.symm hda hu hda hu₁ htu ha1).2
              · exact (block_unique_edge' hg hD hdD hrD hrd.symm hdb hu hda hu₁ htu ha1).2
              · exact absurd ⟨u₁, u, hu₁, hu, ha1, htu⟩ hno_az
              · exact absurd htu (hw_hit u hu)
            calc _ ≤ ({u₁} : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
              _ ≤ 2 := by simp
        · by_cases hz_hit : ∃ u₂ ∈ G.neighborSet r, G.Adj z u₂
          · obtain ⟨u₂, hu₂, hz2⟩ := hz_hit
            have hsub : {u ∈ G.neighborSet r | ∃ t ∈ T, G.Adj t u} ⊆ {u₁, u₂} := by
              rintro u ⟨hu, t, ht, htu⟩
              rcases ht with rfl | rfl | rfl | rfl
              · exact Or.inl (block_unique_edge' hg hD hdD hrD hrd.symm hda hu hdb hu₁ htu hb1).2
              · exact Or.inl (block_unique_edge' hg hD hdD hrD hrd.symm hdb hu hdb hu₁ htu hb1).2
              · exact Or.inr (block_unique_edge' hg hD heD hrD hre.symm hez hu hez hu₂ htu hz2).2
              · exact absurd ⟨u₁, u, hu₁, hu, hb1, htu⟩ hno_bw
            calc _ ≤ ({u₁, u₂} : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
              _ ≤ 2 := by by_cases h : u₁ = u₂ <;> simp [h]
          · push Not at hz_hit
            have hsub : {u ∈ G.neighborSet r | ∃ t ∈ T, G.Adj t u} ⊆ {u₁} := by
              rintro u ⟨hu, t, ht, htu⟩
              rcases ht with rfl | rfl | rfl | rfl
              · exact (block_unique_edge' hg hD hdD hrD hrd.symm hda hu hdb hu₁ htu hb1).2
              · exact (block_unique_edge' hg hD hdD hrD hrd.symm hdb hu hdb hu₁ htu hb1).2
              · exact absurd htu (hz_hit u hu)
              · exact absurd ⟨u₁, u, hu₁, hu, hb1, htu⟩ hno_bw
            calc _ ≤ ({u₁} : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
              _ ≤ 2 := by simp
      · push Not at hab_hit
        have hz_le : ({u ∈ G.neighborSet r | G.Adj z u}).ncard ≤ 1 :=
          Set.ncard_le_one (Set.toFinite _) |>.mpr fun u₁ hu₁ u₂ hu₂ =>
            (block_unique_edge' hg hD heD hrD hre.symm hez hu₁.1 hez hu₂.1 hu₁.2 hu₂.2).2
        have hw_le : ({u ∈ G.neighborSet r | G.Adj w u}).ncard ≤ 1 :=
          Set.ncard_le_one (Set.toFinite _) |>.mpr fun u₁ hu₁ u₂ hu₂ =>
            (block_unique_edge' hg hD hfD hrD hrf.symm hfw hu₁.1 hfw hu₂.1 hu₁.2 hu₂.2).2
        have hsub : {u ∈ G.neighborSet r | ∃ t ∈ T, G.Adj t u} ⊆
            {u ∈ G.neighborSet r | G.Adj z u} ∪ {u ∈ G.neighborSet r | G.Adj w u} := by
          rintro u ⟨hu, t, ht, htu⟩
          rcases ht with rfl | rfl | rfl | rfl
          · exact absurd htu (hab_hit u hu).1
          · exact absurd htu (hab_hit u hu).2
          · exact Or.inl ⟨hu, htu⟩
          · exact Or.inr ⟨hu, htu⟩
        calc _ ≤ ({u ∈ G.neighborSet r | G.Adj z u} ∪ {u ∈ G.neighborSet r | G.Adj w u}).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ ({u ∈ G.neighborSet r | G.Adj z u}).ncard + ({u ∈ G.neighborSet r | G.Adj w u}).ncard :=
              Set.ncard_union_le _ _
          _ ≤ 1 + 1 := add_le_add hz_le hw_le
          _ = 2 := rfl
    have hfree : ∃ u ∈ G.neighborSet r, ∀ t ∈ T, ¬ G.Adj t u := by
      have h3 : 3 ≤ (G.neighborSet r).ncard := by rw [deg_eq_neighborSet_ncard]; exact hdeg3 r hrD
      have hne : (G.neighborSet r \ {u ∈ G.neighborSet r | ∃ t ∈ T, G.Adj t u}).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        have hsub : {u ∈ G.neighborSet r | ∃ t ∈ T, G.Adj t u} ⊆ G.neighborSet r := fun _ h => h.1
        rw [Set.ncard_diff hsub (Set.toFinite _)]; omega
      obtain ⟨u, hu, hnot⟩ := hne
      exact ⟨u, hu, fun t ht htu => hnot ⟨hu, t, ht, htu⟩⟩
    obtain ⟨u, hru, hno_u⟩ := hfree
    refine not_veDom_of_exists_priv ⟨r, u, hru, veDom_of_mem_left (by simp [closedNbhd]), ?_⟩ hrred
    intro q hqS hqr hdom
    rcases hqS with ⟨hqD, _⟩ | hqT
    · rcases hdom with h1 | h2
      · rw [mem_closedNbhd_iff] at h1
        exact h1.elim hqr (fun h1 => hD.1 hrD hqD hqr.symm h1)
      · rw [mem_closedNbhd_iff] at h2
        exact h2.elim (fun h2 => effDom_not_mem_of_adj hD hrD hru (h2 ▸ hqD))
          (fun h2 => hqr (effDom_uniq_adj hD hqD hrD h2.symm hru))
    · rcases hdom with h1 | h2
      · rw [mem_closedNbhd_iff] at h1
        exact h1.elim (fun h1 => by rcases hqT with rfl | rfl | rfl | rfl <;> first | exact ha_not_D (h1 ▸ hrD) | exact hb_not_D (h1 ▸ hrD) | exact hz_not_D (h1 ▸ hrD) | exact hw_not_D (h1 ▸ hrD))
          (fun h1 => hT_no_D q hqT r ⟨hrD, hrU⟩ h1.symm)
      · rw [mem_closedNbhd_iff] at h2
        exact h2.elim (fun h2 => by rcases hqT with rfl | rfl | rfl | rfl <;> first
          | exact hdisj_b hdD hrD (fun h => hrU (Or.inl h.symm)) hda hru h2
          | exact hdisj_b hdD hrD (fun h => hrU (Or.inl h.symm)) hdb hru h2
          | exact hdisj_b heD hrD (fun h => hrU (Or.inr (Or.inl h.symm))) hez hru h2
          | exact hdisj_b hfD hrD (fun h => hrU (Or.inr (Or.inr h.symm))) hfw hru h2)
          (fun h2 => hno_u q hqT h2.symm)
  · rcases hrT with rfl | rfl | rfl | rfl
    · -- a has private edge a x
      refine not_veDom_of_exists_priv ⟨r, x, hax, veDom_of_mem_left (by simp [closedNbhd]), ?_⟩ hrred
      intro q hqS hqa hdom
      rcases hqS with ⟨hqD, hqU⟩ | hqT
      · rcases hdom with h1 | h2
        · rw [mem_closedNbhd_iff] at h1
          exact h1.elim (fun h => ha_not_D (h ▸ hqD)) (fun h => hqU (Or.inl (effDom_uniq_adj hD hqD hdD h.symm hda)))
        · rw [mem_closedNbhd_iff] at h2
          exact h2.elim (fun h => hx_not_D' (h ▸ hqD)) (fun h => hqU (Or.inr (Or.inl (effDom_uniq_adj hD hqD heD h.symm hex))))
      · rcases hqT with rfl | rfl | rfl | rfl
        · exact hqa rfl
        · rcases hdom with h1 | h2
          · rw [mem_closedNbhd_iff] at h1; exact h1.elim hba (block_indep hg hda hdb)
          · rw [mem_closedNbhd_iff] at h2
            exact h2.elim (fun h => hdisj_b hdD heD hed.symm hdb hex h)
              (fun h => hba (block_unique_edge' hg hD hdD heD hed.symm hdb hex hda hex h.symm hax).1)
        · rcases hdom with h1 | h2
          · rw [mem_closedNbhd_iff] at h1
            exact h1.elim (hdisj_b heD hdD hed hez hda) (haz · |>.elim)
          · rw [mem_closedNbhd_iff] at h2
            exact h2.elim hzx (block_indep hg hex hez)
        · rcases hdom with h1 | h2
          · rw [mem_closedNbhd_iff] at h1
            exact h1.elim (hdisj_b hfD hdD hfd hfw hda) (fun h => haw h)
          · rw [mem_closedNbhd_iff] at h2
            refine h2.elim (hdisj_b hfD heD hef.symm hfw hex) (fun h => no_c7 hg hda hax h hfw.symm hfy hby.symm hdb.symm (by
              have hdx_ne : d ≠ x := fun h' => effDom_not_mem_of_adj hD heD hex (h' ▸ hdD)
              have hdw_ne : d ≠ q := fun h' => hw_not_D (h' ▸ hdD)
              have hdy_ne : d ≠ y := fun h' => effDom_not_mem_of_adj hD hfD hfy (h' ▸ hdD)
              have hdb_ne : d ≠ b := hdb.ne
              have hfx_ne : f ≠ x := fun h' => effDom_not_mem_of_adj hD heD hex (h' ▸ hfD)
              have hfw_ne : f ≠ q := hfw.ne
              have hfy_ne : f ≠ y := hfy.ne
              have hfb_ne : f ≠ b := fun h' => hb_not_D (h' ▸ hfD)
              have hda_ne2 : d ≠ r := fun h' => ha_not_D (h' ▸ hdD)
              have hrf_ne2 : r ≠ f := fun h' => ha_not_D (h' ▸ hfD)
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
              exact ⟨⟨hda_ne2, hdx_ne, hdw_ne, hfd.symm, hdy_ne, hdb_ne⟩,
                     ⟨hax.ne, hdisj_b hdD hfD hfd.symm hda hfw, hrf_ne2, hdisj_b hdD hfD hfd.symm hda hfy, hba.symm⟩,
                     ⟨hdisj_b heD hfD hef hex hfw, hfx_ne.symm, hdisj_b heD hfD hef hex hfy, (hdisj_b hdD heD hed.symm hdb hex).symm⟩,
                     ⟨hfw_ne.symm, hwy, (hdisj_b hdD hfD hfd.symm hdb hfw).symm⟩,
                     ⟨hfy_ne, hfb_ne⟩,
                     hby.ne.symm⟩))
    · -- b has private edge b y
      refine not_veDom_of_exists_priv ⟨r, y, hby, veDom_of_mem_left (by simp [closedNbhd]), ?_⟩ hrred
      intro q hqS hqb hdom
      rcases hqS with ⟨hqD, hqU⟩ | hqT
      · rcases hdom with h1 | h2
        · rw [mem_closedNbhd_iff] at h1
          exact h1.elim (fun h => hb_not_D (h ▸ hqD)) (fun h => hqU (Or.inl (effDom_uniq_adj hD hqD hdD h.symm hdb)))
        · rw [mem_closedNbhd_iff] at h2
          exact h2.elim (fun h => hy_not_D' (h ▸ hqD)) (fun h => hqU (Or.inr (Or.inr (effDom_uniq_adj hD hqD hfD h.symm hfy))))
      · rcases hqT with rfl | rfl | rfl | rfl
        · rcases hdom with h1 | h2
          · rw [mem_closedNbhd_iff] at h1; exact h1.elim hba.symm (block_indep hg hdb hda)
          · rw [mem_closedNbhd_iff] at h2
            exact h2.elim (fun h => hdisj_b hdD hfD hfd.symm hda hfy h)
              (fun h => hba.symm (block_unique_edge' hg hD hdD hfD hfd.symm hda hfy hdb hfy h.symm hby).1)
        · exact hqb rfl
        · rcases hdom with h1 | h2
          · rw [mem_closedNbhd_iff] at h1
            exact h1.elim (hdisj_b heD hdD hed hez hdb) (fun h => hbz h)
          · rw [mem_closedNbhd_iff] at h2
            refine h2.elim (hdisj_b heD hfD hef hez hfy) (fun h => no_c7 hg hdb hby h hez.symm hex hax.symm hda.symm (by
              have hdy_ne : d ≠ y := fun h' => effDom_not_mem_of_adj hD hfD hfy (h' ▸ hdD)
              have hdz_ne : d ≠ q := fun h' => hz_not_D (h' ▸ hdD)
              have hdx_ne : d ≠ x := fun h' => effDom_not_mem_of_adj hD heD hex (h' ▸ hdD)
              have hda_ne : d ≠ a := hda.ne
              have hey_ne : e ≠ y := fun h' => effDom_not_mem_of_adj hD hfD hfy (h' ▸ heD)
              have hez_ne : e ≠ q := hez.ne
              have hex_ne : e ≠ x := hex.ne
              have hea_ne : e ≠ a := fun h' => ha_not_D (h' ▸ heD)
              have hdb_ne2 : d ≠ r := fun h' => hb_not_D (h' ▸ hdD)
              have hre_ne2 : r ≠ e := fun h' => hb_not_D (h' ▸ heD)
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
              exact ⟨⟨hdb_ne2, hdy_ne, hdz_ne, hed.symm, hdx_ne, hda_ne⟩,
                     ⟨hby.ne, hdisj_b hdD heD hed.symm hdb hez, hre_ne2, hdisj_b hdD heD hed.symm hdb hex, hba⟩,
                     ⟨hdisj_b hfD heD hef.symm hfy hez, hey_ne.symm, hdisj_b hfD heD hef.symm hfy hex, (hdisj_b hdD hfD hfd.symm hda hfy).symm⟩,
                     ⟨hez_ne.symm, hzx, (hdisj_b hdD heD hed.symm hda hez).symm⟩,
                     ⟨hex_ne, hea_ne⟩,
                     hax.ne.symm⟩))
        · rcases hdom with h1 | h2
          · rw [mem_closedNbhd_iff] at h1
            exact h1.elim (hdisj_b hfD hdD hfd hfw hdb) (fun h => hbw h)
          · rw [mem_closedNbhd_iff] at h2
            exact h2.elim hwy (block_indep hg hfy hfw)
    · -- z has private edge e z
      refine not_veDom_of_exists_priv ⟨e, r, hez, veDom_of_mem_right (by simp [closedNbhd]), ?_⟩ hrred
      intro q hqS hqz hdom
      rcases hqS with ⟨hqD, hqU⟩ | hqT
      · rcases hdom with h1 | h2
        · rw [mem_closedNbhd_iff] at h1
          exact h1.elim (fun h => hqU (Or.inr (Or.inl h))) (fun h => hD.1 heD hqD (fun h' => hqU (Or.inr (Or.inl h'.symm))) h)
        · rw [mem_closedNbhd_iff] at h2
          exact h2.elim (fun h => hz_not_D (h ▸ hqD)) (fun h => hqU (Or.inr (Or.inl (effDom_uniq_adj hD hqD heD h.symm hez))))
      · rcases hqT with rfl | rfl | rfl | rfl
        · rcases hdom with h1 | h2
          · rw [mem_closedNbhd_iff] at h1
            exact h1.elim (fun h => ha_not_D (h ▸ heD)) (fun h => hed (effDom_uniq_adj hD heD hdD h hda))
          · rw [mem_closedNbhd_iff] at h2
            exact h2.elim (hdisj_b hdD heD hed.symm hda hez) (fun h => haz h.symm)
        · rcases hdom with h1 | h2
          · rw [mem_closedNbhd_iff] at h1
            exact h1.elim (fun h => hb_not_D (h ▸ heD)) (fun h => hed (effDom_uniq_adj hD heD hdD h hdb))
          · rw [mem_closedNbhd_iff] at h2
            exact h2.elim (hdisj_b hdD heD hed.symm hdb hez) (fun h => hbz h.symm)
        · exact hqz rfl
        · rcases hdom with h1 | h2
          · rw [mem_closedNbhd_iff] at h1
            exact h1.elim (fun h => hw_not_D (h ▸ heD)) (fun h => hef (effDom_uniq_adj hD heD hfD h hfw))
          · rw [mem_closedNbhd_iff] at h2
            exact h2.elim (hdisj_b hfD heD hef.symm hfw hez) (fun h => hzw h)
    · -- w has private edge f w
      refine not_veDom_of_exists_priv ⟨f, r, hfw, veDom_of_mem_right (by simp [closedNbhd]), ?_⟩ hrred
      intro q hqS hqw hdom
      rcases hqS with ⟨hqD, hqU⟩ | hqT
      · rcases hdom with h1 | h2
        · rw [mem_closedNbhd_iff] at h1
          exact h1.elim (fun h => hqU (Or.inr (Or.inr h))) (fun h => hD.1 hfD hqD (fun h' => hqU (Or.inr (Or.inr h'.symm))) h)
        · rw [mem_closedNbhd_iff] at h2
          exact h2.elim (fun h => hw_not_D (h ▸ hqD)) (fun h => hqU (Or.inr (Or.inr (effDom_uniq_adj hD hqD hfD h.symm hfw))))
      · rcases hqT with rfl | rfl | rfl | rfl
        · rcases hdom with h1 | h2
          · rw [mem_closedNbhd_iff] at h1
            exact h1.elim (fun h => ha_not_D (h ▸ hfD)) (fun h => hfd (effDom_uniq_adj hD hfD hdD h hda))
          · rw [mem_closedNbhd_iff] at h2
            exact h2.elim (hdisj_b hdD hfD hfd.symm hda hfw) (fun h => haw h.symm)
        · rcases hdom with h1 | h2
          · rw [mem_closedNbhd_iff] at h1
            exact h1.elim (fun h => hb_not_D (h ▸ hfD)) (fun h => hfd (effDom_uniq_adj hD hfD hdD h hdb))
          · rw [mem_closedNbhd_iff] at h2
            exact h2.elim (hdisj_b hdD hfD hfd.symm hdb hfw) (fun h => hbw h.symm)
        · rcases hdom with h1 | h2
          · rw [mem_closedNbhd_iff] at h1
            exact h1.elim (fun h => hz_not_D (h ▸ hfD)) (fun h => hef.symm (effDom_uniq_adj hD hfD heD h hez))
          · rw [mem_closedNbhd_iff] at h2
            exact h2.elim (hdisj_b heD hfD hef hez hfw) (fun h => hzw h.symm)
        · exact hqw rfl

/-! ### 6. Degree-two center structure and the girth-8 contradiction -/

/-- Clean version: extract a length-8 cycle directly from `G.egirth = 8` and contradict `C₉`. -/
private lemma egirth_ne_eight_of_c9' [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) {v : Fin 9 → V}
    (hinj : Function.Injective v)
    (hadj : ∀ i : Fin 9, G.Adj (v i) (v (i + 1)))
    (hdeg : ∀ i : Fin 9, G.degree (v i) = 2) :
    G.egirth ≠ 8 := by
  have hprev : ∀ i : Fin 9, G.Adj (v i) (v (i - 1)) := fun i => by
    have := hadj (i - 1)
    simpa [sub_add_cancel] using this.symm
  have hnbr_eq : ∀ i : Fin 9, ∀ w : V, G.Adj (v i) w → w = v (i + 1) ∨ w = v (i - 1) := by
    intro i w hw
    exact eq_of_deg_two (hdeg i) (hadj i) (hprev i)
      (fun h => by have := hinj h; fin_cases i <;> exact absurd this (by decide)) hw
  have hstep : ∀ {w : V}, w ∈ Set.range v → ∀ z : V, G.Adj w z → z ∈ Set.range v := by
    rintro _ ⟨i, rfl⟩ z hz
    rcases hnbr_eq i z hz with rfl | rfl
    · exact ⟨i + 1, rfl⟩
    · exact ⟨i - 1, rfl⟩
  have hsurj : ∀ w : V, ∃ i : Fin 9, w = v i := by
    intro w
    obtain ⟨p⟩ := hconn.preconnected (v 0) w
    have hmem : ∀ {a b : V} (_ : G.Walk a b), a ∈ Set.range v → b ∈ Set.range v := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | cons h _ ih => exact ih (hstep ha _ h)
    obtain ⟨i, hi⟩ := hmem p ⟨0, rfl⟩
    exact ⟨i, hi.symm⟩
  -- Every cycle in this 2-regular 9-cycle has length at least 9!
  have hno_lt9 : ∀ {u : V} (p : G.Walk u u), p.IsCycle → 9 ≤ p.length := by
    intro u p hpc
    obtain ⟨i, rfl⟩ := hsurj u
    cases p with
    | nil => exact absurd rfl hpc.ne_nil
    | @cons _ w _ h1 q =>
      have hqp : q.IsPath := (SimpleGraph.Walk.cons_isCycle_iff _ _).mp hpc |>.1
      -- For any path `r : G.Walk (v j) (v i)` whose first step goes in direction `s ∈ {1, -1}`,
      -- it must traverse at least `d` steps if `j + t*s ≠ i` for all `t < d`.
      have hdir : ∀ (d : ℕ) (s : Fin 9) (j : Fin 9) {a : V} (r : G.Walk a (v i)),
          a = v j →
          r.IsPath → (s = 1 ∨ s = -1) →
          (∀ h : r.length ≥ 1, r.snd = v (j + s)) →
          (∀ t < d, j + Fin.ofNat 9 t * s ≠ i) →
          d ≤ r.length := by
        have hcons_ex : ∀ {x y : V} (w : G.Walk x y), w.length ≥ 1 → ∃ c, G.Adj x c ∧ w.snd = c ∧ c ∈ w.support := by
          intro x y w hw; cases w with | nil => simp at hw | cons hc _ => exact ⟨_, hc, SimpleGraph.Walk.snd_cons _ _, by simp⟩
        intro d
        induction d with
        | zero => intro _ _ _ _ _ _ _ _ _; exact Nat.zero_le _
        | succ d ih =>
          intro s j a r ha hr hs hsnd hne
          cases r with
          | nil =>
            exact absurd (by simpa [Fin.ofNat] using hinj ha.symm) (hne 0 (Nat.zero_lt_succ d))
          | @cons _ b _ h q' =>
            subst ha
            have hbl : b = v (j + s) := by simpa [SimpleGraph.Walk.snd_cons] using hsnd (by simp)
            subst hbl
            have hq'p : q'.IsPath := hr.of_cons
            have hq'nd := hr.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hq'nd
            have hnext : ∀ hq'l : q'.length ≥ 1, q'.snd = v (j + s + s) := by
              intro hq'l
              obtain ⟨c, hc, hcsnd, hcmem⟩ := hcons_ex q' hq'l
              rw [hcsnd]
              rcases hnbr_eq (j + s) c hc with hc_eq | hc_eq
              · rcases hs with rfl | rfl
                · exact hc_eq
                · exfalso
                  have : j + (-1 : Fin 9) + 1 = j := by abel
                  rw [this] at hc_eq
                  exact hq'nd.1 (hc_eq ▸ hcmem)
              · rcases hs with rfl | rfl
                · exfalso
                  have : j + (1 : Fin 9) - 1 = j := by abel
                  rw [this] at hc_eq
                  exact hq'nd.1 (hc_eq ▸ hcmem)
                · simpa [sub_eq_add_neg] using hc_eq
            have hne' : ∀ t < d, j + s + Fin.ofNat 9 t * s ≠ i := by
              intro t ht
              have hstep_f : Fin.ofNat 9 (t + 1) = Fin.ofNat 9 t + 1 := by
                ext; simp [Fin.ofNat, Fin.val_add]
              have heq : j + s + Fin.ofNat 9 t * s = j + Fin.ofNat 9 (t + 1) * s := by
                rw [hstep_f]; rcases hs with rfl | rfl
                · simp [add_mul, mul_one, add_assoc]; exact add_comm _ _
                · simp [add_mul, add_assoc]
              rw [heq]; exact hne (t + 1) (Nat.succ_lt_succ ht)
            have := ih s (j + s) q' rfl hq'p hs hnext hne'
            simp; omega
      have hcons_cyc : ∀ {x y : V} (w : G.Walk x y), w.length ≥ 1 → ∃ c, G.Adj x c ∧ w.snd = c ∧ s(x, c) ∈ w.edges := by
        intro x y w hw; cases w with | nil => simp at hw | cons hc _ => exact ⟨_, hc, SimpleGraph.Walk.snd_cons _ _, by simp⟩
      have hlen8 : 8 ≤ q.length := by
        rcases hnbr_eq i w h1 with hw_eq | hw_eq
        · subst hw_eq
          have hq_ge1 : q.length ≥ 1 := by
            by_contra h0
            have hlen0 : q.length = 0 := by omega
            have heq := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
            exact absurd (hinj heq) (by fin_cases i <;> decide)
          obtain ⟨c, hc, hcsnd, hcedge⟩ := hcons_cyc q hq_ge1
          have hc_eq : c = v (i + 1 + 1) := by
            rcases hnbr_eq (i + 1) c hc with hc1 | hc1
            · exact hc1
            · exfalso
              have heq : i + (1 : Fin 9) - 1 = i := by abel
              rw [heq] at hc1
              have hno : s(v i, v (i + 1)) ∉ q.edges :=
                (SimpleGraph.Walk.cons_isCycle_iff _ _).mp hpc |>.2
              exact hno (by rw [hc1] at hcedge; rwa [Sym2.eq_swap])
          exact hdir 8 1 (i + 1) q rfl hqp (Or.inl rfl)
            (fun _ => by rw [hcsnd, hc_eq])
            (fun t ht heq => by
              have h0 : (1 + Fin.ofNat 9 t * 1 : Fin 9) = 0 := by
                have : i + (1 + Fin.ofNat 9 t * 1) = i + 0 := by simpa [add_assoc] using heq
                exact add_left_cancel this
              interval_cases t <;> exact absurd h0 (by decide))
        · subst hw_eq
          have hq_ge1 : q.length ≥ 1 := by
            by_contra h0
            have hlen0 : q.length = 0 := by omega
            have heq := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
            exact absurd (hinj heq) (by fin_cases i <;> decide)
          obtain ⟨c, hc, hcsnd, hcedge⟩ := hcons_cyc q hq_ge1
          have hc_eq : c = v (i - 1 + (-1)) := by
            rcases hnbr_eq (i - 1) c hc with hc1 | hc1
            · exfalso
              have heq : i - (1 : Fin 9) + 1 = i := by abel
              rw [heq] at hc1
              have hno : s(v i, v (i - 1)) ∉ q.edges :=
                (SimpleGraph.Walk.cons_isCycle_iff _ _).mp hpc |>.2
              exact hno (by rw [hc1] at hcedge; rwa [Sym2.eq_swap])
            · simpa [sub_eq_add_neg] using hc1
          exact hdir 8 (-1) (i - 1) q rfl hqp (Or.inr rfl)
            (fun _ => by rw [hcsnd, hc_eq])
            (fun t ht heq => by
              have h0 : (-1 + Fin.ofNat 9 t * (-1) : Fin 9) = 0 := by
                have : i + (-1 + Fin.ofNat 9 t * (-1)) = i + 0 := by
                  simpa [sub_eq_add_neg, add_assoc] using heq
                exact add_left_cancel this
              interval_cases t <;> exact absurd h0 (by decide))
      simp; omega
  intro he8
  have hge9 : (9 : ℕ∞) ≤ G.egirth := by
    change (9 : ℕ∞) ≤ ⨅ (u : V) (p : G.Walk u u) (_ : p.IsCycle), (p.length : ℕ∞)
    rw [le_iInf_iff]; intro u
    rw [le_iInf_iff]; intro p
    rw [le_iInf_iff]; intro hp
    exact_mod_cast hno_lt9 p hp
  rw [he8] at hge9
  norm_num at hge9

/-- Universal degree-2 center lemma: around a degree-2 center `r ∈ D` with `N(r) = {b, c}`,
every pair of neighbors `x ∈ N(b) \ {r}`, `y ∈ N(c) \ {r}` has distinct centers `e, f ∈ D`
whose blocks are joined by an edge `pq` with `p ≠ x` and `q ≠ y`. -/
private lemma deg2_center_c9 [Fintype V] [DecidableRel G.Adj]
    (hwvc : IsWellVeCovered G) (hg : (8 : ℕ∞) ≤ G.egirth) (hδ : 2 ≤ G.minDegree)
    {D : Set V} (hD : IsEffDom G D)
    {r b c x y e f : V}
    (hr : r ∈ D) (hdr : G.degree r = 2) (hrb : G.Adj r b) (hrc : G.Adj r c) (hbc : b ≠ c)
    (hbx : G.Adj b x) (hxr : x ≠ r) (hcy : G.Adj c y) (hyr : y ≠ r)
    (he : e ∈ D) (hex : G.Adj e x) (hf : f ∈ D) (hfy : G.Adj f y) :
    e ≠ r ∧ f ≠ r ∧ e ≠ f ∧
    ∃ p q : V, G.Adj e p ∧ G.Adj f q ∧ p ≠ x ∧ q ≠ y ∧ G.Adj p q := by
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v =>
    let ⟨b, hb, _⟩ := exists_other_nbr hδ v v; ⟨b, hb⟩
  have hDm : Minimal (IsVeDominating G) D := effDom_min hD hnoiso
  have her : e ≠ r := fun h => by subst h; exact no_c3 hg hrb hbx hex.symm
  have hfr : f ≠ r := fun h => by subst h; exact no_c3 hg hrc hcy hfy.symm
  have hef : e ≠ f := fun h => by
    subst h; exact hbc (block_unique_edge' hg hD hr he her.symm hrb hex hrc hfy hbx hcy).1
  refine ⟨her, hfr, hef, ?_⟩
  by_contra hno
  push Not at hno
  let U : Set V := {r, e, f}
  let S : Set V := (D \ U) ∪ {x, y}
  have hx_not_D := effDom_not_mem_of_adj hD he hex
  have hy_not_D := effDom_not_mem_of_adj hD hf hfy
  have hxy : ¬ G.Adj x y := fun h =>
    by
      have hbD := effDom_not_mem_of_adj hD hr hrb
      have hcD := effDom_not_mem_of_adj hD hr hrc
      exact no_c5 hg hrb hbx h hcy.symm hrc.symm (by
        have hxr' := hxr; have hyr' := hyr
        have hxb : x ≠ b := hbx.ne.symm
        have hyc : y ≠ c := hcy.ne.symm
        have hxc : x ≠ c := fun heq => her (effDom_uniq_adj hD he hr hex (heq ▸ hrc))
        have hyb : y ≠ b := fun heq => hfr (effDom_uniq_adj hD hf hr hfy (heq ▸ hrb))
        have hxyne : x ≠ y := h.ne
        simp [List.nodup_cons, hbc, hbc.symm, hxr', hxr'.symm, hyr', hyr'.symm,
              hxb, hxb.symm, hyc, hyc.symm, hxc, hxc.symm, hyb, hyb.symm,
              hxyne, hxyne.symm, hrb.ne, hrb.ne.symm, hrc.ne, hrc.ne.symm])
  have hSi : G.IsIndepSet S := by
    intro u hu v hv huv hadj
    rcases hu with ⟨huD, huU⟩ | huT <;> rcases hv with ⟨hvD, hvU⟩ | hvT
    · exact hD.1 huD hvD huv hadj
    · rcases hvT with rfl | rfl
      · exact huU (Or.inr (Or.inl (effDom_uniq_adj hD huD he hadj hex)))
      · exact huU (Or.inr (Or.inr (effDom_uniq_adj hD huD hf hadj hfy)))
    · rcases huT with rfl | rfl
      · exact hvU (Or.inr (Or.inl (effDom_uniq_adj hD hvD he hadj.symm hex)))
      · exact hvU (Or.inr (Or.inr (effDom_uniq_adj hD hvD hf hadj.symm hfy)))
    · rcases huT with rfl | rfl <;> rcases hvT with rfl | rfl
      · exact huv rfl
      · exact hxy hadj
      · exact hxy hadj.symm
      · exact huv rfl
  have hSv : IsVeDominating G S := by
    intro a b' hab
    by_cases hnon : (∃ s ∈ S, s ∈ closedNbhd G a) ∨ (∃ s ∈ S, s ∈ closedNbhd G b')
    · rcases hnon with ⟨s, hs, ha⟩ | ⟨s, hs, hb⟩
      · exact ⟨s, hs, Or.inl ha⟩
      · exact ⟨s, hs, Or.inr hb⟩
    push Not at hnon
    obtain ⟨ha, hb'⟩ := hnon
    have hclass : ∀ w, (∀ s ∈ S, s ∉ closedNbhd G w) →
        w = r ∨ (G.Adj e w ∧ w ≠ x) ∨ (G.Adj f w ∧ w ≠ y) := by
      intro w hw
      obtain ⟨d, hdD, hdw⟩ := hD.2.1 w
      by_cases hdU : d ∈ U
      · rcases hdU with rfl | rfl | rfl
        · rcases mem_closedNbhd_iff.mp hdw with rfl | hrw
          · exact Or.inl rfl
          · rcases eq_of_deg_two hdr hrb hrc hbc hrw.symm with rfl | rfl
            · exact absurd (by rw [mem_closedNbhd_iff]; exact Or.inr hbx) (hw x (Or.inr (Or.inl rfl)))
            · exact absurd (by rw [mem_closedNbhd_iff]; exact Or.inr hcy) (hw y (Or.inr (Or.inr rfl)))
        · rcases mem_closedNbhd_iff.mp hdw with rfl | hew
          · exact absurd (by rw [mem_closedNbhd_iff]; exact Or.inr hex) (hw x (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inl ⟨hew.symm, fun h => hw x (Or.inr (Or.inl rfl)) (by simp [closedNbhd, h])⟩)
        · rcases mem_closedNbhd_iff.mp hdw with rfl | hfw
          · exact absurd (by rw [mem_closedNbhd_iff]; exact Or.inr hfy) (hw y (Or.inr (Or.inr rfl)))
          · exact Or.inr (Or.inr ⟨hfw.symm, fun h => hw y (Or.inr (Or.inr rfl)) (by simp [closedNbhd, h])⟩)
      · exact absurd hdw (hw d (Or.inl ⟨hdD, hdU⟩))
    have hno_r : ∀ w, w = r → G.Adj w b' → (G.Adj e b' ∧ b' ≠ x) ∨ (G.Adj f b' ∧ b' ≠ y) → False := by
      rintro _ rfl hrb' (⟨heb', _⟩ | ⟨hfb', _⟩)
      · exact her (effDom_uniq_adj hD he hr heb' hrb')
      · exact hfr (effDom_uniq_adj hD hf hr hfb' hrb')
    rcases hclass a ha with rfl | ⟨hea, hax⟩ | ⟨hfa, hay⟩
    · rcases hclass b' hb' with rfl | hb | hb
      · exact absurd hab (G.loopless.irrefl _)
      · exfalso; rcases eq_of_deg_two hdr hrb hrc hbc hab with rfl | rfl <;>
          first | exact hb' x (Or.inr (Or.inl rfl)) (by rw [mem_closedNbhd_iff]; exact Or.inr hbx)
                | exact hb' y (Or.inr (Or.inr rfl)) (by rw [mem_closedNbhd_iff]; exact Or.inr hcy)
      · exfalso; rcases eq_of_deg_two hdr hrb hrc hbc hab with rfl | rfl <;>
          first | exact hb' x (Or.inr (Or.inl rfl)) (by rw [mem_closedNbhd_iff]; exact Or.inr hbx)
                | exact hb' y (Or.inr (Or.inr rfl)) (by rw [mem_closedNbhd_iff]; exact Or.inr hcy)
    · rcases hclass b' hb' with rfl | ⟨heb, _⟩ | ⟨hfb, hby⟩
      · exfalso; rcases eq_of_deg_two hdr hrb hrc hbc hab.symm with rfl | rfl <;>
          first | exact ha x (Or.inr (Or.inl rfl)) (by rw [mem_closedNbhd_iff]; exact Or.inr hbx)
                | exact ha y (Or.inr (Or.inr rfl)) (by rw [mem_closedNbhd_iff]; exact Or.inr hcy)
      · exact absurd hab (block_indep hg hea heb)
      · exact False.elim (hno a b' hea hfb hax hby hab)
    · rcases hclass b' hb' with rfl | ⟨heb, hbx'⟩ | ⟨hfb, _⟩
      · exfalso; rcases eq_of_deg_two hdr hrb hrc hbc hab.symm with rfl | rfl <;>
          first | exact ha x (Or.inr (Or.inl rfl)) (by rw [mem_closedNbhd_iff]; exact Or.inr hbx)
                | exact ha y (Or.inr (Or.inr rfl)) (by rw [mem_closedNbhd_iff]; exact Or.inr hcy)
      · exact False.elim (hno b' a heb hfa hbx' hay hab.symm)
      · exact absurd hab (block_indep hg hfa hfb)
  have hxy_ne : x ≠ y := fun h => hef (effDom_uniq_adj hD he hf hex (h ▸ hfy))
  have hdisj : Disjoint (D \ U) ({x, y} : Set V) := by
    rw [Set.disjoint_left]
    rintro u ⟨huD, _⟩ (rfl | rfl) <;> contradiction
  have hUsub : U ⊆ D := by rintro u (rfl | rfl | rfl) <;> assumption
  have hS_lt : S.ncard < D.ncard := by
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_diff hUsub (Set.toFinite _),
        Set.ncard_pair hxy_ne]
    have hUcard : U.ncard = 3 := by simp [U, her.symm, hfr.symm, hef]
    have hUle : U.ncard ≤ D.ncard := Set.ncard_le_ncard hUsub (Set.toFinite D)
    rw [hUcard] at hUle ⊢; omega
  exact wvc_not_veDom_of_lt hwvc hD.1 hDm hSi hS_lt hSv

/-- Strengthening Lemma 4.3 of Büyükçolak–Kuenzel to girth `≥ 8`:
a 9-cycle `r-b-x-e-p-q-f-y-c-r` with `r, e, f ∈ D` and `d(r) = d(e) = 2` forces `G ≅ C₉`,
contradicting `G.egirth = 8`. -/
private lemma no_two_low_centers [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hwvc : IsWellVeCovered G) (he8 : G.egirth = 8) (hδ : 2 ≤ G.minDegree)
    {D : Set V} (hD : IsEffDom G D)
    {r b c x y e f p q : V}
    (hr : r ∈ D) (he : e ∈ D) (hf : f ∈ D)
    (her : e ≠ r) (hfr : f ≠ r) (hef : e ≠ f)
    (hdr : G.degree r = 2) (hde : G.degree e = 2)
    (hrb : G.Adj r b) (hrc : G.Adj r c) (hbc : b ≠ c)
    (hex : G.Adj e x) (hep : G.Adj e p) (hxp : x ≠ p)
    (hfq : G.Adj f q) (hfy : G.Adj f y) (hqy : q ≠ y)
    (hbx : G.Adj b x) (hpq : G.Adj p q) (hcy : G.Adj c y) : False := by
  have hg : (8 : ℕ∞) ≤ G.egirth := he8.ge
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v =>
    let ⟨b, hb, _⟩ := exists_other_nbr hδ v v; ⟨b, hb⟩
  have hDm : Minimal (IsVeDominating G) D := effDom_min hD hnoiso
  have hdisj_b : ∀ {h₁ h₂ u₁ u₂ : V}, h₁ ∈ D → h₂ ∈ D → h₁ ≠ h₂ →
      G.Adj h₁ u₁ → G.Adj h₂ u₂ → u₁ ≠ u₂ :=
    fun hh₁ hh₂ hne hu₁ hu₂ heq => hne (effDom_uniq_adj hD hh₁ hh₂ hu₁ (heq ▸ hu₂))
  -- Case 1: deg(f) = 2 forces G ≅ C₉, contradicting egirth = 8
  by_cases hdf2 : G.degree f = 2
  · have hno_cross : ∀ {h₁ h₂ u₁ u₂ v₁ v₂ : V}, h₁ ∈ D → h₂ ∈ D → h₁ ≠ h₂ →
        G.Adj h₁ u₁ → G.Adj h₂ v₁ → G.Adj h₁ u₂ → G.Adj h₂ v₂ → G.Adj u₁ v₁ →
        (u₂ ≠ u₁ ∨ v₂ ≠ v₁) → ¬ G.Adj u₂ v₂ := by
      intro h₁ h₂ u₁ u₂ v₁ v₂ hh₁ hh₂ hne hu₁ hv₁ hu₂ hv₂ e₁ hne' e₂
      have heq := block_unique_edge' hg hD hh₁ hh₂ hne hu₁ hv₁ hu₂ hv₂ e₁ e₂
      exact hne'.elim (fun h => h heq.1.symm) (fun h => h heq.2.symm)
    let U : Set V := {r, e, f}
    have hUsub : U ⊆ D := by
      rintro u (rfl | rfl | rfl)
      · exact hr
      · exact he
      · exact hf
    have hUcard : U.ncard = 3 := by simp [U, her.symm, hfr.symm, hef]
    have hmk_eff : ∀ {t₁ t₂ t₃ : V},
        t₁ ∉ D → t₂ ∉ D → t₃ ∉ D → t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ →
        (∀ h ∈ D \ U, ¬ G.Adj t₁ h ∧ ¬ G.Adj t₂ h ∧ ¬ G.Adj t₃ h) →
        ¬ G.Adj t₁ t₂ → ¬ G.Adj t₁ t₃ → ¬ G.Adj t₂ t₃ →
        (∀ w ∈ ({r, b, c, x, e, p, q, f, y} : Set V),
          t₁ ∈ closedNbhd G w ∨ t₂ ∈ closedNbhd G w ∨ t₃ ∈ closedNbhd G w) →
        IsEffDom G ((D \ U) ∪ {t₁, t₂, t₃}) ∧
        ((D \ U) ∪ {t₁, t₂, t₃}).ncard = D.ncard := by
      intro t₁ t₂ t₃ h1D h2D h3D h12 h13 h23 hnoD a12 a13 a23 hcov
      let D' := (D \ U) ∪ {t₁, t₂, t₃}
      have hdisj : Disjoint (D \ U) {t₁, t₂, t₃} := by
        rw [Set.disjoint_left]
        rintro u ⟨huD, _⟩ (rfl | rfl | rfl)
        · exact h1D huD
        · exact h2D huD
        · exact h3D huD
      have hcard : D'.ncard = D.ncard := by
        rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
            Set.ncard_diff hUsub (Set.toFinite _), hUcard]
        have h3 : ({t₁, t₂, t₃} : Set V).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
        rw [h3]
        have hle := Set.ncard_le_ncard hUsub (Set.toFinite D)
        rw [hUcard] at hle; omega
      have hindep : G.IsIndepSet D' := by
        intro u hu v hv huv hadj
        rcases hu with ⟨huD, huU⟩ | huT <;> rcases hv with ⟨hvD, hvU⟩ | hvT
        · exact hD.1 huD hvD huv hadj
        · rcases hvT with rfl | rfl | rfl
          · exact (hnoD u ⟨huD, huU⟩).1 hadj.symm
          · exact (hnoD u ⟨huD, huU⟩).2.1 hadj.symm
          · exact (hnoD u ⟨huD, huU⟩).2.2 hadj.symm
        · rcases huT with rfl | rfl | rfl
          · exact (hnoD v ⟨hvD, hvU⟩).1 hadj
          · exact (hnoD v ⟨hvD, hvU⟩).2.1 hadj
          · exact (hnoD v ⟨hvD, hvU⟩).2.2 hadj
        · rcases huT with rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl
          all_goals first
            | exact huv rfl | exact a12 hadj | exact a12 hadj.symm
            | exact a13 hadj | exact a13 hadj.symm | exact a23 hadj | exact a23 hadj.symm
      have hdom : ∀ w : V, ∃ d ∈ D', d ∈ closedNbhd G w := by
        intro w
        obtain ⟨h, hhD, hhw⟩ := hD.2.1 w
        by_cases hhU : h ∈ U
        · have hw9 : w ∈ ({r, b, c, x, e, p, q, f, y} : Set V) := by
            rcases hhU with rfl | rfl | rfl
            · rcases mem_closedNbhd_iff.mp hhw with rfl | hw
              · simp
              · rcases eq_of_deg_two hdr hrb hrc hbc hw.symm with rfl | rfl <;> simp
            · rcases mem_closedNbhd_iff.mp hhw with rfl | hw
              · simp
              · rcases eq_of_deg_two hde hex hep hxp hw.symm with rfl | rfl <;> simp
            · rcases mem_closedNbhd_iff.mp hhw with rfl | hw
              · simp
              · rcases eq_of_deg_two hdf2 hfq hfy hqy hw.symm with rfl | rfl <;> simp
          rcases hcov w hw9 with h1 | h2 | h3
          · exact ⟨t₁, Or.inr (Or.inl rfl), h1⟩
          · exact ⟨t₂, Or.inr (Or.inr (Or.inl rfl)), h2⟩
          · exact ⟨t₃, Or.inr (Or.inr (Or.inr rfl)), h3⟩
        · exact ⟨h, Or.inl ⟨hhD, hhU⟩, hhw⟩
      exact ⟨effDom_of_indep_dom hwvc hg hD.1 hDm hindep hdom hcard, hcard⟩
    have hD1 := hmk_eff (t₁ := b) (t₂ := p) (t₃ := y)
      (effDom_not_mem_of_adj hD hr hrb)
      (effDom_not_mem_of_adj hD he hep)
      (effDom_not_mem_of_adj hD hf hfy)
      (hdisj_b hr he her.symm hrb hep)
      (hdisj_b hr hf hfr.symm hrb hfy)
      (hdisj_b he hf hef hep hfy)
      (fun h ⟨hhD, hhU⟩ => ⟨fun h1 => hhU (Or.inl (effDom_uniq_adj hD hhD hr h1.symm hrb)),
        fun h2 => hhU (Or.inr (Or.inl (effDom_uniq_adj hD hhD he h2.symm hep))),
        fun h3 => hhU (Or.inr (Or.inr (effDom_uniq_adj hD hhD hf h3.symm hfy)))⟩)
      (hno_cross hr he her.symm hrb hex hrb hep hbx (Or.inr hxp.symm))
      (hno_cross hr hf hfr.symm hrc hfy hrb hfy hcy (Or.inl hbc))
      (hno_cross he hf hef hep hfq hep hfy hpq (Or.inr hqy.symm))
      (by
        rintro w (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl (by simp [closedNbhd, hrb])
        · exact Or.inl (by simp [closedNbhd])
        · exact Or.inr (Or.inr (by simp [closedNbhd, hcy]))
        · exact Or.inl (by simp [closedNbhd, hbx.symm])
        · exact Or.inr (Or.inl (by simp [closedNbhd, hep]))
        · exact Or.inr (Or.inl (by simp [closedNbhd]))
        · exact Or.inr (Or.inl (by simp [closedNbhd, hpq.symm]))
        · exact Or.inr (Or.inr (by simp [closedNbhd, hfy]))
        · exact Or.inr (Or.inr (by simp [closedNbhd])))
    have hD2 := hmk_eff (t₁ := x) (t₂ := q) (t₃ := c)
      (effDom_not_mem_of_adj hD he hex)
      (effDom_not_mem_of_adj hD hf hfq)
      (effDom_not_mem_of_adj hD hr hrc)
      (hdisj_b he hf hef hex hfq)
      (hdisj_b he hr her hex hrc)
      (hdisj_b hf hr hfr hfq hrc)
      (fun h ⟨hhD, hhU⟩ => ⟨fun h1 => hhU (Or.inr (Or.inl (effDom_uniq_adj hD hhD he h1.symm hex))),
        fun h2 => hhU (Or.inr (Or.inr (effDom_uniq_adj hD hhD hf h2.symm hfq))),
        fun h3 => hhU (Or.inl (effDom_uniq_adj hD hhD hr h3.symm hrc))⟩)
      (hno_cross he hf hef hep hfq hex hfq hpq (Or.inl hxp))
      (hno_cross he hr her hex hrb hex hrc hbx.symm (Or.inr hbc.symm))
      (hno_cross hf hr hfr hfy hrc hfq hrc hcy.symm (Or.inl hqy))
      (by
        rintro w (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (by simp [closedNbhd, hrc]))
        · exact Or.inl (by simp [closedNbhd, hbx])
        · exact Or.inr (Or.inr (by simp [closedNbhd]))
        · exact Or.inl (by simp [closedNbhd])
        · exact Or.inl (by simp [closedNbhd, hex])
        · exact Or.inr (Or.inl (by simp [closedNbhd, hpq]))
        · exact Or.inr (Or.inl (by simp [closedNbhd]))
        · exact Or.inr (Or.inl (by simp [closedNbhd, hfq]))
        · exact Or.inr (Or.inr (by simp [closedNbhd, hcy.symm])))
    have hsum1 := effDom_deg_sum_diff hD hD1.1 hD1.2.symm
    have hsum2 := effDom_deg_sum_diff hD hD2.1 hD2.2.symm
    have hdiff_U : ∀ {t₁ t₂ t₃ : V}, t₁ ∉ D → t₂ ∉ D → t₃ ∉ D →
        (D \ ((D \ U) ∪ {t₁, t₂, t₃}) = U) ∧ (((D \ U) ∪ {t₁, t₂, t₃}) \ D = {t₁, t₂, t₃}) := by
      intro t₁ t₂ t₃ h1D h2D h3D
      constructor
      · ext u; simp only [Set.mem_diff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨huD, hn⟩; by_contra huU; exact hn (Or.inl ⟨huD, huU⟩)
        · intro huU; refine ⟨hUsub huU, ?_⟩
          rintro (⟨_, hn⟩ | rfl | rfl | rfl) <;> first | exact hn huU | exact h1D (hUsub huU) | exact h2D (hUsub huU) | exact h3D (hUsub huU)
      · ext u; simp only [Set.mem_diff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨(⟨huD, _⟩ | h), hn⟩
          · exact absurd huD hn
          · exact h
        · intro hu; refine ⟨Or.inr hu, ?_⟩
          rcases hu with rfl | rfl | rfl <;> assumption
    have hd1 := hdiff_U (effDom_not_mem_of_adj hD hr hrb) (effDom_not_mem_of_adj hD he hep) (effDom_not_mem_of_adj hD hf hfy)
    have hd2 := hdiff_U (effDom_not_mem_of_adj hD he hex) (effDom_not_mem_of_adj hD hf hfq) (effDom_not_mem_of_adj hD hr hrc)
    simp only [hd1.1, hd1.2] at hsum1
    simp only [hd2.1, hd2.2] at hsum2
    have hsumU : ∑ h ∈ U.toFinset, G.degree h = 6 := by
      have : U.toFinset = {r, e, f} := by ext u; simp [U]
      rw [this, Finset.sum_insert (by simp [her.symm, hfr.symm]),
          Finset.sum_insert (by simp [hef]), Finset.sum_singleton, hdr, hde, hdf2]; norm_num
    have h3eq : ∀ {t₁ t₂ t₃ : V}, t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ →
        ∑ h ∈ ({t₁, t₂, t₃} : Set V).toFinset, G.degree h = 6 →
        G.degree t₁ = 2 ∧ G.degree t₂ = 2 ∧ G.degree t₃ = 2 := by
      intro t₁ t₂ t₃ h12 h13 h23 hs
      have htf : ({t₁, t₂, t₃} : Set V).toFinset = {t₁, t₂, t₃} := by ext u; simp
      rw [htf, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton] at hs
      have g1 := hδ.trans (G.minDegree_le_degree t₁)
      have g2 := hδ.trans (G.minDegree_le_degree t₂)
      have g3 := hδ.trans (G.minDegree_le_degree t₃)
      omega
    have ⟨hdb, hdp, hdy⟩ := h3eq
      (hdisj_b hr he her.symm hrb hep) (hdisj_b hr hf hfr.symm hrb hfy) (hdisj_b he hf hef hep hfy)
      (hsum1.symm.trans hsumU)
    have ⟨hdx, hdq, hdc⟩ := h3eq
      (hdisj_b he hf hef hex hfq) (hdisj_b he hr her hex hrc) (hdisj_b hf hr hfr hfq hrc)
      (hsum2.symm.trans hsumU)
    let v : Fin 9 → V := ![r, b, x, e, p, q, f, y, c]
    have hinj : Function.Injective v := by
      have d_rx := effDom_not_mem_of_adj hD he hex
      have d_rp := effDom_not_mem_of_adj hD he hep
      have d_rq := effDom_not_mem_of_adj hD hf hfq
      have d_ry := effDom_not_mem_of_adj hD hf hfy
      have d_rb := effDom_not_mem_of_adj hD hr hrb
      have d_rc := effDom_not_mem_of_adj hD hr hrc
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [v] at hij ⊢
      all_goals first
        | rfl
        | exfalso; first
          | exact d_rb (hij ▸ hr) | exact d_rb (hij.symm ▸ hr)
          | exact d_rc (hij ▸ hr) | exact d_rc (hij.symm ▸ hr)
          | exact d_rx (hij ▸ hr) | exact d_rx (hij.symm ▸ hr)
          | exact d_rp (hij ▸ hr) | exact d_rp (hij.symm ▸ hr)
          | exact d_rq (hij ▸ hr) | exact d_rq (hij.symm ▸ hr)
          | exact d_ry (hij ▸ hr) | exact d_ry (hij.symm ▸ hr)
          | exact d_rb (hij ▸ he) | exact d_rb (hij.symm ▸ he)
          | exact d_rc (hij ▸ he) | exact d_rc (hij.symm ▸ he)
          | exact d_rx (hij ▸ he) | exact d_rx (hij.symm ▸ he)
          | exact d_rp (hij ▸ he) | exact d_rp (hij.symm ▸ he)
          | exact d_rq (hij ▸ he) | exact d_rq (hij.symm ▸ he)
          | exact d_ry (hij ▸ he) | exact d_ry (hij.symm ▸ he)
          | exact d_rb (hij ▸ hf) | exact d_rb (hij.symm ▸ hf)
          | exact d_rc (hij ▸ hf) | exact d_rc (hij.symm ▸ hf)
          | exact d_rx (hij ▸ hf) | exact d_rx (hij.symm ▸ hf)
          | exact d_rp (hij ▸ hf) | exact d_rp (hij.symm ▸ hf)
          | exact d_rq (hij ▸ hf) | exact d_rq (hij.symm ▸ hf)
          | exact d_ry (hij ▸ hf) | exact d_ry (hij.symm ▸ hf)
          | exact her hij | exact her hij.symm
          | exact hfr hij | exact hfr hij.symm
          | exact hef hij | exact hef hij.symm
          | exact hbc hij | exact hbc hij.symm
          | exact hxp hij | exact hxp hij.symm
          | exact hqy hij | exact hqy hij.symm
          | exact hdisj_b hr he her.symm hrb hex hij | exact hdisj_b hr he her.symm hrb hex hij.symm
          | exact hdisj_b hr he her.symm hrb hep hij | exact hdisj_b hr he her.symm hrb hep hij.symm
          | exact hdisj_b hr hf hfr.symm hrb hfq hij | exact hdisj_b hr hf hfr.symm hrb hfq hij.symm
          | exact hdisj_b hr hf hfr.symm hrb hfy hij | exact hdisj_b hr hf hfr.symm hrb hfy hij.symm
          | exact hdisj_b hr he her.symm hrc hex hij | exact hdisj_b hr he her.symm hrc hex hij.symm
          | exact hdisj_b hr he her.symm hrc hep hij | exact hdisj_b hr he her.symm hrc hep hij.symm
          | exact hdisj_b hr hf hfr.symm hrc hfq hij | exact hdisj_b hr hf hfr.symm hrc hfq hij.symm
          | exact hdisj_b hr hf hfr.symm hrc hfy hij | exact hdisj_b hr hf hfr.symm hrc hfy hij.symm
          | exact hdisj_b he hf hef hex hfq hij | exact hdisj_b he hf hef hex hfq hij.symm
          | exact hdisj_b he hf hef hex hfy hij | exact hdisj_b he hf hef hex hfy hij.symm
          | exact hdisj_b he hf hef hep hfq hij | exact hdisj_b he hf hef hep hfq hij.symm
          | exact hdisj_b he hf hef hep hfy hij | exact hdisj_b he hf hef hep hfy hij.symm
          | exact hbc hij | exact hbc hij.symm | exact hxp hij | exact hxp hij.symm | exact hqy hij | exact hqy hij.symm
          | exact her hij | exact her hij.symm | exact hfr hij | exact hfr hij.symm | exact hef hij | exact hef hij.symm
    have hadj : ∀ i : Fin 9, G.Adj (v i) (v (i + 1)) := by
      intro i; fin_cases i <;> simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.reduceAdd]
      · exact hrb
      · exact hbx
      · exact hex.symm
      · exact hep
      · exact hpq
      · exact hfq.symm
      · exact hfy
      · exact hcy.symm
      · exact hrc.symm
    have hdeg_v : ∀ i : Fin 9, G.degree (v i) = 2 := by
      intro i; fin_cases i <;> simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      · exact hdr
      · exact hdb
      · exact hdx
      · exact hde
      · exact hdp
      · exact hdq
      · exact hdf2
      · exact hdy
      · exact hdc
    exact egirth_ne_eight_of_c9' hconn hinj hadj hdeg_v he8
  -- Case 2: deg(f) = k ≥ 3
  have hk_ge3 : 3 ≤ G.degree f := by
    have := hδ.trans (G.minDegree_le_degree f); omega
  -- Helper claim: for any such 9-cycle with d(r') = d(e') = 2 and d(f') ≥ 3,
  -- every t ∈ N(f') \ {q', y'} has a unique blocked degree-2 center h_t with N(h_t) = {u_t, v_t}, b' u_t, v_t t,
  -- AND the simultaneous exchange yields d(b') = d(f'), d(y') = 2, and d(v_t) = 2!
  have hclaim : ∀ {r' b' c' x' y' e' f' p' q' : V},
      r' ∈ D → e' ∈ D → f' ∈ D → e' ≠ r' → f' ≠ r' → e' ≠ f' →
      G.degree r' = 2 → G.degree e' = 2 → 3 ≤ G.degree f' →
      G.Adj r' b' → G.Adj r' c' → b' ≠ c' →
      G.Adj e' x' → G.Adj e' p' → x' ≠ p' →
      G.Adj f' q' → G.Adj f' y' → q' ≠ y' →
      G.Adj b' x' → G.Adj p' q' → G.Adj c' y' →
      G.degree y' = 2 ∧
      ∀ t : V, G.Adj f' t → t ≠ q' → t ≠ y' →
        ∃ h u v : V, h ∈ D ∧ h ≠ r' ∧ h ≠ e' ∧ h ≠ f' ∧
          G.degree h = 2 ∧ G.Adj h u ∧ G.Adj h v ∧ u ≠ v ∧ G.Adj b' u ∧ G.Adj v t ∧ G.degree v = 2 := by
    intro r' b' c' x' y' e' f' p' q' hr' he' hf' her' hfr' hef' hdr' hde' hkf'
      hrb' hrc' hbc' hex' hep' hxp' hfq' hfy' hqy' hbx' hpq' hcy'
    -- Step A: for every t ∈ N(f') \ {q', y'}, there is a unique blocked deg-2 center h_t
    have hex_ht : ∀ t : V, G.Adj f' t → t ≠ q' → t ≠ y' →
        ∃! h : V, h ∈ D ∧ h ≠ r' ∧ h ≠ e' ∧ h ≠ f' ∧
          ∃ u v : V, G.degree h = 2 ∧ G.Adj h u ∧ G.Adj h v ∧ u ≠ v ∧ G.Adj b' u ∧ G.Adj v t := by
      intro t hft htq hty
      let U : Set V := {r', e', f'}
      let T : Set V := {b', c', p', t}
      let S : Set V := (D \ U) ∪ T
      have hUsub : U ⊆ D := by rintro z (rfl | rfl | rfl) <;> assumption
      have hno_cross : ∀ {h₁ h₂ u₁ u₂ v₁ v₂ : V}, h₁ ∈ D → h₂ ∈ D → h₁ ≠ h₂ →
          G.Adj h₁ u₁ → G.Adj h₂ v₁ → G.Adj h₁ u₂ → G.Adj h₂ v₂ → G.Adj u₁ v₁ →
          (u₂ ≠ u₁ ∨ v₂ ≠ v₁) → ¬ G.Adj u₂ v₂ := by
        intro h₁ h₂ u₁ u₂ v₁ v₂ hh₁ hh₂ hne hu₁ hv₁ hu₂ hv₂ e₁ hne' e₂
        have heq := block_unique_edge' hg hD hh₁ hh₂ hne hu₁ hv₁ hu₂ hv₂ e₁ e₂
        exact hne'.elim (fun h => h heq.1.symm) (fun h => h heq.2.symm)
      have hb_not_D := effDom_not_mem_of_adj hD hr' hrb'
      have hc_not_D := effDom_not_mem_of_adj hD hr' hrc'
      have hp_not_D := effDom_not_mem_of_adj hD he' hep'
      have ht_not_D := effDom_not_mem_of_adj hD hf' hft
      have hbp : ¬ G.Adj b' p' := hno_cross hr' he' her'.symm hrb' hex' hrb' hep' hbx' (Or.inr hxp'.symm)
      have hct : ¬ G.Adj c' t := hno_cross hr' hf' hfr'.symm hrc' hfy' hrc' hft hcy' (Or.inr hty)
      have hpt : ¬ G.Adj p' t := hno_cross he' hf' hef' hep' hfq' hep' hft hpq' (Or.inr htq)
      have hbt : ¬ G.Adj b' t := hno_cross hr' hf' hfr'.symm hrc' hfy' hrb' hft hcy' (Or.inl hbc')
      have hcp : ¬ G.Adj c' p' := hno_cross hr' he' her'.symm hrb' hex' hrc' hep' hbx' (Or.inl hbc'.symm)
      have hTi : G.IsIndepSet T := by
        intro a ha b hv hab hadj
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        all_goals first
          | exact hab rfl | exact block_indep hg hrb' hrc' hadj | exact block_indep hg hrc' hrb' hadj
          | exact hbp hadj | exact hbp hadj.symm | exact hbt hadj | exact hbt hadj.symm
          | exact hcp hadj | exact hcp hadj.symm | exact hct hadj | exact hct hadj.symm
          | exact hpt hadj | exact hpt hadj.symm
      have hT_no_D : ∀ z ∈ T, ∀ h ∈ D \ U, ¬ G.Adj z h := by
        rintro z (rfl | rfl | rfl | rfl) h ⟨hhD, hhU⟩ hadj
        · exact hhU (Or.inl (effDom_uniq_adj hD hhD hr' hadj.symm hrb'))
        · exact hhU (Or.inl (effDom_uniq_adj hD hhD hr' hadj.symm hrc'))
        · exact hhU (Or.inr (Or.inl (effDom_uniq_adj hD hhD he' hadj.symm hep')))
        · exact hhU (Or.inr (Or.inr (effDom_uniq_adj hD hhD hf' hadj.symm hft)))
      have hSi : G.IsIndepSet S := by
        intro a ha b hv hab hadj
        rcases ha with ha | ha <;> rcases hv with hv | hv
        · exact hD.1 ha.1 hv.1 hab hadj
        · exact hT_no_D b hv a ha hadj.symm
        · exact hT_no_D a ha b hv hadj
        · exact hTi ha hv hab hadj
      have hSv : IsVeDominating G S := by
        apply veDom_of_non_dom_indep
        intro a ha b hv _ hab
        have hcls : ∀ w, (∀ s ∈ S, s ∉ closedNbhd G w) → G.Adj f' w ∧ w ≠ q' ∧ w ≠ y' ∧ w ≠ t := by
          intro w hw
          obtain ⟨d, hdD, hdw⟩ := hD.2.1 w
          by_cases hdU : d ∈ U
          · rcases hdU with rfl | rfl | rfl
            · rcases mem_closedNbhd_iff.mp hdw with rfl | hrw
              · exact absurd (by simp [closedNbhd, hrb']) (hw b' (Or.inr (Or.inl rfl)))
              · rcases eq_of_deg_two hdr' hrb' hrc' hbc' hrw.symm with rfl | rfl
                · exact absurd (by simp [closedNbhd]) (hw w (Or.inr (Or.inl rfl)))
                · exact absurd (by simp [closedNbhd]) (hw w (Or.inr (Or.inr (Or.inl rfl))))
            · rcases mem_closedNbhd_iff.mp hdw with rfl | hew
              · exact absurd (by simp [closedNbhd, hep']) (hw p' (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
              · rcases eq_of_deg_two hde' hex' hep' hxp' hew.symm with rfl | rfl
                · exact absurd (by simp [closedNbhd, hbx'.symm]) (hw b' (Or.inr (Or.inl rfl)))
                · exact absurd (by simp [closedNbhd]) (hw w (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            · rcases mem_closedNbhd_iff.mp hdw with rfl | hfw
              · exact absurd (by simp [closedNbhd, hft]) (hw t (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
              · refine ⟨hfw.symm, ?_, ?_, ?_⟩
                · rintro rfl; exact hw p' (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by simp [closedNbhd, hpq'.symm])
                · rintro rfl; exact hw c' (Or.inr (Or.inr (Or.inl rfl))) (by simp [closedNbhd, hcy'.symm])
                · rintro rfl; exact hw w (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (by simp [closedNbhd])
          · exact absurd hdw (hw d (Or.inl ⟨hdD, hdU⟩))
        exact block_indep hg (hcls a ha).1 (hcls b hv).1 hab
      have hTcard : T.ncard = 4 := by
        simp [T, hbc', hdisj_b hr' he' her'.symm hrb' hep', hdisj_b hr' hf' hfr'.symm hrb' hft,
              hdisj_b hr' he' her'.symm hrc' hep', hdisj_b hr' hf' hfr'.symm hrc' hft,
              hdisj_b he' hf' hef' hep' hft]
      have hUcard : U.ncard = 3 := by simp [U, her'.symm, hfr'.symm, hef']
      have hdisjST : Disjoint (D \ U) T := by
        rw [Set.disjoint_left]
        rintro z ⟨hzD, _⟩ (rfl | rfl | rfl | rfl)
        · exact hb_not_D hzD
        · exact hc_not_D hzD
        · exact hp_not_D hzD
        · exact ht_not_D hzD
      have hSgt : D.ncard < S.ncard := by
        rw [Set.ncard_union_eq hdisjST (Set.toFinite _) (Set.toFinite _),
            Set.ncard_diff hUsub (Set.toFinite _), hTcard, hUcard]
        have hle := Set.ncard_le_ncard hUsub (Set.toFinite D); rw [hUcard] at hle; omega
      -- None of b', c', p', t is redundant in S
      have hT_priv : ∀ z ∈ T, ¬ IsVeDominating G (S \ {z}) := by
        rintro z (rfl | rfl | rfl | rfl) hred
        · refine not_veDom_of_exists_priv ⟨z, x', hbx', veDom_of_mem_left (by simp [closedNbhd]), ?_⟩ hred
          intro w hwS hwb hdom
          rcases hwS with ⟨hwD, hwU⟩ | hwT
          · rcases hdom with h1 | h2
            · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hb_not_D (h ▸ hwD))
                (fun h => hwU (Or.inl (effDom_uniq_adj hD hwD hr' h.symm hrb')))
            · exact (mem_closedNbhd_iff.mp h2).elim (fun h => effDom_not_mem_of_adj hD he' hex' (h ▸ hwD))
                (fun h => hwU (Or.inr (Or.inl (effDom_uniq_adj hD hwD he' h.symm hex'))))
          · rcases hwT with rfl | rfl | rfl | rfl
            · exact hwb rfl
            · rcases hdom with h1 | h2
              · exact (mem_closedNbhd_iff.mp h1).elim hbc'.symm (block_indep hg hrb' hrc')
              · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b hr' he' her'.symm hrc' hex')
                  (fun h => hbc'.symm (block_unique_edge' hg hD hr' he' her'.symm hrc' hex' hrb' hex' h.symm hbx').1)
            · rcases hdom with h1 | h2
              · exact (mem_closedNbhd_iff.mp h1).elim (hdisj_b he' hr' her' hep' hrb') (fun h => hbp h)
              · exact (mem_closedNbhd_iff.mp h2).elim hxp'.symm (block_indep hg hex' hep')
            · rcases hdom with h1 | h2
              · exact (mem_closedNbhd_iff.mp h1).elim (hdisj_b hf' hr' hfr' hft hrb') (fun h => hbt h)
              · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b hf' he' hef'.symm hft hex') (fun h => by
                  exact no_c7 hg hrb' hbx' h hft.symm hfy' hcy'.symm hrc'.symm (by
                    have hrz : r' ≠ z := fun h' => hb_not_D (h' ▸ hr')
                    have hrx : r' ≠ x' := fun h' => effDom_not_mem_of_adj hD he' hex' (h' ▸ hr')
                    have hrw : r' ≠ w := fun h' => ht_not_D (h' ▸ hr')
                    have hry : r' ≠ y' := fun h' => effDom_not_mem_of_adj hD hf' hfy' (h' ▸ hr')
                    have hrc_ne : r' ≠ c' := hrc'.ne
                    have hzf : z ≠ f' := fun h' => hb_not_D (h' ▸ hf')
                    have hxf : x' ≠ f' := fun h' => effDom_not_mem_of_adj hD he' hex' (h' ▸ hf')
                    have hwf : w ≠ f' := hft.ne.symm
                    have hfy_ne : f' ≠ y' := hfy'.ne
                    have hfc : f' ≠ c' := fun h' => hc_not_D (h' ▸ hf')
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
                    exact ⟨⟨hrz, hrx, hrw, hfr'.symm, hry, hrc_ne⟩,
                           ⟨hbx'.ne, hdisj_b hr' hf' hfr'.symm hrb' hft, hzf, hdisj_b hr' hf' hfr'.symm hrb' hfy', hbc'⟩,
                           ⟨hdisj_b he' hf' hef' hex' hft, hxf, hdisj_b he' hf' hef' hex' hfy', (hdisj_b hr' he' her'.symm hrc' hex').symm⟩,
                           ⟨hwf, hty, (hdisj_b hr' hf' hfr'.symm hrc' hft).symm⟩,
                           ⟨hfy_ne, hfc⟩,
                           hcy'.ne.symm⟩))
        · refine not_veDom_of_exists_priv ⟨z, y', hcy', veDom_of_mem_left (by simp [closedNbhd]), ?_⟩ hred
          intro w hwS hwc hdom
          rcases hwS with ⟨hwD, hwU⟩ | hwT
          · rcases hdom with h1 | h2
            · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hc_not_D (h ▸ hwD))
                (fun h => hwU (Or.inl (effDom_uniq_adj hD hwD hr' h.symm hrc')))
            · exact (mem_closedNbhd_iff.mp h2).elim (fun h => effDom_not_mem_of_adj hD hf' hfy' (h ▸ hwD))
                (fun h => hwU (Or.inr (Or.inr (effDom_uniq_adj hD hwD hf' h.symm hfy'))))
          · rcases hwT with rfl | rfl | rfl | rfl
            · rcases hdom with h1 | h2
              · exact (mem_closedNbhd_iff.mp h1).elim hbc' (block_indep hg hrc' hrb')
              · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b hr' hf' hfr'.symm hrb' hfy')
                  (fun h => hbc' (block_unique_edge' hg hD hr' hf' hfr'.symm hrb' hfy' hrc' hfy' h.symm hcy').1)
            · exact hwc rfl
            · rcases hdom with h1 | h2
              · exact (mem_closedNbhd_iff.mp h1).elim (hdisj_b he' hr' her' hep' hrc') (fun h => hcp h)
              · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b he' hf' hef' hep' hfy') (fun h => by
                  exact no_c7 hg hrc' hcy' h hep'.symm hex' hbx'.symm hrb'.symm (by
                    have hrz : r' ≠ z := fun h' => hc_not_D (h' ▸ hr')
                    have hry : r' ≠ y' := fun h' => effDom_not_mem_of_adj hD hf' hfy' (h' ▸ hr')
                    have hrw : r' ≠ w := fun h' => hp_not_D (h' ▸ hr')
                    have hrx : r' ≠ x' := fun h' => effDom_not_mem_of_adj hD he' hex' (h' ▸ hr')
                    have hrb_ne : r' ≠ b' := hrb'.ne
                    have hze : z ≠ e' := fun h' => hc_not_D (h' ▸ he')
                    have hye : y' ≠ e' := fun h' => effDom_not_mem_of_adj hD hf' hfy' (h' ▸ he')
                    have hwe : w ≠ e' := hep'.ne.symm
                    have hex_ne : e' ≠ x' := hex'.ne
                    have heb : e' ≠ b' := fun h' => hb_not_D (h' ▸ he')
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
                    exact ⟨⟨hrz, hry, hrw, her'.symm, hrx, hrb_ne⟩,
                           ⟨hcy'.ne, hdisj_b hr' he' her'.symm hrc' hep', hze, hdisj_b hr' he' her'.symm hrc' hex', hbc'.symm⟩,
                           ⟨hdisj_b hf' he' hef'.symm hfy' hep', hye, hdisj_b hf' he' hef'.symm hfy' hex', (hdisj_b hr' hf' hfr'.symm hrb' hfy').symm⟩,
                           ⟨hwe, hxp'.symm, (hdisj_b hr' he' her'.symm hrb' hep').symm⟩,
                           ⟨hex_ne, heb⟩,
                           hbx'.ne.symm⟩))
            · rcases hdom with h1 | h2
              · exact (mem_closedNbhd_iff.mp h1).elim (hdisj_b hf' hr' hfr' hft hrc') (fun h => hct h)
              · exact (mem_closedNbhd_iff.mp h2).elim hty (block_indep hg hfy' hft)
        · refine not_veDom_of_exists_priv ⟨e', z, hep', veDom_of_mem_right (by simp [closedNbhd]), ?_⟩ hred
          intro w hwS hwp hdom
          rcases hwS with ⟨hwD, hwU⟩ | hwT
          · rcases hdom with h1 | h2
            · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hwU (Or.inr (Or.inl h)))
                (fun h => hD.1 he' hwD (fun h' => hwU (Or.inr (Or.inl h'.symm))) h)
            · exact (mem_closedNbhd_iff.mp h2).elim (fun h => hp_not_D (h ▸ hwD))
                (fun h => hwU (Or.inr (Or.inl (effDom_uniq_adj hD hwD he' h.symm hep'))))
          · rcases hwT with rfl | rfl | rfl | rfl
            · rcases hdom with h1 | h2
              · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hb_not_D (h ▸ he')) (fun h => her' (effDom_uniq_adj hD he' hr' h hrb'))
              · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b hr' he' her'.symm hrb' hep') (fun h => hbp h.symm)
            · rcases hdom with h1 | h2
              · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hc_not_D (h ▸ he')) (fun h => her' (effDom_uniq_adj hD he' hr' h hrc'))
              · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b hr' he' her'.symm hrc' hep') (fun h => hcp h.symm)
            · exact hwp rfl
            · rcases hdom with h1 | h2
              · exact (mem_closedNbhd_iff.mp h1).elim (fun h => ht_not_D (h ▸ he')) (fun h => hef' (effDom_uniq_adj hD he' hf' h hft))
              · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b hf' he' hef'.symm hft hep') (fun h => hpt h)
        · refine not_veDom_of_exists_priv ⟨f', z, hft, veDom_of_mem_right (by simp [closedNbhd]), ?_⟩ hred
          intro w hwS hwt hdom
          rcases hwS with ⟨hwD, hwU⟩ | hwT
          · rcases hdom with h1 | h2
            · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hwU (Or.inr (Or.inr h)))
                (fun h => hD.1 hf' hwD (fun h' => hwU (Or.inr (Or.inr h'.symm))) h)
            · exact (mem_closedNbhd_iff.mp h2).elim (fun h => ht_not_D (h ▸ hwD))
                (fun h => hwU (Or.inr (Or.inr (effDom_uniq_adj hD hwD hf' h.symm hft))))
          · rcases hwT with rfl | rfl | rfl | rfl
            · rcases hdom with h1 | h2
              · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hb_not_D (h ▸ hf')) (fun h => hfr' (effDom_uniq_adj hD hf' hr' h hrb'))
              · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b hr' hf' hfr'.symm hrb' hft) (fun h => hbt h.symm)
            · rcases hdom with h1 | h2
              · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hc_not_D (h ▸ hf')) (fun h => hfr' (effDom_uniq_adj hD hf' hr' h hrc'))
              · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b hr' hf' hfr'.symm hrc' hft) (fun h => hct h.symm)
            · rcases hdom with h1 | h2
              · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hp_not_D (h ▸ hf')) (fun h => hef'.symm (effDom_uniq_adj hD hf' he' h hep'))
              · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b he' hf' hef' hep' hft) (fun h => hpt h.symm)
            · exact hwt rfl
      -- Characterization of a blocked center h ∈ D \ U: |N(h)| = 2, N(h) = {u, v}, b' u, v t
      have hblocked_char : ∀ h ∈ D \ U, IsVeDominating G (S \ {h}) →
          ∃ u v : V, G.degree h = 2 ∧ G.Adj h u ∧ G.Adj h v ∧ u ≠ v ∧ G.Adj b' u ∧ G.Adj v t := by
        rintro h ⟨hhD, hhU⟩ hred
        have hhr : h ≠ r' := fun h1 => hhU (Or.inl h1)
        have hhe : h ≠ e' := fun h1 => hhU (Or.inr (Or.inl h1))
        have hhf : h ≠ f' := fun h1 => hhU (Or.inr (Or.inr h1))
        have hall : ∀ u : V, G.Adj h u → ∃ z ∈ T, G.Adj z u := by
          intro u hhu
          by_contra hnu; push Not at hnu
          refine not_veDom_of_exists_priv ⟨h, u, hhu, veDom_of_mem_left (by simp [closedNbhd]), ?_⟩ hred
          intro w hwS hwh hdom
          rcases hwS with ⟨hwD, _⟩ | hwT
          · rcases hdom with h1 | h2
            · exact (mem_closedNbhd_iff.mp h1).elim hwh (fun h1 => hD.1 hhD hwD hwh.symm h1)
            · exact (mem_closedNbhd_iff.mp h2).elim (fun h2 => effDom_not_mem_of_adj hD hhD hhu (h2 ▸ hwD))
                (fun h2 => hwh (effDom_uniq_adj hD hwD hhD h2.symm hhu))
          · rcases hdom with h1 | h2
            · exact (mem_closedNbhd_iff.mp h1).elim (fun h1 => by rcases hwT with rfl | rfl | rfl | rfl <;> contradiction)
                (fun h1 => hT_no_D w hwT h ⟨hhD, hhU⟩ h1.symm)
            · exact (mem_closedNbhd_iff.mp h2).elim (fun h2 => by
                rcases hwT with rfl | rfl | rfl | rfl
                · exact hdisj_b hr' hhD hhr.symm hrb' hhu h2
                · exact hdisj_b hr' hhD hhr.symm hrc' hhu h2
                · exact hdisj_b he' hhD hhe.symm hep' hhu h2
                · exact hdisj_b hf' hhD hhf.symm hft hhu h2)
                (fun h2 => hnu w hwT h2.symm)
        -- Forbidden pairs in N(h)
        have hno_bp : ∀ u v : V, G.Adj h u → G.Adj h v → G.Adj b' u → G.Adj p' v → False := by
          intro u v hhu hhv hbu hpv
          by_cases huv : u = v
          · subst huv
            exact no_c5 hg hbx' hex'.symm hep' hpv hbu.symm (by
              have huD := effDom_not_mem_of_adj hD hhD hhu
              have hbe : b' ≠ e' := fun h' => hb_not_D (h' ▸ he')
              have heu : e' ≠ u := fun h' => huD (h' ▸ he')
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
              exact ⟨⟨hbx'.ne, hbe, hdisj_b hr' he' her'.symm hrb' hep', hbu.ne⟩,
                     ⟨hex'.ne.symm, hxp', hdisj_b he' hhD hhe.symm hex' hhu⟩,
                     ⟨hep'.ne, heu⟩,
                     hpv.ne⟩)
          · exact no_c7 hg hbx' hex'.symm hep' hpv hhv.symm hhu hbu.symm (by
              have huD := effDom_not_mem_of_adj hD hhD hhu
              have hvD := effDom_not_mem_of_adj hD hhD hhv
              have hbe : b' ≠ e' := fun h' => hb_not_D (h' ▸ he')
              have hbh : b' ≠ h := fun h' => hb_not_D (h' ▸ hhD)
              have hxh : x' ≠ h := fun h' => effDom_not_mem_of_adj hD he' hex' (h' ▸ hhD)
              have hph : p' ≠ h := fun h' => hp_not_D (h' ▸ hhD)
              have heu : e' ≠ u := fun h' => huD (h' ▸ he')
              have hev : e' ≠ v := fun h' => hvD (h' ▸ he')
              have hhu_ne : h ≠ u := fun h' => huD (h' ▸ hhD)
              have hhv_ne : h ≠ v := fun h' => hvD (h' ▸ hhD)
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
              exact ⟨⟨hbx'.ne, hbe, hdisj_b hr' he' her'.symm hrb' hep', hdisj_b hr' hhD hhr.symm hrb' hhv, hbh, hbu.ne⟩,
                     ⟨hex'.ne.symm, hxp', hdisj_b he' hhD hhe.symm hex' hhv, hxh, hdisj_b he' hhD hhe.symm hex' hhu⟩,
                     ⟨hep'.ne, hev, hhe.symm, heu⟩,
                     ⟨hpv.ne, hph, hdisj_b he' hhD hhe.symm hep' hhu⟩,
                     ⟨hhv_ne.symm, Ne.symm huv⟩,
                     hhu_ne⟩)
        have hno_ct : ∀ u v : V, G.Adj h u → G.Adj h v → G.Adj c' u → G.Adj t v → False := by
          intro u v hhu hhv hcu htv
          by_cases huv : u = v
          · subst huv
            exact no_c5 hg hcy' hfy'.symm hft htv hcu.symm (by
              have huD := effDom_not_mem_of_adj hD hhD hhu
              have hcf : c' ≠ f' := fun h' => hc_not_D (h' ▸ hf')
              have hfu : f' ≠ u := fun h' => huD (h' ▸ hf')
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
              exact ⟨⟨hcy'.ne, hcf, hdisj_b hr' hf' hfr'.symm hrc' hft, hcu.ne⟩,
                     ⟨hfy'.ne.symm, hty.symm, hdisj_b hf' hhD hhf.symm hfy' hhu⟩,
                     ⟨hft.ne, hfu⟩,
                     htv.ne⟩)
          · exact no_c7 hg hcy' hfy'.symm hft htv hhv.symm hhu hcu.symm (by
              have huD := effDom_not_mem_of_adj hD hhD hhu
              have hvD := effDom_not_mem_of_adj hD hhD hhv
              have hcf : c' ≠ f' := fun h' => hc_not_D (h' ▸ hf')
              have hch : c' ≠ h := fun h' => hc_not_D (h' ▸ hhD)
              have hyh : y' ≠ h := fun h' => effDom_not_mem_of_adj hD hf' hfy' (h' ▸ hhD)
              have hth : t ≠ h := fun h' => ht_not_D (h' ▸ hhD)
              have hfu : f' ≠ u := fun h' => huD (h' ▸ hf')
              have hfv : f' ≠ v := fun h' => hvD (h' ▸ hf')
              have hhu_ne : h ≠ u := fun h' => huD (h' ▸ hhD)
              have hhv_ne : h ≠ v := fun h' => hvD (h' ▸ hhD)
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
              exact ⟨⟨hcy'.ne, hcf, hdisj_b hr' hf' hfr'.symm hrc' hft, hdisj_b hr' hhD hhr.symm hrc' hhv, hch, hcu.ne⟩,
                     ⟨hfy'.ne.symm, hty.symm, hdisj_b hf' hhD hhf.symm hfy' hhv, hyh, hdisj_b hf' hhD hhf.symm hfy' hhu⟩,
                     ⟨hft.ne, hfv, hhf.symm, hfu⟩,
                     ⟨htv.ne, hth, hdisj_b hf' hhD hhf.symm hft hhu⟩,
                     ⟨hhv_ne.symm, Ne.symm huv⟩,
                     hhu_ne⟩)
        have hno_pt : ∀ u v : V, G.Adj h u → G.Adj h v → G.Adj p' u → G.Adj t v → False := by
          intro u v hhu hhv hpu htv
          by_cases huv : u = v
          · subst huv
            exact no_c5 hg hpq' hfq'.symm hft htv hpu.symm (by
              have huD := effDom_not_mem_of_adj hD hhD hhu
              have hpf : p' ≠ f' := fun h' => hp_not_D (h' ▸ hf')
              have hfu : f' ≠ u := fun h' => huD (h' ▸ hf')
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
              exact ⟨⟨hpq'.ne, hpf, hdisj_b he' hf' hef' hep' hft, hpu.ne⟩,
                     ⟨hfq'.ne.symm, htq.symm, hdisj_b hf' hhD hhf.symm hfq' hhu⟩,
                     ⟨hft.ne, hfu⟩,
                     htv.ne⟩)
          · exact no_c7 hg hpq' hfq'.symm hft htv hhv.symm hhu hpu.symm (by
              have huD := effDom_not_mem_of_adj hD hhD hhu
              have hvD := effDom_not_mem_of_adj hD hhD hhv
              have hpf : p' ≠ f' := fun h' => hp_not_D (h' ▸ hf')
              have hph : p' ≠ h := fun h' => hp_not_D (h' ▸ hhD)
              have hqh : q' ≠ h := fun h' => effDom_not_mem_of_adj hD hf' hfq' (h' ▸ hhD)
              have hth : t ≠ h := fun h' => ht_not_D (h' ▸ hhD)
              have hfu : f' ≠ u := fun h' => huD (h' ▸ hf')
              have hfv : f' ≠ v := fun h' => hvD (h' ▸ hf')
              have hhu_ne : h ≠ u := fun h' => huD (h' ▸ hhD)
              have hhv_ne : h ≠ v := fun h' => hvD (h' ▸ hhD)
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
              exact ⟨⟨hpq'.ne, hpf, hdisj_b he' hf' hef' hep' hft, hdisj_b he' hhD hhe.symm hep' hhv, hph, hpu.ne⟩,
                     ⟨hfq'.ne.symm, htq.symm, hdisj_b hf' hhD hhf.symm hfq' hhv, hqh, hdisj_b hf' hhD hhf.symm hfq' hhu⟩,
                     ⟨hft.ne, hfv, hhf.symm, hfu⟩,
                     ⟨htv.ne, hth, hdisj_b hf' hhD hhf.symm hft hhu⟩,
                     ⟨hhv_ne.symm, Ne.symm huv⟩,
                     hhu_ne⟩)
        obtain ⟨u, hhu, _⟩ := exists_other_nbr hδ h h
        obtain ⟨v, hhv, hvu⟩ := exists_other_nbr hδ h u
        obtain ⟨z₁, hz₁T, hz₁u⟩ := hall u hhu
        obtain ⟨z₂, hz₂T, hz₂v⟩ := hall v hhv
        have hz₁₂ : (z₁ = b' ∧ z₂ = t) ∨ (z₁ = t ∧ z₂ = b') ∨ (z₁ = c' ∧ z₂ = p') ∨ (z₁ = p' ∧ z₂ = c') := by
          rcases hz₁T with rfl | rfl | rfl | rfl <;> rcases hz₂T with rfl | rfl | rfl | rfl
          · exact absurd (block_unique_edge' hg hD hr' hhD hhr.symm hrb' hhu hrb' hhv hz₁u hz₂v).2 hvu.symm
          · exact absurd (block_unique_edge' hg hD hr' hhD hhr.symm hrb' hhu hrc' hhv hz₁u hz₂v).2 hvu.symm
          · exact False.elim (hno_bp u v hhu hhv hz₁u hz₂v)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact absurd (block_unique_edge' hg hD hr' hhD hhr.symm hrc' hhu hrb' hhv hz₁u hz₂v).2 hvu.symm
          · exact absurd (block_unique_edge' hg hD hr' hhD hhr.symm hrc' hhu hrc' hhv hz₁u hz₂v).2 hvu.symm
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact False.elim (hno_ct u v hhu hhv hz₁u hz₂v)
          · exact False.elim (hno_bp v u hhv hhu hz₂v hz₁u)
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · exact absurd (block_unique_edge' hg hD he' hhD hhe.symm hep' hhu hep' hhv hz₁u hz₂v).2 hvu.symm
          · exact False.elim (hno_pt u v hhu hhv hz₁u hz₂v)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact False.elim (hno_ct v u hhv hhu hz₂v hz₁u)
          · exact False.elim (hno_pt v u hhv hhu hz₂v hz₁u)
          · exact absurd (block_unique_edge' hg hD hf' hhD hhf.symm hft hhu hft hhv hz₁u hz₂v).2 hvu.symm
        -- Extract degree = 2 first (every w ∈ N(h) must be u or v)
        have hdeg_h : G.degree h = 2 := by
          have hsub : G.neighborSet h ⊆ {u, v} := by
            intro w hhw
            obtain ⟨z, hzT, hzw⟩ := hall w hhw
            rcases hz₁₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hzT with rfl | rfl | rfl | rfl
              · exact Or.inl (block_unique_edge' hg hD hr' hhD hhr.symm hrb' hhw hrb' hhu hzw hz₁u).2
              · exact Or.inl (block_unique_edge' hg hD hr' hhD hhr.symm hrc' hhw hrb' hhu hzw hz₁u).2
              · exact False.elim (hno_bp u w hhu hhw hz₁u hzw)
              · exact Or.inr (block_unique_edge' hg hD hf' hhD hhf.symm hft hhw hft hhv hzw hz₂v).2
            · rcases hzT with rfl | rfl | rfl | rfl
              · exact Or.inr (block_unique_edge' hg hD hr' hhD hhr.symm hrb' hhw hrb' hhv hzw hz₂v).2
              · exact Or.inr (block_unique_edge' hg hD hr' hhD hhr.symm hrc' hhw hrb' hhv hzw hz₂v).2
              · exact False.elim (hno_bp v w hhv hhw hz₂v hzw)
              · exact Or.inl (block_unique_edge' hg hD hf' hhD hhf.symm hft hhw hft hhu hzw hz₁u).2
            · rcases hzT with rfl | rfl | rfl | rfl
              · exact Or.inl (block_unique_edge' hg hD hr' hhD hhr.symm hrb' hhw hrc' hhu hzw hz₁u).2
              · exact Or.inl (block_unique_edge' hg hD hr' hhD hhr.symm hrc' hhw hrc' hhu hzw hz₁u).2
              · exact Or.inr (block_unique_edge' hg hD he' hhD hhe.symm hep' hhw hep' hhv hzw hz₂v).2
              · exact False.elim (hno_ct u w hhu hhw hz₁u hzw)
            · rcases hzT with rfl | rfl | rfl | rfl
              · exact Or.inr (block_unique_edge' hg hD hr' hhD hhr.symm hrb' hhw hrc' hhv hzw hz₂v).2
              · exact Or.inr (block_unique_edge' hg hD hr' hhD hhr.symm hrc' hhw hrc' hhv hzw hz₂v).2
              · exact Or.inl (block_unique_edge' hg hD he' hhD hhe.symm hep' hhw hep' hhu hzw hz₁u).2
              · exact False.elim (hno_ct v w hhv hhw hz₂v hzw)
          have hle : (G.neighborSet h).ncard ≤ 2 :=
            (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_pair hvu.symm])
          rw [deg_eq_neighborSet_ncard] at hle
          have hge := hδ.trans (G.minDegree_le_degree h); omega
        -- Kill the girth-8 obstruction {c', p'} using S' = (D \ {r', e', f', h}) ∪ {b', v, y'} of size |D| - 1!
        have hkill_cp : ∀ a₁ a₂ : V, G.degree h = 2 → G.Adj h a₁ → G.Adj h a₂ → a₁ ≠ a₂ →
            G.Adj c' a₁ → G.Adj p' a₂ → False := by
          intro a₁ a₂ hdh ha₁ ha₂ ha12 hca1 hpa2
          let U' : Set V := {r', e', f', h}
          let S' : Set V := (D \ U') ∪ {b', a₂, y'}
          have ha2_not_D := effDom_not_mem_of_adj hD hhD ha₂
          have hy_not_D := effDom_not_mem_of_adj hD hf' hfy'
          have hba2 : ¬ G.Adj b' a₂ := fun hadj =>
            no_c5 hg hbx' hex'.symm hep' hpa2 hadj.symm (by
              have hbe : b' ≠ e' := fun h' => hb_not_D (h' ▸ he')
              have hea2 : e' ≠ a₂ := fun h' => ha2_not_D (h' ▸ he')
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
              exact ⟨⟨hbx'.ne, hbe, hdisj_b hr' he' her'.symm hrb' hep', hadj.ne⟩,
                     ⟨hex'.ne.symm, hxp', hdisj_b he' hhD hhe.symm hex' ha₂⟩,
                     ⟨hep'.ne, hea2⟩,
                     hpa2.ne⟩)
          have hby' : ¬ G.Adj b' y' := hno_cross hr' hf' hfr'.symm hrc' hfy' hrb' hfy' hcy' (Or.inl hbc')
          have ha2y : ¬ G.Adj a₂ y' := fun hadj =>
            no_c5 hg hpa2 hadj hfy'.symm hfq' hpq'.symm (by
              have hpf : p' ≠ f' := fun h' => hp_not_D (h' ▸ hf')
              have ha2f : a₂ ≠ f' := fun h' => ha2_not_D (h' ▸ hf')
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
              exact ⟨⟨hpa2.ne, hdisj_b he' hf' hef' hep' hfy', hpf, hpq'.ne⟩,
                     ⟨hadj.ne, ha2f, hdisj_b hhD hf' hhf ha₂ hfq'⟩,
                     ⟨hfy'.ne.symm, hqy'.symm⟩,
                     hfq'.ne⟩)
          have hS'i : G.IsIndepSet S' := by
            intro s₁ hs₁ s₂ hs₂ hne hadj
            rcases hs₁ with ⟨hs₁D, hs₁U⟩ | hs₁T <;> rcases hs₂ with ⟨hs₂D, hs₂U⟩ | hs₂T
            · exact hD.1 hs₁D hs₂D hne hadj
            · rcases hs₂T with rfl | rfl | rfl
              · exact hs₁U (Or.inl (effDom_uniq_adj hD hs₁D hr' hadj hrb'))
              · exact hs₁U (Or.inr (Or.inr (Or.inr (effDom_uniq_adj hD hs₁D hhD hadj ha₂))))
              · exact hs₁U (Or.inr (Or.inr (Or.inl (effDom_uniq_adj hD hs₁D hf' hadj hfy'))))
            · rcases hs₁T with rfl | rfl | rfl
              · exact hs₂U (Or.inl (effDom_uniq_adj hD hs₂D hr' hadj.symm hrb'))
              · exact hs₂U (Or.inr (Or.inr (Or.inr (effDom_uniq_adj hD hs₂D hhD hadj.symm ha₂))))
              · exact hs₂U (Or.inr (Or.inr (Or.inl (effDom_uniq_adj hD hs₂D hf' hadj.symm hfy'))))
            · rcases hs₁T with rfl | rfl | rfl <;> rcases hs₂T with rfl | rfl | rfl
              all_goals first
                | exact hne rfl | exact hba2 hadj | exact hba2 hadj.symm
                | exact hby' hadj | exact hby' hadj.symm | exact ha2y hadj | exact ha2y hadj.symm
          have hS'v : IsVeDominating G S' := by
            apply veDom_of_non_dom_indep
            intro w₁ hw₁ w₂ hw₂ _ hadj
            have hcls : ∀ w, (∀ s ∈ S', s ∉ closedNbhd G w) →
                w = e' ∨ w = a₁ ∨ (G.Adj f' w ∧ w ≠ y') := by
              intro w hw
              obtain ⟨d, hdD, hdw⟩ := hD.2.1 w
              by_cases hdU : d ∈ U'
              · rcases hdU with rfl | rfl | rfl | rfl
                · rcases mem_closedNbhd_iff.mp hdw with hw_eq | hrw
                  · exact absurd (by rw [← hw_eq]; simp [closedNbhd, hrb']) (hw b' (Or.inr (Or.inl rfl)))
                  · rcases eq_of_deg_two hdr' hrb' hrc' hbc' hrw.symm with hw_eq | hw_eq
                    · exact absurd (by simp [closedNbhd, hw_eq]) (hw b' (Or.inr (Or.inl rfl)))
                    · exact absurd (by simp [closedNbhd, hw_eq, hcy']) (hw y' (Or.inr (Or.inr (Or.inr rfl))))
                · rcases mem_closedNbhd_iff.mp hdw with rfl | hew
                  · exact Or.inl rfl
                  · rcases eq_of_deg_two hde' hex' hep' hxp' hew.symm with hw_eq | hw_eq
                    · exact absurd (by simp [closedNbhd, hw_eq, hbx'.symm]) (hw b' (Or.inr (Or.inl rfl)))
                    · exact absurd (by simp [closedNbhd, hw_eq, hpa2]) (hw a₂ (Or.inr (Or.inr (Or.inl rfl))))
                · rcases mem_closedNbhd_iff.mp hdw with hw_eq | hfw
                  · exact absurd (by rw [← hw_eq]; simp [closedNbhd, hfy']) (hw y' (Or.inr (Or.inr (Or.inr rfl))))
                  · exact Or.inr (Or.inr ⟨hfw.symm, fun h' => hw y' (Or.inr (Or.inr (Or.inr rfl))) (by simp [closedNbhd, h'])⟩)
                · rcases mem_closedNbhd_iff.mp hdw with hw_eq | hhw
                  · exact absurd (by rw [← hw_eq]; simp [closedNbhd, ha₂]) (hw a₂ (Or.inr (Or.inr (Or.inl rfl))))
                  · rcases eq_of_deg_two hdh ha₁ ha₂ ha12 hhw.symm with hw_eq | hw_eq
                    · exact Or.inr (Or.inl hw_eq)
                    · exact absurd (by simp [closedNbhd, hw_eq]) (hw a₂ (Or.inr (Or.inr (Or.inl rfl))))
              · exact absurd hdw (hw d (Or.inl ⟨hdD, hdU⟩))
            rcases hcls w₁ hw₁ with rfl | rfl | ⟨hfw₁, hw₁y⟩ <;> rcases hcls w₂ hw₂ with rfl | rfl | ⟨hfw₂, hw₂y⟩
            · exact G.loopless.irrefl _ hadj
            · exact hhe (effDom_uniq_adj hD hhD he' ha₁ hadj)
            · exact hef' (effDom_uniq_adj hD he' hf' hadj hfw₂)
            · exact hhe (effDom_uniq_adj hD hhD he' ha₁ hadj.symm)
            · exact G.loopless.irrefl _ hadj
            · exact no_c5 hg hca1 hadj hfw₂.symm hfy' hcy'.symm (by
                have hcf : c' ≠ f' := fun h' => hc_not_D (h' ▸ hf')
                have ha1f : w₁ ≠ f' := fun h' => effDom_not_mem_of_adj hD hhD ha₁ (h' ▸ hf')
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
                exact ⟨⟨hca1.ne, hdisj_b hr' hf' hfr'.symm hrc' hfw₂, hcf, hdisj_b hr' hf' hfr'.symm hrc' hfy'⟩,
                       ⟨hadj.ne, ha1f, hdisj_b hhD hf' hhf ha₁ hfy'⟩,
                       ⟨hfw₂.ne.symm, hw₂y⟩,
                       hfy'.ne⟩)
            · exact hef'.symm (effDom_uniq_adj hD hf' he' hfw₁ hadj.symm)
            · exact no_c5 hg hca1 hadj.symm hfw₁.symm hfy' hcy'.symm (by
                have hcf : c' ≠ f' := fun h' => hc_not_D (h' ▸ hf')
                have ha1f : w₂ ≠ f' := fun h' => effDom_not_mem_of_adj hD hhD ha₁ (h' ▸ hf')
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
                exact ⟨⟨hca1.ne, hdisj_b hr' hf' hfr'.symm hrc' hfw₁, hcf, hdisj_b hr' hf' hfr'.symm hrc' hfy'⟩,
                       ⟨hadj.ne.symm, ha1f, hdisj_b hhD hf' hhf ha₁ hfy'⟩,
                       ⟨hfw₁.ne.symm, hw₁y⟩,
                       hfy'.ne⟩)
            · exact block_indep hg hfw₁ hfw₂ hadj
          have hU'sub : U' ⊆ D := by rintro z (rfl | rfl | rfl | rfl) <;> assumption
          have hU'card : U'.ncard = 4 := by
            simp [U', her'.symm, hfr'.symm, hhr.symm, hef', hhe.symm, hhf.symm]
          have hdisj' : Disjoint (D \ U') ({b', a₂, y'} : Set V) := by
            rw [Set.disjoint_left]; rintro z ⟨hzD, _⟩ (rfl | rfl | rfl) <;> contradiction
          have h3card : ({b', a₂, y'} : Set V).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem (by simp [hdisj_b hr' hhD hhr.symm hrb' ha₂, hdisj_b hr' hf' hfr'.symm hrb' hfy']),
                Set.ncard_pair (hdisj_b hhD hf' hhf ha₂ hfy')]
          have hS'lt : S'.ncard < D.ncard := by
            rw [Set.ncard_union_eq hdisj' (Set.toFinite _) (Set.toFinite _),
                Set.ncard_diff hU'sub (Set.toFinite _), hU'card, h3card]
            have hle := Set.ncard_le_ncard hU'sub (Set.toFinite D); rw [hU'card] at hle; omega
          exact wvc_not_veDom_of_lt hwvc hD.1 hDm hS'i hS'lt hS'v
        rcases hz₁₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨u, v, hdeg_h, hhu, hhv, hvu.symm, hz₁u, hz₂v.symm⟩
        · exact ⟨v, u, hdeg_h, hhv, hhu, hvu, hz₂v, hz₁u.symm⟩
        · exact False.elim (hkill_cp u v hdeg_h hhu hhv hvu.symm hz₁u hz₂v)
        · exact False.elim (hkill_cp v u hdeg_h hhv hhu hvu hz₂v hz₁u)
      -- Existence of at least one blocked center
      have hex : ∃ h, h ∈ D ∧ h ≠ r' ∧ h ≠ e' ∧ h ≠ f' ∧
          ∃ u v : V, G.degree h = 2 ∧ G.Adj h u ∧ G.Adj h v ∧ u ≠ v ∧ G.Adj b' u ∧ G.Adj v t := by
        obtain ⟨h, hhS, hhred⟩ := wvc_exists_redundant_of_gt hwvc hD.1 hDm hSi hSv hSgt
        rcases hhS with ⟨hhD, hhU⟩ | hhT
        · exact ⟨h, hhD, fun h1 => hhU (Or.inl h1), fun h1 => hhU (Or.inr (Or.inl h1)),
                 fun h1 => hhU (Or.inr (Or.inr h1)), hblocked_char h ⟨hhD, hhU⟩ hhred⟩
        · exact absurd hhred (hT_priv h hhT)
      -- Uniqueness: two distinct blocked centers h₁, h₂ yield S' = (D \ {r', f', h₁, h₂}) ∪ {b', y', t} of size |D| - 1!
      obtain ⟨h₀, hh₀D, hh₀r, hh₀e, hh₀f, u₀, v₀, hdh₀, hh₀u₀, hh₀v₀, huv₀, hbu₀, hvt₀⟩ := hex
      refine ⟨h₀, ⟨hh₀D, hh₀r, hh₀e, hh₀f, u₀, v₀, hdh₀, hh₀u₀, hh₀v₀, huv₀, hbu₀, hvt₀⟩, ?_⟩
      rintro h₁ ⟨hh₁D, hh₁r, hh₁e, hh₁f, u₁, v₁, hdh₁, hh₁u₁, hh₁v₁, huv₁, hbu₁, hvt₁⟩
      by_contra hne
      let U' : Set V := {r', f', h₀, h₁}
      let S' : Set V := (D \ U') ∪ {b', y', t}
      have hU'sub : U' ⊆ D := by rintro z (rfl | rfl | rfl | rfl) <;> assumption
      have hU'card : U'.ncard = 4 := by
        have : ({r', f', h₀, h₁} : Set V).ncard = 4 := by
          rw [Set.ncard_insert_of_notMem (by simp [hfr'.symm, hh₀r.symm, hh₁r.symm]),
              Set.ncard_insert_of_notMem (by simp [hh₀f.symm, hh₁f.symm]),
              Set.ncard_pair (Ne.symm hne)]
        exact this
      have hby' : ¬ G.Adj b' y' := hno_cross hr' hf' hfr'.symm hrc' hfy' hrb' hfy' hcy' (Or.inl hbc')
      have hS'i : G.IsIndepSet S' := by
        intro s₁ hs₁ s₂ hs₂ hne' hadj
        rcases hs₁ with ⟨hs₁D, hs₁U⟩ | hs₁T <;> rcases hs₂ with ⟨hs₂D, hs₂U⟩ | hs₂T
        · exact hD.1 hs₁D hs₂D hne' hadj
        · rcases hs₂T with rfl | rfl | rfl
          · exact hs₁U (Or.inl (effDom_uniq_adj hD hs₁D hr' hadj hrb'))
          · exact hs₁U (Or.inr (Or.inl (effDom_uniq_adj hD hs₁D hf' hadj hfy')))
          · exact hs₁U (Or.inr (Or.inl (effDom_uniq_adj hD hs₁D hf' hadj hft)))
        · rcases hs₁T with rfl | rfl | rfl
          · exact hs₂U (Or.inl (effDom_uniq_adj hD hs₂D hr' hadj.symm hrb'))
          · exact hs₂U (Or.inr (Or.inl (effDom_uniq_adj hD hs₂D hf' hadj.symm hfy')))
          · exact hs₂U (Or.inr (Or.inl (effDom_uniq_adj hD hs₂D hf' hadj.symm hft)))
        · rcases hs₁T with rfl | rfl | rfl <;> rcases hs₂T with rfl | rfl | rfl
          all_goals first
            | exact hne' rfl | exact hby' hadj | exact hby' hadj.symm
            | exact hbt hadj | exact hbt hadj.symm | exact block_indep hg hfy' hft hadj | exact block_indep hg hft hfy' hadj
      have hS'v : IsVeDominating G S' := by
        apply veDom_of_non_dom_indep
        intro w₁ hw₁ w₂ hw₂ _ hadj
        have hcls : ∀ w, (∀ s ∈ S', s ∉ closedNbhd G w) →
            w = h₀ ∨ w = h₁ ∨ (G.Adj f' w ∧ w ≠ y' ∧ w ≠ t) := by
          intro w hw
          obtain ⟨d, hdD, hdw⟩ := hD.2.1 w
          by_cases hdU : d ∈ U'
          · rcases hdU with rfl | rfl | rfl | rfl
            · rcases mem_closedNbhd_iff.mp hdw with hw_eq | hrw
              · exact absurd (by rw [← hw_eq]; simp [closedNbhd, hrb']) (hw b' (Or.inr (Or.inl rfl)))
              · rcases eq_of_deg_two hdr' hrb' hrc' hbc' hrw.symm with hw_eq | hw_eq
                · exact absurd (by simp [closedNbhd, hw_eq]) (hw b' (Or.inr (Or.inl rfl)))
                · exact absurd (by simp [closedNbhd, hw_eq, hcy']) (hw y' (Or.inr (Or.inr (Or.inl rfl))))
            · rcases mem_closedNbhd_iff.mp hdw with hw_eq | hfw
              · exact absurd (by rw [← hw_eq]; simp [closedNbhd, hfy']) (hw y' (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inr (Or.inr ⟨hfw.symm,
                  fun h' => hw y' (Or.inr (Or.inr (Or.inl rfl))) (by simp [closedNbhd, h']),
                  fun h' => hw t (Or.inr (Or.inr (Or.inr rfl))) (by simp [closedNbhd, h'])⟩)
            · rcases mem_closedNbhd_iff.mp hdw with hw_eq | hhw
              · exact Or.inl hw_eq.symm
              · rcases eq_of_deg_two hdh₀ hh₀u₀ hh₀v₀ huv₀ hhw.symm with hw_eq | hw_eq
                · exact absurd (by simp [closedNbhd, hw_eq, hbu₀.symm]) (hw b' (Or.inr (Or.inl rfl)))
                · exact absurd (by simp [closedNbhd, hw_eq, hvt₀]) (hw t (Or.inr (Or.inr (Or.inr rfl))))
            · rcases mem_closedNbhd_iff.mp hdw with hw_eq | hhw
              · exact Or.inr (Or.inl hw_eq.symm)
              · rcases eq_of_deg_two hdh₁ hh₁u₁ hh₁v₁ huv₁ hhw.symm with hw_eq | hw_eq
                · exact absurd (by simp [closedNbhd, hw_eq, hbu₁.symm]) (hw b' (Or.inr (Or.inl rfl)))
                · exact absurd (by simp [closedNbhd, hw_eq, hvt₁]) (hw t (Or.inr (Or.inr (Or.inr rfl))))
          · exact absurd hdw (hw d (Or.inl ⟨hdD, hdU⟩))
        rcases hcls w₁ hw₁ with rfl | rfl | ⟨hfw₁, _, _⟩ <;> rcases hcls w₂ hw₂ with rfl | rfl | ⟨hfw₂, _, _⟩
        · exact G.loopless.irrefl _ hadj
        · exact hD.1 hh₀D hh₁D (Ne.symm hne) hadj
        · exact hh₀f (effDom_uniq_adj hD hh₀D hf' hadj hfw₂)
        · exact hD.1 hh₁D hh₀D hne hadj
        · exact G.loopless.irrefl _ hadj
        · exact hh₁f (effDom_uniq_adj hD hh₁D hf' hadj hfw₂)
        · exact hh₀f.symm (effDom_uniq_adj hD hf' hh₀D hfw₁ hadj.symm)
        · exact hh₁f.symm (effDom_uniq_adj hD hf' hh₁D hfw₁ hadj.symm)
        · exact block_indep hg hfw₁ hfw₂ hadj
      have hdisj' : Disjoint (D \ U') ({b', y', t} : Set V) := by
        rw [Set.disjoint_left]
        rintro z ⟨hzD, _⟩ (rfl | rfl | rfl)
        · exact hb_not_D hzD
        · exact effDom_not_mem_of_adj hD hf' hfy' hzD
        · exact ht_not_D hzD
      have h3card : ({b', y', t} : Set V).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hdisj_b hr' hf' hfr'.symm hrb' hfy', hdisj_b hr' hf' hfr'.symm hrb' hft]),
            Set.ncard_pair hty.symm]
      have hS'lt : S'.ncard < D.ncard := by
        rw [Set.ncard_union_eq hdisj' (Set.toFinite _) (Set.toFinite _),
            Set.ncard_diff hU'sub (Set.toFinite _), hU'card, h3card]
        have hle := Set.ncard_le_ncard hU'sub (Set.toFinite D); rw [hU'card] at hle; omega
      exact wvc_not_veDom_of_lt hwvc hD.1 hDm hS'i hS'lt hS'v
    -- Step B: Define h_t, u_t, v_t for all t ∈ N(f') \ {y'} (setting h_{q'} = e', u_{q'} = x', v_{q'} = p')
    classical
    let K : Set V := G.neighborSet f' \ {y'}
    have hK_data : ∀ t ∈ K, ∃ h u v : V, h ∈ D ∧ h ≠ r' ∧ h ≠ f' ∧
        G.degree h = 2 ∧ G.Adj h u ∧ G.Adj h v ∧ u ≠ v ∧ G.Adj b' u ∧ G.Adj v t := by
      intro t ⟨hft, hty⟩
      by_cases htq : t = q'
      · subst htq; exact ⟨e', x', p', he', her', hef', hde', hex', hep', hxp', hbx', hpq'⟩
      · obtain ⟨h, ⟨hhD, hhr, _, hhf, u, v, hdh, hhu, hhv, huv, hbu, hvt⟩, _⟩ := hex_ht t hft htq hty
        exact ⟨h, u, v, hhD, hhr, hhf, hdh, hhu, hhv, huv, hbu, hvt⟩
    let hf_fn : V → V := fun t => if h : t ∈ K then (hK_data t h).choose else t
    let hu_fn : V → V := fun t => if h : t ∈ K then (hK_data t h).choose_spec.choose else t
    let hv_fn : V → V := fun t => if h : t ∈ K then (hK_data t h).choose_spec.choose_spec.choose else t
    have hspec : ∀ t ∈ K, hf_fn t ∈ D ∧ hf_fn t ≠ r' ∧ hf_fn t ≠ f' ∧
        G.degree (hf_fn t) = 2 ∧ G.Adj (hf_fn t) (hu_fn t) ∧ G.Adj (hf_fn t) (hv_fn t) ∧
        hu_fn t ≠ hv_fn t ∧ G.Adj b' (hu_fn t) ∧ G.Adj (hv_fn t) t := by
      intro t ht
      have h1 : hf_fn t = (hK_data t ht).choose := dif_pos ht
      have h2 : hu_fn t = (hK_data t ht).choose_spec.choose := dif_pos ht
      have h3 : hv_fn t = (hK_data t ht).choose_spec.choose_spec.choose := dif_pos ht
      rw [h1, h2, h3]
      exact (hK_data t ht).choose_spec.choose_spec.choose_spec
    have hhf_inj : Set.InjOn hf_fn K := by
      intro t₁ ht₁ t₂ ht₂ heq
      have s₁ := hspec t₁ ht₁; have s₂ := hspec t₂ ht₂
      have hv1 := s₁.2.2.2.2.2.1; have hv2 := heq ▸ s₂.2.2.2.2.2.1
      exact (block_unique_edge' hg hD s₁.1 hf' s₁.2.2.1 hv1 ht₁.1 hv2 ht₂.1 s₁.2.2.2.2.2.2.2.2 (s₂.2.2.2.2.2.2.2.2)).2
    have hhu_inj : Set.InjOn hu_fn K := by
      intro t₁ ht₁ t₂ ht₂ heq
      have s₁ := hspec t₁ ht₁; have s₂ := hspec t₂ ht₂
      exact hhf_inj ht₁ ht₂ (effDom_uniq_adj hD s₁.1 s₂.1 s₁.2.2.2.2.1 (heq ▸ s₂.2.2.2.2.1))
    have hhv_inj : Set.InjOn hv_fn K := by
      intro t₁ ht₁ t₂ ht₂ heq
      have s₁ := hspec t₁ ht₁; have s₂ := hspec t₂ ht₂
      exact hhf_inj ht₁ ht₂ (effDom_uniq_adj hD s₁.1 s₂.1 s₁.2.2.2.2.2.1 (heq ▸ s₂.2.2.2.2.2.1))
    -- Simultaneous exchange D'' = (D \ ({r', f'} ∪ hf_fn '' K)) ∪ ({b', y'} ∪ hv_fn '' K)
    let Rm : Set V := {r', f'} ∪ hf_fn '' K
    let Ad : Set V := {b', y'} ∪ hv_fn '' K
    let D'' : Set V := (D \ Rm) ∪ Ad
    have hRm_sub : Rm ⊆ D := by
      rintro z ((rfl | rfl) | ⟨t, ht, rfl⟩)
      · exact hr'
      · exact hf'
      · exact (hspec t ht).1
    have hAd_not_D : ∀ z ∈ Ad, z ∉ D := by
      rintro z ((rfl | rfl) | ⟨t, ht, rfl⟩)
      · exact effDom_not_mem_of_adj hD hr' hrb'
      · exact effDom_not_mem_of_adj hD hf' hfy'
      · exact effDom_not_mem_of_adj hD (hspec t ht).1 (hspec t ht).2.2.2.2.2.1
    have hD''i : G.IsIndepSet D'' := by
      intro a ha b hv hab hadj
      rcases ha with ⟨haD, haR⟩ | haA <;> rcases hv with ⟨hvD, hvR⟩ | hvA
      · exact hD.1 haD hvD hab hadj
      · rcases hvA with (rfl | rfl) | ⟨t, ht, rfl⟩
        · exact haR (Or.inl (Or.inl (effDom_uniq_adj hD haD hr' hadj hrb')))
        · exact haR (Or.inl (Or.inr (effDom_uniq_adj hD haD hf' hadj hfy')))
        · exact haR (Or.inr ⟨t, ht, (effDom_uniq_adj hD haD (hspec t ht).1 hadj (hspec t ht).2.2.2.2.2.1).symm⟩)
      · rcases haA with (rfl | rfl) | ⟨t, ht, rfl⟩
        · exact hvR (Or.inl (Or.inl (effDom_uniq_adj hD hvD hr' hadj.symm hrb')))
        · exact hvR (Or.inl (Or.inr (effDom_uniq_adj hD hvD hf' hadj.symm hfy')))
        · exact hvR (Or.inr ⟨t, ht, (effDom_uniq_adj hD hvD (hspec t ht).1 hadj.symm (hspec t ht).2.2.2.2.2.1).symm⟩)
      · rcases haA with (rfl | rfl) | ⟨t₁, ht₁, rfl⟩ <;> rcases hvA with (rfl | rfl) | ⟨t₂, ht₂, rfl⟩
        · exact hab rfl
        · exact hbc' (block_unique_edge' hg hD hr' hf' hfr'.symm hrb' hfy' hrc' hfy' hadj hcy').1
        · have s := hspec t₂ ht₂
          exact no_c4 hg s.2.2.2.2.2.2.2.1 s.2.2.2.2.1.symm s.2.2.2.2.2.1 hadj.symm
            (fun h => effDom_not_mem_of_adj hD hr' hrb' (h ▸ s.1))
            s.2.2.2.2.2.2.1
        · exact hbc' (block_unique_edge' hg hD hr' hf' hfr'.symm hrb' hfy' hrc' hfy' hadj.symm hcy').1
        · exact hab rfl
        · have s := hspec t₂ ht₂
          exact no_c4 hg hfy' hadj s.2.2.2.2.2.2.2.2 ht₂.1.symm
            (fun h => effDom_not_mem_of_adj hD s.1 s.2.2.2.2.2.1 (h ▸ hf')) (Ne.symm ht₂.2)
        · have s := hspec t₁ ht₁
          exact no_c4 hg s.2.2.2.2.2.2.2.1 s.2.2.2.2.1.symm s.2.2.2.2.2.1 hadj
            (fun h => effDom_not_mem_of_adj hD hr' hrb' (h ▸ s.1))
            s.2.2.2.2.2.2.1
        · have s := hspec t₁ ht₁
          exact no_c4 hg hfy' hadj.symm s.2.2.2.2.2.2.2.2 ht₁.1.symm
            (fun h => effDom_not_mem_of_adj hD s.1 s.2.2.2.2.2.1 (h ▸ hf')) (Ne.symm ht₁.2)
        · have hne : t₁ ≠ t₂ := fun h => hab (by rw [h])
          have s₁ := hspec t₁ ht₁; have s₂ := hspec t₂ ht₂
          have hhh : hf_fn t₁ ≠ hf_fn t₂ := fun h => hne (hhf_inj ht₁ ht₂ h)
          have huu : hu_fn t₁ ≠ hu_fn t₂ := fun h => hne (hhu_inj ht₁ ht₂ h)
          have hvv : hv_fn t₁ ≠ hv_fn t₂ := fun h => hne (hhv_inj ht₁ ht₂ h)
          exact no_c7 hg s₁.2.2.2.2.2.1.symm s₁.2.2.2.2.1 s₁.2.2.2.2.2.2.2.1.symm
            s₂.2.2.2.2.2.2.2.1 s₂.2.2.2.2.1.symm s₂.2.2.2.2.2.1 hadj.symm (by
              have h1 : hf_fn t₁ ≠ b' := fun h' => effDom_not_mem_of_adj hD hr' hrb' (h' ▸ s₁.1)
              have h2 : hf_fn t₂ ≠ b' := fun h' => effDom_not_mem_of_adj hD hr' hrb' (h' ▸ s₂.1)
              have h3 : hf_fn t₁ ≠ hu_fn t₂ := fun h' => effDom_not_mem_of_adj hD s₂.1 s₂.2.2.2.2.1 (h' ▸ s₁.1)
              have h4 : hf_fn t₂ ≠ hu_fn t₁ := fun h' => effDom_not_mem_of_adj hD s₁.1 s₁.2.2.2.2.1 (h' ▸ s₂.1)
              have h5 : hf_fn t₁ ≠ hv_fn t₂ := fun h' => effDom_not_mem_of_adj hD s₂.1 s₂.2.2.2.2.2.1 (h' ▸ s₁.1)
              have h6 : hf_fn t₂ ≠ hv_fn t₁ := fun h' => effDom_not_mem_of_adj hD s₁.1 s₁.2.2.2.2.2.1 (h' ▸ s₂.1)
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
              exact ⟨⟨s₁.2.2.2.2.2.1.ne.symm, s₁.2.2.2.2.2.2.1.symm,
                      hdisj_b s₁.1 hr' s₁.2.1 s₁.2.2.2.2.2.1 hrb',
                      hdisj_b s₁.1 s₂.1 hhh s₁.2.2.2.2.2.1 s₂.2.2.2.2.1,
                      h6.symm, hvv⟩,
                     ⟨s₁.2.2.2.2.1.ne, h1, h3, hhh, h5⟩,
                     ⟨s₁.2.2.2.2.2.2.2.1.symm.ne, huu, h4.symm,
                      hdisj_b s₁.1 s₂.1 hhh s₁.2.2.2.2.1 s₂.2.2.2.2.2.1⟩,
                     ⟨(hdisj_b s₂.1 hr' s₂.2.1 s₂.2.2.2.2.1 hrb').symm, h2.symm,
                      (hdisj_b s₂.1 hr' s₂.2.1 s₂.2.2.2.2.2.1 hrb').symm⟩,
                     ⟨s₂.2.2.2.2.1.ne.symm, s₂.2.2.2.2.2.2.1⟩,
                     s₂.2.2.2.2.2.1.ne⟩)
    have hD''dom : ∀ w : V, ∃ d ∈ D'', d ∈ closedNbhd G w := by
      intro w
      obtain ⟨h, hhD, hhw⟩ := hD.2.1 w
      by_cases hhR : h ∈ Rm
      · rcases hhR with (rfl | rfl) | ⟨t, ht, rfl⟩
        · rcases mem_closedNbhd_iff.mp hhw with hw_eq | hw
          · exact ⟨b', Or.inr (Or.inl (Or.inl rfl)), by rw [← hw_eq]; simp [closedNbhd, hrb']⟩
          · rcases eq_of_deg_two hdr' hrb' hrc' hbc' hw.symm with hw_eq | hw_eq
            · exact ⟨b', Or.inr (Or.inl (Or.inl rfl)), by simp [closedNbhd, hw_eq]⟩
            · exact ⟨y', Or.inr (Or.inl (Or.inr rfl)), by simp [closedNbhd, hw_eq, hcy']⟩
        · rcases mem_closedNbhd_iff.mp hhw with hw_eq | hw
          · exact ⟨y', Or.inr (Or.inl (Or.inr rfl)), by rw [← hw_eq]; simp [closedNbhd, hfy']⟩
          · by_cases hwy : w = y'
            · exact ⟨y', Or.inr (Or.inl (Or.inr rfl)), by simp [closedNbhd, hwy]⟩
            · have hwK : w ∈ K := ⟨hw.symm, hwy⟩
              exact ⟨hv_fn w, Or.inr (Or.inr ⟨w, hwK, rfl⟩), by simp [closedNbhd, (hspec w hwK).2.2.2.2.2.2.2.2.symm]⟩
        · have s := hspec t ht
          rcases mem_closedNbhd_iff.mp hhw with hw_eq | hw
          · exact ⟨hv_fn t, Or.inr (Or.inr ⟨t, ht, rfl⟩), by rw [← hw_eq]; simp [closedNbhd, s.2.2.2.2.2.1]⟩
          · rcases eq_of_deg_two s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 hw.symm with hw_eq | hw_eq
            · exact ⟨b', Or.inr (Or.inl (Or.inl rfl)), by simp [closedNbhd, hw_eq, s.2.2.2.2.2.2.2.1.symm]⟩
            · exact ⟨hv_fn t, Or.inr (Or.inr ⟨t, ht, rfl⟩), by simp [closedNbhd, hw_eq]⟩
      · exact ⟨h, Or.inl ⟨hhD, hhR⟩, hhw⟩
    have hK_card : K.ncard = G.degree f' - 1 := by
      show (G.neighborSet f' \ {y'}).ncard = G.degree f' - 1
      rw [Set.ncard_sdiff_singleton_of_mem (show y' ∈ G.neighborSet f' from hfy'), deg_eq_neighborSet_ncard]
    have hRm_card : Rm.ncard = 2 + K.ncard := by
      have hd : Disjoint ({r', f'} : Set V) (hf_fn '' K) := by
        rw [Set.disjoint_left]
        rintro z (rfl | rfl) ⟨t, ht, heq⟩
        · exact (hspec t ht).2.1 heq
        · exact (hspec t ht).2.2.1 heq
      rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
          Set.ncard_pair hfr'.symm, Set.ncard_image_of_injOn hhf_inj]
    have hAd_card : Ad.ncard = 2 + K.ncard := by
      have hd : Disjoint ({b', y'} : Set V) (hv_fn '' K) := by
        rw [Set.disjoint_left]
        rintro z (rfl | rfl) ⟨t, ht, heq⟩
        · exact (hspec t ht).2.1 (effDom_uniq_adj hD (hspec t ht).1 hr' (heq ▸ (hspec t ht).2.2.2.2.2.1) hrb')
        · exact (hspec t ht).2.2.1 (effDom_uniq_adj hD (hspec t ht).1 hf' (heq ▸ (hspec t ht).2.2.2.2.2.1) hfy')
      rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
          Set.ncard_pair (hdisj_b hr' hf' hfr'.symm hrb' hfy'), Set.ncard_image_of_injOn hhv_inj]
    have hD''_card : D''.ncard = D.ncard := by
      have hd : Disjoint (D \ Rm) Ad := by
        rw [Set.disjoint_left]; rintro z ⟨hzD, _⟩ hzA; exact hAd_not_D z hzA hzD
      rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
          Set.ncard_diff hRm_sub (Set.toFinite _), hRm_card, hAd_card]
      have hle := Set.ncard_le_ncard hRm_sub (Set.toFinite D); rw [hRm_card] at hle; omega
    have hD''eff : IsEffDom G D'' := effDom_of_indep_dom hwvc hg hD.1 hDm hD''i hD''dom hD''_card
    have hsum := effDom_deg_sum_diff hD hD''eff hD''_card.symm
    have hD_diff : D \ D'' = Rm := by
      ext z; simp only [D'', Set.mem_diff, Set.mem_union]
      constructor
      · rintro ⟨hzD, hn⟩; by_contra hR; exact hn (Or.inl ⟨hzD, hR⟩)
      · intro hR; refine ⟨hRm_sub hR, ?_⟩
        rintro (⟨_, hn⟩ | hA)
        · exact hn hR
        · exact hAd_not_D z hA (hRm_sub hR)
    have hD''_diff : D'' \ D = Ad := by
      ext z; simp only [D'', Set.mem_diff, Set.mem_union]
      constructor
      · rintro ⟨(⟨hzD, _⟩ | hA), hn⟩
        · exact absurd hzD hn
        · exact hA
      · intro hA; exact ⟨Or.inr hA, hAd_not_D z hA⟩
    have hsum' : ∑ h ∈ Rm.toFinset, G.degree h = ∑ h ∈ Ad.toFinset, G.degree h := by
      convert hsum using 1 <;> refine Finset.sum_congr ?_ (fun _ _ => rfl) <;> (ext z; simp [hD_diff, hD''_diff])
    have hsum_Rm : ∑ h ∈ Rm.toFinset, G.degree h = 2 + G.degree f' + 2 * K.ncard := by
      have h1 : Rm.toFinset = {r', f'} ∪ (hf_fn '' K).toFinset := by ext z; simp [Rm]
      have hd : Disjoint ({r', f'} : Finset V) (hf_fn '' K).toFinset := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨t, ht, rfl⟩ := Set.mem_toFinset.mp hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with heq | heq
        · exact (hspec t ht).2.1 heq
        · exact (hspec t ht).2.2.1 heq
      rw [h1, Finset.sum_union hd, Finset.sum_pair hfr'.symm, hdr']
      have himg : ∑ h ∈ (hf_fn '' K).toFinset, G.degree h = ∑ _t ∈ K.toFinset, 2 := by
        have hEq : (hf_fn '' K).toFinset = K.toFinset.image hf_fn := by ext z; simp
        rw [hEq, Finset.sum_image (fun a ha b hb hab => hhf_inj (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb) hab)]
        exact Finset.sum_congr rfl fun t ht => (hspec t (Set.mem_toFinset.mp ht)).2.2.2.1
      rw [himg, Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card']
    have hdeg_b_ge : G.degree f' ≤ G.degree b' := by
      have hsub : insert r' (hu_fn '' K) ⊆ G.neighborSet b' := by
        rintro z (rfl | ⟨t, ht, rfl⟩)
        · exact hrb'.symm
        · exact (hspec t ht).2.2.2.2.2.2.2.1
      have hnot : r' ∉ hu_fn '' K := by
        rintro ⟨t, ht, heq⟩
        exact effDom_not_mem_of_adj hD (hspec t ht).1 (hspec t ht).2.2.2.2.1 (heq ▸ hr')
      have hcard : (insert r' (hu_fn '' K)).ncard = 1 + K.ncard := by
        rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), Set.ncard_image_of_injOn hhu_inj, add_comm]
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [hcard, deg_eq_neighborSet_ncard, hK_card] at hle; omega
    have hsum_Ad_eq : ∑ h ∈ Ad.toFinset, G.degree h =
        G.degree b' + G.degree y' + ∑ t ∈ K.toFinset, G.degree (hv_fn t) := by
      have h1 : Ad.toFinset = {b', y'} ∪ (hv_fn '' K).toFinset := by ext z; simp [Ad]
      have hd : Disjoint ({b', y'} : Finset V) (hv_fn '' K).toFinset := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨t, ht, rfl⟩ := Set.mem_toFinset.mp hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with heq | heq
        · exact (hspec t ht).2.1 (effDom_uniq_adj hD (hspec t ht).1 hr' (heq ▸ (hspec t ht).2.2.2.2.2.1) hrb')
        · exact (hspec t ht).2.2.1 (effDom_uniq_adj hD (hspec t ht).1 hf' (heq ▸ (hspec t ht).2.2.2.2.2.1) hfy')
      rw [h1, Finset.sum_union hd, Finset.sum_pair (hdisj_b hr' hf' hfr'.symm hrb' hfy')]
      have hEq : (hv_fn '' K).toFinset = K.toFinset.image hv_fn := by ext z; simp
      rw [hEq, Finset.sum_image (fun a ha b hb hab => hhv_inj (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb) hab)]
    rw [hsum_Rm, hsum_Ad_eq] at hsum'
    have hsum_v_ge : 2 * K.ncard ≤ ∑ t ∈ K.toFinset, G.degree (hv_fn t) := by
      calc 2 * K.ncard = ∑ _t ∈ K.toFinset, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card']
        _ ≤ ∑ t ∈ K.toFinset, G.degree (hv_fn t) :=
            Finset.sum_le_sum fun t _ => hδ.trans (G.minDegree_le_degree _)
    have hdy_ge : 2 ≤ G.degree y' := hδ.trans (G.minDegree_le_degree y')
    have hdy_eq : G.degree y' = 2 := by omega
    have hsum_v_eq : ∑ t ∈ K.toFinset, G.degree (hv_fn t) = 2 * K.ncard := by omega
    have hdv_eq : ∀ t ∈ K, G.degree (hv_fn t) = 2 := by
      intro t ht
      by_contra hne
      have hgt : 2 < G.degree (hv_fn t) := by
        have := hδ.trans (G.minDegree_le_degree (hv_fn t)); omega
      have hlt : ∑ _s ∈ K.toFinset, 2 < ∑ s ∈ K.toFinset, G.degree (hv_fn s) :=
        Finset.sum_lt_sum (fun s _ => hδ.trans (G.minDegree_le_degree _)) ⟨t, Set.mem_toFinset.mpr ht, hgt⟩
      rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card'] at hlt
      omega
    refine ⟨hdy_eq, ?_⟩
    intro t hft htq hty
    have htK : t ∈ K := ⟨hft, hty⟩
    obtain ⟨h, ⟨hhD, hhr, hhe, hhf, u, v, hdh, hhu, hhv, huv, hbu, hvt⟩, huniq⟩ := hex_ht t hft htq hty
    have hh_eq : hf_fn t = h := huniq (hf_fn t) ⟨(hspec t htK).1, (hspec t htK).2.1,
      (fun heq => by
        have := (block_unique_edge' hg hD he' hf' hef' hep' hfq' (heq ▸ (hspec t htK).2.2.2.2.2.1) hft hpq' (hspec t htK).2.2.2.2.2.2.2.2).2
        exact htq this.symm),
      (hspec t htK).2.2.1, hu_fn t, hv_fn t, (hspec t htK).2.2.2.1, (hspec t htK).2.2.2.2.1,
      (hspec t htK).2.2.2.2.2.1, (hspec t htK).2.2.2.2.2.2.1, (hspec t htK).2.2.2.2.2.2.2.1, (hspec t htK).2.2.2.2.2.2.2.2⟩
    have hv_eq : hv_fn t = v :=
      (block_unique_edge' hg hD (hspec t htK).1 hf' (hspec t htK).2.2.1
        (hspec t htK).2.2.2.2.2.1 hft (hh_eq.symm ▸ hhv) hft (hspec t htK).2.2.2.2.2.2.2.2 hvt).1
    exact ⟨h, u, v, hhD, hhr, hhe, hhf, hdh, hhu, hhv, huv, hbu, hvt, hv_eq ▸ hdv_eq t htK⟩
  -- Apply hclaim to (r, e, f), pick t ∈ N(f) \ {q, y}
  obtain ⟨_, ht_ex⟩ := hclaim hr he hf her hfr hef hdr hde hk_ge3 hrb hrc hbc hex hep hxp hfq hfy hqy hbx hpq hcy
  obtain ⟨t, hft, htq, hty⟩ := exists_third_nbr hk_ge3 (a := q) (b := y)
  obtain ⟨h, u, v, hhD, hhr, hhe, hhf, hdh, hhu, hhv, huv, hbu, hvt, _⟩ := ht_ex t hft htq hty
  -- Apply hclaim to the 9-cycle h-u-b-r-c-y-f-t-v-h to get d(t) = 2
  have ⟨hdt, _⟩ := hclaim hhD hr hf hhr.symm hhf.symm hfr.symm hdh hdr hk_ge3
    hhu hhv huv hrb hrc hbc hfy hft hty.symm hbu.symm hcy hvt
  -- Apply hclaim to the 9-cycle e-x-b-r-c-y-f-q-p-e to get h' with x u' and v' t
  have ⟨_, ht_ex'⟩ := hclaim he hr hf her.symm hef.symm hfr.symm hde hdr hk_ge3
    hex hep hxp hrb hrc hbc hfy hfq hqy.symm hbx.symm hcy hpq
  obtain ⟨h', u', v', hh'D, _, _, hh'f, _, hh'u', hh'v', hu'v', hxu', hv't, _⟩ := ht_ex' t hft hty htq
  -- Force v' = v, h' = h, u' = u, yielding the triangle b - x - u - b!
  have hfv : f ≠ v := fun heq => effDom_not_mem_of_adj hD hhD hhv (heq ▸ hf)
  have hv'_eq : v' = v :=
    (eq_of_deg_two hdt hft.symm hvt.symm hfv hv't.symm).resolve_left
      (fun heq => effDom_not_mem_of_adj hD hh'D hh'v' (heq ▸ hf))
  have hh'_eq : h' = h := effDom_uniq_adj hD hh'D hhD hh'v' (hv'_eq ▸ hhv)
  have hu'_eq : u' = u :=
    (eq_of_deg_two hdh hhu hhv huv (hh'_eq ▸ hh'u')).resolve_right
      (fun heq => hu'v' (by rw [heq, hv'_eq]))
  exact no_c3 hg hbx (hu'_eq ▸ hxu') hbu.symm

end Helpers

theorem OMA.solution : type_of% @OMA.S_well_ve_covered_girth_eight.main := by
  intro V _ G _ hconn hδ he8 hwvc
  have hg : (8 : ℕ∞) ≤ G.egirth := he8.ge
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v =>
    let ⟨b, hb, _⟩ := exists_other_nbr hδ v v; ⟨b, hb⟩
  obtain ⟨D, hD⟩ := exists_effDom hwvc hg hnoiso
  have hDne : D.Nonempty := by
    obtain ⟨v0⟩ := hconn.nonempty
    obtain ⟨d, hdD, _⟩ := hD.2.1 v0
    exact ⟨d, hdD⟩
  obtain ⟨r, hr, hdr⟩ := exists_deg_two_in_effDom hwvc hg hδ hD hDne
  obtain ⟨b, hrb, _⟩ := exists_other_nbr hδ r r
  obtain ⟨c, hrc, hcb⟩ := exists_other_nbr hδ r b
  have hbc : b ≠ c := hcb.symm
  obtain ⟨x, hbx, hxr⟩ := exists_other_nbr hδ b r
  obtain ⟨y, hcy, hyr⟩ := exists_other_nbr hδ c r
  have hx_not_D : x ∉ D := fun hxD => hxr (effDom_uniq_adj hD hxD hr hbx.symm hrb)
  have hy_not_D : y ∉ D := fun hyD => hyr (effDom_uniq_adj hD hyD hr hcy.symm hrc)
  obtain ⟨e, he, hex, _⟩ := effDom_center_of hD hx_not_D
  obtain ⟨f, hf, hfy, _⟩ := effDom_center_of hD hy_not_D
  obtain ⟨her, hfr, hef, p, q, hep, hfq, hpx, hqy, hpq⟩ :=
    deg2_center_c9 hwvc hg hδ hD hr hdr hrb hrc hbc hbx hxr hcy hyr he hex hf hfy
  -- By no_two_low_centers, both e and f have degree ≥ 3!
  have hde3 : 3 ≤ G.degree e := by
    by_contra hlt
    have hde2 : G.degree e = 2 := by have := hδ.trans (G.minDegree_le_degree e); omega
    exact no_two_low_centers hconn hwvc he8 hδ hD hr he hf her hfr hef hdr hde2
      hrb hrc hbc hex hep hpx.symm hfq hfy hqy hbx hpq hcy
  have hdf3 : 3 ≤ G.degree f := by
    by_contra hlt
    have hdf2 : G.degree f = 2 := by have := hδ.trans (G.minDegree_le_degree f); omega
    exact no_two_low_centers hconn hwvc he8 hδ hD hr hf he hfr her hef.symm hdr hdf2
      hrc hrb hbc.symm hfy hfq hqy.symm hep hex hpx hcy hpq.symm hbx
  -- Choose q' ∈ N(f) \ {q, y}
  obtain ⟨q', hfq', hq'q, hq'y⟩ := exists_third_nbr hdf3 (a := q) (b := y)
  have hDm : Minimal (IsVeDominating G) D := effDom_min hD hnoiso
  have hdisj_b : ∀ {h₁ h₂ u₁ u₂ : V}, h₁ ∈ D → h₂ ∈ D → h₁ ≠ h₂ →
      G.Adj h₁ u₁ → G.Adj h₂ u₂ → u₁ ≠ u₂ :=
    fun hh₁ hh₂ hne hu₁ hu₂ heq => hne (effDom_uniq_adj hD hh₁ hh₂ hu₁ (heq ▸ hu₂))
  have hno_cross : ∀ {h₁ h₂ u₁ u₂ v₁ v₂ : V}, h₁ ∈ D → h₂ ∈ D → h₁ ≠ h₂ →
      G.Adj h₁ u₁ → G.Adj h₂ v₁ → G.Adj h₁ u₂ → G.Adj h₂ v₂ → G.Adj u₁ v₁ →
      (u₂ ≠ u₁ ∨ v₂ ≠ v₁) → ¬ G.Adj u₂ v₂ := by
    intro h₁ h₂ u₁ u₂ v₁ v₂ hh₁ hh₂ hne hu₁ hv₁ hu₂ hv₂ e₁ hne' e₂
    have heq := block_unique_edge' hg hD hh₁ hh₂ hne hu₁ hv₁ hu₂ hv₂ e₁ e₂
    exact hne'.elim (fun h => h heq.1.symm) (fun h => h heq.2.symm)
  -- Final killer exchange: S = (D \ {r, e, f}) ∪ {b, c, p, q'} is minimal indep ve-dom of size |D| + 1!
  let U : Set V := {r, e, f}
  let T : Set V := {b, c, p, q'}
  let S : Set V := (D \ U) ∪ T
  have hb_not_D := effDom_not_mem_of_adj hD hr hrb
  have hc_not_D := effDom_not_mem_of_adj hD hr hrc
  have hp_not_D := effDom_not_mem_of_adj hD he hep
  have hq'_not_D := effDom_not_mem_of_adj hD hf hfq'
  have hbp : ¬ G.Adj b p := hno_cross hr he her.symm hrb hex hrb hep hbx (Or.inr hpx)
  have hcq' : ¬ G.Adj c q' := hno_cross hr hf hfr.symm hrc hfy hrc hfq' hcy (Or.inr hq'y)
  have hpq' : ¬ G.Adj p q' := hno_cross he hf hef hep hfq hep hfq' hpq (Or.inr hq'q)
  have hbq' : ¬ G.Adj b q' := hno_cross hr hf hfr.symm hrc hfy hrb hfq' hcy (Or.inl hbc)
  have hcp : ¬ G.Adj c p := hno_cross hr he her.symm hrb hex hrc hep hbx (Or.inl hbc.symm)
  have hTi : G.IsIndepSet T := by
    intro a ha d hd had hadj
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl
    all_goals first
      | exact had rfl | exact block_indep hg hrb hrc hadj | exact block_indep hg hrc hrb hadj
      | exact hbp hadj | exact hbp hadj.symm | exact hbq' hadj | exact hbq' hadj.symm
      | exact hcp hadj | exact hcp hadj.symm | exact hcq' hadj | exact hcq' hadj.symm
      | exact hpq' hadj | exact hpq' hadj.symm
  have hT_no_D : ∀ z ∈ T, ∀ h ∈ D \ U, ¬ G.Adj z h := by
    rintro z (rfl | rfl | rfl | rfl) h ⟨hhD, hhU⟩ hadj
    · exact hhU (Or.inl (effDom_uniq_adj hD hhD hr hadj.symm hrb))
    · exact hhU (Or.inl (effDom_uniq_adj hD hhD hr hadj.symm hrc))
    · exact hhU (Or.inr (Or.inl (effDom_uniq_adj hD hhD he hadj.symm hep)))
    · exact hhU (Or.inr (Or.inr (effDom_uniq_adj hD hhD hf hadj.symm hfq')))
  have hSi : G.IsIndepSet S := by
    intro a ha d hd had hadj
    rcases ha with ha | ha <;> rcases hd with hd | hd
    · exact hD.1 ha.1 hd.1 had hadj
    · exact hT_no_D d hd a ha hadj.symm
    · exact hT_no_D a ha d hd hadj
    · exact hTi ha hd had hadj
  have hSv : IsVeDominating G S := by
    apply veDom_of_non_dom_indep
    intro a ha d hd _ hadj
    have hcls : ∀ w, (∀ s ∈ S, s ∉ closedNbhd G w) →
        (G.Adj e w ∧ w ≠ p) ∨ (G.Adj f w ∧ w ≠ q' ∧ w ≠ q) := by
      intro w hw
      obtain ⟨h, hhD, hhw⟩ := hD.2.1 w
      by_cases hhU : h ∈ U
      · rcases hhU with rfl | rfl | rfl
        · rcases mem_closedNbhd_iff.mp hhw with rfl | hrw
          · exact absurd (by simp [closedNbhd, hrb]) (hw b (Or.inr (Or.inl rfl)))
          · rcases eq_of_deg_two hdr hrb hrc hbc hrw.symm with rfl | rfl
            · exact absurd (by simp [closedNbhd]) (hw w (Or.inr (Or.inl rfl)))
            · exact absurd (by simp [closedNbhd]) (hw w (Or.inr (Or.inr (Or.inl rfl))))
        · rcases mem_closedNbhd_iff.mp hhw with rfl | hew
          · exact absurd (by simp [closedNbhd, hep]) (hw p (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact Or.inl ⟨hew.symm, fun h' => hw p (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by simp [closedNbhd, h'])⟩
        · rcases mem_closedNbhd_iff.mp hhw with rfl | hfw
          · exact absurd (by simp [closedNbhd, hfq']) (hw q' (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
          · exact Or.inr ⟨hfw.symm,
              fun h' => hw q' (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (by simp [closedNbhd, h']),
              fun h' => hw p (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by simp [closedNbhd, h', hpq.symm])⟩
      · exact absurd hhw (hw h (Or.inl ⟨hhD, hhU⟩))
    rcases hcls a ha with ⟨hea, hap⟩ | ⟨hfa, haq', haq⟩ <;> rcases hcls d hd with ⟨hed, _⟩ | ⟨hfd, hdq', hdq⟩
    · exact block_indep hg hea hed hadj
    · exact hno_cross he hf hef hep hfq hea hfd hpq (Or.inl hap) hadj
    · exact hno_cross he hf hef hep hfq hed hfa hpq (Or.inr haq) hadj.symm
    · exact block_indep hg hfa hfd hadj
  have hUsub : U ⊆ D := by
    rintro z (rfl | rfl | rfl)
    · exact hr
    · exact he
    · exact hf
  have hUcard : U.ncard = 3 := by simp [U, her.symm, hfr.symm, hef]
  have hTcard : T.ncard = 4 := by
    simp [T, hbc, hdisj_b hr he her.symm hrb hep, hdisj_b hr hf hfr.symm hrb hfq',
          hdisj_b hr he her.symm hrc hep, hdisj_b hr hf hfr.symm hrc hfq',
          hdisj_b he hf hef hep hfq']
  have hdisjST : Disjoint (D \ U) T := by
    rw [Set.disjoint_left]
    rintro z ⟨hzD, _⟩ (rfl | rfl | rfl | rfl)
    · exact hb_not_D hzD
    · exact hc_not_D hzD
    · exact hp_not_D hzD
    · exact hq'_not_D hzD
  have hSgt : D.ncard < S.ncard := by
    rw [Set.ncard_union_eq hdisjST (Set.toFinite _) (Set.toFinite _),
        Set.ncard_diff hUsub (Set.toFinite _), hTcard, hUcard]
    have hle := Set.ncard_le_ncard hUsub (Set.toFinite D); rw [hUcard] at hle; omega
  obtain ⟨z, hzS, hzred⟩ := wvc_exists_redundant_of_gt hwvc hD.1 hDm hSi hSv hSgt
  rcases hzS with ⟨hhD, hhU⟩ | hzT
  · -- z ∈ D \ U keeps a private edge!
    have hhr : z ≠ r := fun h => hhU (Or.inl h)
    have hhe : z ≠ e := fun h => hhU (Or.inr (Or.inl h))
    have hhf : z ≠ f := fun h => hhU (Or.inr (Or.inr h))
    have hno_bp : ∀ u v : V, G.Adj z u → G.Adj z v → G.Adj b u → G.Adj p v → False := by
      intro u v hzu hzv hbu hpv
      by_cases huv : u = v
      · subst huv
        exact no_c5 hg hbx hex.symm hep hpv hbu.symm (by
          have huD := effDom_not_mem_of_adj hD hhD hzu
          have hbe : b ≠ e := fun h' => hb_not_D (h' ▸ he)
          have heu : e ≠ u := fun h' => huD (h' ▸ he)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
          exact ⟨⟨hbx.ne, hbe, hdisj_b hr he her.symm hrb hep, hbu.ne⟩,
                 ⟨hex.ne.symm, hpx.symm, hdisj_b he hhD hhe.symm hex hzu⟩,
                 ⟨hep.ne, heu⟩,
                 hpv.ne⟩)
      · exact no_c7 hg hbx hex.symm hep hpv hzv.symm hzu hbu.symm (by
          have huD := effDom_not_mem_of_adj hD hhD hzu
          have hvD := effDom_not_mem_of_adj hD hhD hzv
          have hbe : b ≠ e := fun h' => hb_not_D (h' ▸ he)
          have hbz : b ≠ z := fun h' => hb_not_D (h' ▸ hhD)
          have hxz : x ≠ z := fun h' => hx_not_D (h' ▸ hhD)
          have hpz : p ≠ z := fun h' => hp_not_D (h' ▸ hhD)
          have heu : e ≠ u := fun h' => huD (h' ▸ he)
          have hev : e ≠ v := fun h' => hvD (h' ▸ he)
          have hzu_ne : z ≠ u := fun h' => huD (h' ▸ hhD)
          have hzv_ne : z ≠ v := fun h' => hvD (h' ▸ hhD)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
          exact ⟨⟨hbx.ne, hbe, hdisj_b hr he her.symm hrb hep, hdisj_b hr hhD hhr.symm hrb hzv, hbz, hbu.ne⟩,
                 ⟨hex.ne.symm, hpx.symm, hdisj_b he hhD hhe.symm hex hzv, hxz, hdisj_b he hhD hhe.symm hex hzu⟩,
                 ⟨hep.ne, hev, hhe.symm, heu⟩,
                 ⟨hpv.ne, hpz, hdisj_b he hhD hhe.symm hep hzu⟩,
                 ⟨hzv_ne.symm, Ne.symm huv⟩,
                 hzu_ne⟩)
    have hno_cq' : ∀ u v : V, G.Adj z u → G.Adj z v → G.Adj c u → G.Adj q' v → False := by
      intro u v hzu hzv hcu hq'v
      by_cases huv : u = v
      · subst huv
        exact no_c5 hg hcy hfy.symm hfq' hq'v hcu.symm (by
          have huD := effDom_not_mem_of_adj hD hhD hzu
          have hcf : c ≠ f := fun h' => hc_not_D (h' ▸ hf)
          have hfu : f ≠ u := fun h' => huD (h' ▸ hf)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
          exact ⟨⟨hcy.ne, hcf, hdisj_b hr hf hfr.symm hrc hfq', hcu.ne⟩,
                 ⟨hfy.ne.symm, hq'y.symm, hdisj_b hf hhD hhf.symm hfy hzu⟩,
                 ⟨hfq'.ne, hfu⟩,
                 hq'v.ne⟩)
      · exact no_c7 hg hcy hfy.symm hfq' hq'v hzv.symm hzu hcu.symm (by
          have huD := effDom_not_mem_of_adj hD hhD hzu
          have hvD := effDom_not_mem_of_adj hD hhD hzv
          have hcf : c ≠ f := fun h' => hc_not_D (h' ▸ hf)
          have hcz : c ≠ z := fun h' => hc_not_D (h' ▸ hhD)
          have hyz : y ≠ z := fun h' => hy_not_D (h' ▸ hhD)
          have hq'z : q' ≠ z := fun h' => hq'_not_D (h' ▸ hhD)
          have hfu : f ≠ u := fun h' => huD (h' ▸ hf)
          have hfv : f ≠ v := fun h' => hvD (h' ▸ hf)
          have hzu_ne : z ≠ u := fun h' => huD (h' ▸ hhD)
          have hzv_ne : z ≠ v := fun h' => hvD (h' ▸ hhD)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
          exact ⟨⟨hcy.ne, hcf, hdisj_b hr hf hfr.symm hrc hfq', hdisj_b hr hhD hhr.symm hrc hzv, hcz, hcu.ne⟩,
                 ⟨hfy.ne.symm, hq'y.symm, hdisj_b hf hhD hhf.symm hfy hzv, hyz, hdisj_b hf hhD hhf.symm hfy hzu⟩,
                 ⟨hfq'.ne, hfv, hhf.symm, hfu⟩,
                 ⟨hq'v.ne, hq'z, hdisj_b hf hhD hhf.symm hfq' hzu⟩,
                 ⟨hzv_ne.symm, Ne.symm huv⟩,
                 hzu_ne⟩)
    have hno_pq' : ∀ u v : V, G.Adj z u → G.Adj z v → G.Adj p u → G.Adj q' v → False := by
      intro u v hzu hzv hpu hq'v
      by_cases huv : u = v
      · subst huv
        exact no_c5 hg hpq hfq.symm hfq' hq'v hpu.symm (by
          have huD := effDom_not_mem_of_adj hD hhD hzu
          have hpf : p ≠ f := fun h' => hp_not_D (h' ▸ hf)
          have hfu : f ≠ u := fun h' => huD (h' ▸ hf)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
          exact ⟨⟨hpq.ne, hpf, hdisj_b he hf hef hep hfq', hpu.ne⟩,
                 ⟨hfq.ne.symm, hq'q.symm, hdisj_b hf hhD hhf.symm hfq hzu⟩,
                 ⟨hfq'.ne, hfu⟩,
                 hq'v.ne⟩)
      · exact no_c7 hg hpq hfq.symm hfq' hq'v hzv.symm hzu hpu.symm (by
          have huD := effDom_not_mem_of_adj hD hhD hzu
          have hvD := effDom_not_mem_of_adj hD hhD hzv
          have hpf : p ≠ f := fun h' => hp_not_D (h' ▸ hf)
          have hpz : p ≠ z := fun h' => hp_not_D (h' ▸ hhD)
          have hqz : q ≠ z := fun h' => effDom_not_mem_of_adj hD hf hfq (h' ▸ hhD)
          have hq'z : q' ≠ z := fun h' => hq'_not_D (h' ▸ hhD)
          have hfu : f ≠ u := fun h' => huD (h' ▸ hf)
          have hfv : f ≠ v := fun h' => hvD (h' ▸ hf)
          have hzu_ne : z ≠ u := fun h' => huD (h' ▸ hhD)
          have hzv_ne : z ≠ v := fun h' => hvD (h' ▸ hhD)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
          exact ⟨⟨hpq.ne, hpf, hdisj_b he hf hef hep hfq', hdisj_b he hhD hhe.symm hep hzv, hpz, hpu.ne⟩,
                 ⟨hfq.ne.symm, hq'q.symm, hdisj_b hf hhD hhf.symm hfq hzv, hqz, hdisj_b hf hhD hhf.symm hfq hzu⟩,
                 ⟨hfq'.ne, hfv, hhf.symm, hfu⟩,
                 ⟨hq'v.ne, hq'z, hdisj_b hf hhD hhf.symm hfq' hzu⟩,
                 ⟨hzv_ne.symm, Ne.symm huv⟩,
                 hzu_ne⟩)
    have hfree : ∃ u ∈ G.neighborSet z, ∀ t ∈ T, ¬ G.Adj t u := by
      by_cases hbc_hit : ∃ u ∈ G.neighborSet z, G.Adj b u ∨ G.Adj c u
      · obtain ⟨u₁, hu₁, h1⟩ := hbc_hit
        rcases h1 with hb1 | hc1
        · -- z ∈ B_b, so deg(z) ≥ 3 by no_two_low_centers on (r, z, f)!
          have hdz3 : 3 ≤ G.degree z := by
            by_contra hlt
            have hdz2 : G.degree z = 2 := by have := hδ.trans (G.minDegree_le_degree z); omega
            obtain ⟨_, _, _, p', q'', hzp', hfq'', hp'u₁, hq''y, hp'q''⟩ :=
              deg2_center_c9 hwvc hg hδ hD hr hdr hrb hrc hbc hb1
                (fun h => effDom_not_mem_of_adj hD hhD hu₁ (h.symm ▸ hr)) hcy hyr hhD hu₁ hf hfy
            exact no_two_low_centers hconn hwvc he8 hδ hD hr hhD hf hhr hfr hhf hdr hdz2
              hrb hrc hbc hu₁ hzp' hp'u₁.symm hfq'' hfy hq''y hb1 hp'q'' hcy
          have hsub : {u ∈ G.neighborSet z | ∃ t ∈ T, G.Adj t u} ⊆
              insert u₁ {u ∈ G.neighborSet z | G.Adj q' u} := by
            rintro u ⟨hu, t, ht, htu⟩
            rcases ht with rfl | rfl | rfl | rfl
            · exact Or.inl (block_unique_edge' hg hD hr hhD hhr.symm hrb hu hrb hu₁ htu hb1).2
            · exact Or.inl (block_unique_edge' hg hD hr hhD hhr.symm hrc hu hrb hu₁ htu hb1).2
            · exact False.elim (hno_bp u₁ u hu₁ hu hb1 htu)
            · exact Or.inr ⟨hu, htu⟩
          have hq'le : ({u ∈ G.neighborSet z | G.Adj q' u}).ncard ≤ 1 :=
            Set.ncard_le_one (Set.toFinite _) |>.mpr fun w₁ hw₁ w₂ hw₂ =>
              (block_unique_edge' hg hD hf hhD hhf.symm hfq' hw₁.1 hfq' hw₂.1 hw₁.2 hw₂.2).2
          have hhit_le : ({u ∈ G.neighborSet z | ∃ t ∈ T, G.Adj t u}).ncard ≤ 2 := by
            calc _ ≤ (insert u₁ {u ∈ G.neighborSet z | G.Adj q' u}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
              _ ≤ 1 + ({u ∈ G.neighborSet z | G.Adj q' u}).ncard := by
                    by_cases hm : u₁ ∈ {u ∈ G.neighborSet z | G.Adj q' u}
                    · rw [Set.insert_eq_of_mem hm]; omega
                    · rw [Set.ncard_insert_of_notMem hm (Set.toFinite _)]; omega
              _ ≤ 2 := by omega
          have h3 : 3 ≤ (G.neighborSet z).ncard := by rw [deg_eq_neighborSet_ncard]; exact hdz3
          have hne : (G.neighborSet z \ {u ∈ G.neighborSet z | ∃ t ∈ T, G.Adj t u}).Nonempty := by
            rw [← Set.ncard_pos (Set.toFinite _), Set.ncard_diff (fun _ h => h.1) (Set.toFinite _)]; omega
          obtain ⟨u, hu, hnot⟩ := hne
          exact ⟨u, hu, fun t ht htu => hnot ⟨hu, t, ht, htu⟩⟩
        · -- z ∈ B_c, so deg(z) ≥ 3 by no_two_low_centers on (r, z, e)!
          have hdz3 : 3 ≤ G.degree z := by
            by_contra hlt
            have hdz2 : G.degree z = 2 := by have := hδ.trans (G.minDegree_le_degree z); omega
            obtain ⟨_, _, _, p', q'', hzp', heq'', hp'u₁, hq''x, hp'q''⟩ :=
              deg2_center_c9 hwvc hg hδ hD hr hdr hrc hrb hbc.symm hc1
                (fun h => effDom_not_mem_of_adj hD hhD hu₁ (h.symm ▸ hr)) hbx hxr hhD hu₁ he hex
            exact no_two_low_centers hconn hwvc he8 hδ hD hr hhD he hhr her hhe hdr hdz2
              hrc hrb hbc.symm hu₁ hzp' hp'u₁.symm heq'' hex hq''x hc1 hp'q'' hbx
          have hsub : {u ∈ G.neighborSet z | ∃ t ∈ T, G.Adj t u} ⊆
              insert u₁ {u ∈ G.neighborSet z | G.Adj p u} := by
            rintro u ⟨hu, t, ht, htu⟩
            rcases ht with rfl | rfl | rfl | rfl
            · exact Or.inl (block_unique_edge' hg hD hr hhD hhr.symm hrb hu hrc hu₁ htu hc1).2
            · exact Or.inl (block_unique_edge' hg hD hr hhD hhr.symm hrc hu hrc hu₁ htu hc1).2
            · exact Or.inr ⟨hu, htu⟩
            · exact False.elim (hno_cq' u₁ u hu₁ hu hc1 htu)
          have hple : ({u ∈ G.neighborSet z | G.Adj p u}).ncard ≤ 1 :=
            Set.ncard_le_one (Set.toFinite _) |>.mpr fun w₁ hw₁ w₂ hw₂ =>
              (block_unique_edge' hg hD he hhD hhe.symm hep hw₁.1 hep hw₂.1 hw₁.2 hw₂.2).2
          have hhit_le : ({u ∈ G.neighborSet z | ∃ t ∈ T, G.Adj t u}).ncard ≤ 2 := by
            calc _ ≤ (insert u₁ {u ∈ G.neighborSet z | G.Adj p u}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
              _ ≤ 1 + ({u ∈ G.neighborSet z | G.Adj p u}).ncard := by
                    by_cases hm : u₁ ∈ {u ∈ G.neighborSet z | G.Adj p u}
                    · rw [Set.insert_eq_of_mem hm]; omega
                    · rw [Set.ncard_insert_of_notMem hm (Set.toFinite _)]; omega
              _ ≤ 2 := by omega
          have h3 : 3 ≤ (G.neighborSet z).ncard := by rw [deg_eq_neighborSet_ncard]; exact hdz3
          have hne : (G.neighborSet z \ {u ∈ G.neighborSet z | ∃ t ∈ T, G.Adj t u}).Nonempty := by
            rw [← Set.ncard_pos (Set.toFinite _), Set.ncard_diff (fun _ h => h.1) (Set.toFinite _)]; omega
          obtain ⟨u, hu, hnot⟩ := hne
          exact ⟨u, hu, fun t ht htu => hnot ⟨hu, t, ht, htu⟩⟩
      · -- Neither b nor c hits N(z), and p, q' cannot both hit N(z), so ≤ 1 vertex of N(z) hits T!
        push Not at hbc_hit
        have hhit_le : ({u ∈ G.neighborSet z | ∃ t ∈ T, G.Adj t u}).ncard ≤ 1 := by
          refine Set.ncard_le_one (Set.toFinite _) |>.mpr ?_
          intro u₁ hu₁ u₂ hu₂
          obtain ⟨hzu₁, t₁, ht₁, h1⟩ := hu₁
          obtain ⟨hzu₂, t₂, ht₂, h2⟩ := hu₂
          rcases ht₁ with rfl | rfl | rfl | rfl <;> rcases ht₂ with rfl | rfl | rfl | rfl
          all_goals first
            | exact absurd h1 (hbc_hit u₁ hzu₁).1
            | exact absurd h1 (hbc_hit u₁ hzu₁).2
            | exact absurd h2 (hbc_hit u₂ hzu₂).1
            | exact absurd h2 (hbc_hit u₂ hzu₂).2
            | exact (block_unique_edge' hg hD he hhD hhe.symm hep hzu₁ hep hzu₂ h1 h2).2
            | exact (block_unique_edge' hg hD hf hhD hhf.symm hfq' hzu₁ hfq' hzu₂ h1 h2).2
            | exact False.elim (hno_pq' u₁ u₂ hzu₁ hzu₂ h1 h2)
            | exact False.elim (hno_pq' u₂ u₁ hzu₂ hzu₁ h2 h1)
        have h2 : 2 ≤ (G.neighborSet z).ncard := by rw [deg_eq_neighborSet_ncard]; exact hδ.trans (G.minDegree_le_degree z)
        have hne : (G.neighborSet z \ {u ∈ G.neighborSet z | ∃ t ∈ T, G.Adj t u}).Nonempty := by
          rw [← Set.ncard_pos (Set.toFinite _), Set.ncard_diff (fun _ h => h.1) (Set.toFinite _)]; omega
        obtain ⟨u, hu, hnot⟩ := hne
        exact ⟨u, hu, fun t ht htu => hnot ⟨hu, t, ht, htu⟩⟩
    obtain ⟨u, hzu, hno_u⟩ := hfree
    refine not_veDom_of_exists_priv ⟨z, u, hzu, veDom_of_mem_left (by simp [closedNbhd]), ?_⟩ hzred
    intro w hwS hwz hdom
    rcases hwS with ⟨hwD, _⟩ | hwT
    · rcases hdom with h1 | h2
      · exact (mem_closedNbhd_iff.mp h1).elim hwz (fun h1 => hD.1 hhD hwD hwz.symm h1)
      · exact (mem_closedNbhd_iff.mp h2).elim (fun h2 => effDom_not_mem_of_adj hD hhD hzu (h2 ▸ hwD))
          (fun h2 => hwz (effDom_uniq_adj hD hwD hhD h2.symm hzu))
    · rcases hdom with h1 | h2
      · exact (mem_closedNbhd_iff.mp h1).elim (fun h1 => by rcases hwT with rfl | rfl | rfl | rfl <;> first | exact hb_not_D (h1 ▸ hhD) | exact hc_not_D (h1 ▸ hhD) | exact hp_not_D (h1 ▸ hhD) | exact hq'_not_D (h1 ▸ hhD))
          (fun h1 => hT_no_D w hwT z ⟨hhD, hhU⟩ h1.symm)
      · exact (mem_closedNbhd_iff.mp h2).elim (fun h2 => by rcases hwT with rfl | rfl | rfl | rfl <;> first
          | exact hdisj_b hr hhD hhr.symm hrb hzu h2
          | exact hdisj_b hr hhD hhr.symm hrc hzu h2
          | exact hdisj_b he hhD hhe.symm hep hzu h2
          | exact hdisj_b hf hhD hhf.symm hfq' hzu h2)
          (fun h2 => hno_u w hwT h2.symm)
  · -- Each of b, c, p, q' has its private edge: b-x, c-y, p-q, f-q'
    rcases hzT with hz_eq | hz_eq | hz_eq | hz_eq <;> rw [hz_eq] at hzred
    · refine not_veDom_of_exists_priv ⟨b, x, hbx, veDom_of_mem_left (by simp [closedNbhd]), ?_⟩ hzred
      intro w hwS hwb hdom
      rcases hwS with ⟨hwD, hwU⟩ | hwT
      · rcases hdom with h1 | h2
        · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hb_not_D (h ▸ hwD))
            (fun h => hwU (Or.inl (effDom_uniq_adj hD hwD hr h.symm hrb)))
        · exact (mem_closedNbhd_iff.mp h2).elim (fun h => hx_not_D (h ▸ hwD))
            (fun h => hwU (Or.inr (Or.inl (effDom_uniq_adj hD hwD he h.symm hex))))
      · rcases hwT with rfl | rfl | rfl | rfl
        · exact hwb rfl
        · rcases hdom with h1 | h2
          · exact (mem_closedNbhd_iff.mp h1).elim hbc.symm (block_indep hg hrb hrc)
          · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b hr he her.symm hrc hex)
              (fun h => hbc.symm (block_unique_edge' hg hD hr he her.symm hrc hex hrb hex h.symm hbx).1)
        · rcases hdom with h1 | h2
          · exact (mem_closedNbhd_iff.mp h1).elim (hdisj_b he hr her hep hrb) (fun h => hbp h)
          · exact (mem_closedNbhd_iff.mp h2).elim hpx (block_indep hg hex hep)
        · rcases hdom with h1 | h2
          · exact (mem_closedNbhd_iff.mp h1).elim (hdisj_b hf hr hfr hfq' hrb) (fun h => hbq' h)
          · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b hf he hef.symm hfq' hex) (fun h => by
              exact no_c7 hg hrb hbx h hfq'.symm hfy hcy.symm hrc.symm (by
                have hrb_ne : r ≠ b := hrb.ne
                have hrx_ne : r ≠ x := fun h' => hx_not_D (h' ▸ hr)
                have hrw_ne : r ≠ w := fun h' => hq'_not_D (h' ▸ hr)
                have hry_ne : r ≠ y := fun h' => hy_not_D (h' ▸ hr)
                have hrc_ne : r ≠ c := hrc.ne
                have hbf_ne : b ≠ f := fun h' => hb_not_D (h' ▸ hf)
                have hxf_ne : x ≠ f := fun h' => hx_not_D (h' ▸ hf)
                have hwf_ne : w ≠ f := hfq'.ne.symm
                have hfy_ne : f ≠ y := hfy.ne
                have hfc_ne : f ≠ c := fun h' => hc_not_D (h' ▸ hf)
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
                exact ⟨⟨hrb_ne, hrx_ne, hrw_ne, hfr.symm, hry_ne, hrc_ne⟩,
                       ⟨hbx.ne, hdisj_b hr hf hfr.symm hrb hfq', hbf_ne, hdisj_b hr hf hfr.symm hrb hfy, hbc⟩,
                       ⟨hdisj_b he hf hef hex hfq', hxf_ne, hdisj_b he hf hef hex hfy, (hdisj_b hr he her.symm hrc hex).symm⟩,
                       ⟨hwf_ne, hq'y, (hdisj_b hr hf hfr.symm hrc hfq').symm⟩,
                       ⟨hfy_ne, hfc_ne⟩,
                       hcy.ne.symm⟩))
    · refine not_veDom_of_exists_priv ⟨c, y, hcy, veDom_of_mem_left (by simp [closedNbhd]), ?_⟩ hzred
      intro w hwS hwc hdom
      rcases hwS with ⟨hwD, hwU⟩ | hwT
      · rcases hdom with h1 | h2
        · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hc_not_D (h ▸ hwD))
            (fun h => hwU (Or.inl (effDom_uniq_adj hD hwD hr h.symm hrc)))
        · exact (mem_closedNbhd_iff.mp h2).elim (fun h => hy_not_D (h ▸ hwD))
            (fun h => hwU (Or.inr (Or.inr (effDom_uniq_adj hD hwD hf h.symm hfy))))
      · rcases hwT with rfl | rfl | rfl | rfl
        · rcases hdom with h1 | h2
          · exact (mem_closedNbhd_iff.mp h1).elim hbc (block_indep hg hrc hrb)
          · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b hr hf hfr.symm hrb hfy)
              (fun h => hbc (block_unique_edge' hg hD hr hf hfr.symm hrb hfy hrc hfy h.symm hcy).1)
        · exact hwc rfl
        · rcases hdom with h1 | h2
          · exact (mem_closedNbhd_iff.mp h1).elim (hdisj_b he hr her hep hrc) (fun h => hcp h)
          · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b he hf hef hep hfy) (fun h => by
              exact no_c7 hg hrc hcy h hep.symm hex hbx.symm hrb.symm (by
                have hrc_ne : r ≠ c := hrc.ne
                have hry_ne : r ≠ y := fun h' => hy_not_D (h' ▸ hr)
                have hrw_ne : r ≠ w := fun h' => hp_not_D (h' ▸ hr)
                have hrx_ne : r ≠ x := fun h' => hx_not_D (h' ▸ hr)
                have hrb_ne : r ≠ b := hrb.ne
                have hce_ne : c ≠ e := fun h' => hc_not_D (h' ▸ he)
                have hye_ne : y ≠ e := fun h' => hy_not_D (h' ▸ he)
                have hwe_ne : w ≠ e := hep.ne.symm
                have hex_ne : e ≠ x := hex.ne
                have heb_ne : e ≠ b := fun h' => hb_not_D (h' ▸ he)
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
                exact ⟨⟨hrc_ne, hry_ne, hrw_ne, her.symm, hrx_ne, hrb_ne⟩,
                       ⟨hcy.ne, hdisj_b hr he her.symm hrc hep, hce_ne, hdisj_b hr he her.symm hrc hex, hbc.symm⟩,
                       ⟨hdisj_b hf he hef.symm hfy hep, hye_ne, hdisj_b hf he hef.symm hfy hex, (hdisj_b hr hf hfr.symm hrb hfy).symm⟩,
                       ⟨hwe_ne, hpx, (hdisj_b hr he her.symm hrb hep).symm⟩,
                       ⟨hex_ne, heb_ne⟩,
                       hbx.ne.symm⟩))
        · rcases hdom with h1 | h2
          · exact (mem_closedNbhd_iff.mp h1).elim (hdisj_b hf hr hfr hfq' hrc) (fun h => hcq' h)
          · exact (mem_closedNbhd_iff.mp h2).elim hq'y (block_indep hg hfy hfq')
    · refine not_veDom_of_exists_priv ⟨p, q, hpq, veDom_of_mem_left (by simp [closedNbhd]), ?_⟩ hzred
      intro w hwS hwp hdom
      rcases hwS with ⟨hwD, hwU⟩ | hwT
      · rcases hdom with h1 | h2
        · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hp_not_D (h ▸ hwD))
            (fun h => hwU (Or.inr (Or.inl (effDom_uniq_adj hD hwD he h.symm hep))))
        · exact (mem_closedNbhd_iff.mp h2).elim (fun h => effDom_not_mem_of_adj hD hf hfq (h ▸ hwD))
            (fun h => hwU (Or.inr (Or.inr (effDom_uniq_adj hD hwD hf h.symm hfq))))
      · rcases hwT with rfl | rfl | rfl | rfl
        · rcases hdom with h1 | h2
          · exact (mem_closedNbhd_iff.mp h1).elim (hdisj_b hr he her.symm hrb hep) (fun h => hbp h.symm)
          · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b hr hf hfr.symm hrb hfq)
              (fun h => hno_cross hr hf hfr.symm hrc hfy hrb hfq hcy (Or.inl hbc) h.symm)
        · rcases hdom with h1 | h2
          · exact (mem_closedNbhd_iff.mp h1).elim (hdisj_b hr he her.symm hrc hep) (fun h => hcp h.symm)
          · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b hr hf hfr.symm hrc hfq)
              (fun h => hno_cross hr hf hfr.symm hrc hfy hrc hfq hcy (Or.inr hqy) h.symm)
        · exact hwp rfl
        · rcases hdom with h1 | h2
          · exact (mem_closedNbhd_iff.mp h1).elim (hdisj_b hf he hef.symm hfq' hep) (fun h => hpq' h)
          · exact (mem_closedNbhd_iff.mp h2).elim hq'q (block_indep hg hfq hfq')
    · refine not_veDom_of_exists_priv ⟨f, q', hfq', veDom_of_mem_right (by simp [closedNbhd]), ?_⟩ hzred
      intro w hwS hwq' hdom
      rcases hwS with ⟨hwD, hwU⟩ | hwT
      · rcases hdom with h1 | h2
        · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hwU (Or.inr (Or.inr h)))
            (fun h => hD.1 hf hwD (fun h' => hwU (Or.inr (Or.inr h'.symm))) h)
        · exact (mem_closedNbhd_iff.mp h2).elim (fun h => hq'_not_D (h ▸ hwD))
            (fun h => hwU (Or.inr (Or.inr (effDom_uniq_adj hD hwD hf h.symm hfq'))))
      · rcases hwT with rfl | rfl | rfl | rfl
        · rcases hdom with h1 | h2
          · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hb_not_D (h ▸ hf)) (fun h => hfr (effDom_uniq_adj hD hf hr h hrb))
          · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b hr hf hfr.symm hrb hfq') (fun h => hbq' h.symm)
        · rcases hdom with h1 | h2
          · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hc_not_D (h ▸ hf)) (fun h => hfr (effDom_uniq_adj hD hf hr h hrc))
          · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b hr hf hfr.symm hrc hfq') (fun h => hcq' h.symm)
        · rcases hdom with h1 | h2
          · exact (mem_closedNbhd_iff.mp h1).elim (fun h => hp_not_D (h ▸ hf)) (fun h => hef.symm (effDom_uniq_adj hD hf he h hep))
          · exact (mem_closedNbhd_iff.mp h2).elim (hdisj_b he hf hef hep hfq') (fun h => hpq' h.symm)
        · exact hwq' rfl
