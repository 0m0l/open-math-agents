import OMAStatements.S_hippchen_longest_paths_conjecture

/-!
For connected graphs, disjoint longest paths can be joined by a shortest bridge;
taking the longer half of each path produces a longer path. For connectivity
at least two, the endpoint-degree argument gives a second way to make progress:
a longest path is spanning or has length at least twice the connectivity.
Counting the two vertex supports proves the conjecture whenever their combined
sizes are at least the graph order plus the connectivity.

For the length and intersection bounds see Gutiérrez, *On the intersection
of two longest paths in k-connected graphs*, Pro Mathematica 31 (2021),
Propositions 2.3 and 3.1 and Corollary 3.2. The proof here uses the two
endpoint neighborhoods to obtain the length bound directly.
https://revistas.pucp.edu.pe/index.php/promathematica/article/download/23402/22422
-/

open SimpleGraph OMA.S_hippchen_longest_paths_conjecture

namespace OMA.R_hippchen_longest_paths_conjecture_R1

private theorem start_not_mem_tail {V : Type} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at h
  exact h.1

private theorem path_append {V : Type} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ t, t ∈ p.support → t ∈ q.support → t = v) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, List.disjoint_left.mpr ?_⟩
  intro t ht hs
  have he := h t ht (List.mem_of_mem_tail hs)
  exact start_not_mem_tail hq (he ▸ hs)

private theorem longHalf {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b x : V}
    (p : G.Walk a b) (hp : p.IsPath) (hx : x ∈ p.support) :
    ∃ (u : V) (q : G.Walk u x), q.IsPath ∧ q.support ⊆ p.support ∧ p.length ≤ 2 * q.length := by
  let l := p.takeUntil x hx
  let r := p.dropUntil x hx
  have hlen : l.length + r.length = p.length := by
    rw [← Walk.length_append]
    exact congrArg (fun w : G.Walk a b => w.length) (p.take_spec hx)
  by_cases h : r.length ≤ l.length
  · exact ⟨a, l, hp.takeUntil hx, p.support_takeUntil_subset_support hx, by omega⟩
  · have hsub : r.reverse.support ⊆ p.support := by
      intro y hy
      rw [Walk.support_reverse] at hy
      exact p.support_dropUntil_subset_support hx (List.mem_reverse.mp hy)
    exact ⟨b, r.reverse, (hp.dropUntil hx).reverse, hsub, by rw [Walk.length_reverse]; omega⟩

variable {n k : ℕ} {G : SimpleGraph (Fin n)} {a b c d : Fin n}

private theorem connected (hk : 1 ≤ k) (hG : IsKConnected G k) : G.Connected := by
  have he : (∅ : Finset (Fin n)).card < k := by
    rw [Finset.card_empty]
    omega
  have heq : (((∅ : Finset (Fin n)) : Set (Fin n))ᶜ) = Set.univ := by
    ext v
    change (¬ v ∈ (∅ : Finset (Fin n))) ↔ v ∈ (Set.univ : Set (Fin n))
    exact ⟨fun _ => Set.mem_univ v, fun _ => Finset.notMem_empty v⟩
  have hu := hG.2 ∅ he
  rw [heq] at hu
  exact G.induceUnivIso.connected_iff.mp hu

private theorem path_meeting (hG : G.Connected) {p : G.Walk a b} {q : G.Walk c d}
    (hp : IsLongestPath G p) (hq : IsLongestPath G q) :
    ∃ v, v ∈ p.support ∧ v ∈ q.support := by
  classical
  by_contra hn
  have hsep (v) : v ∈ p.support → v ∈ q.support → False := fun hp' hq' => hn ⟨v, hp', hq'⟩
  let HasBridge (L : ℕ) := ∃ x ∈ p.support, ∃ y ∈ q.support, ∃ r : G.Walk x y,
    r.IsPath ∧ r.length = L
  have hBridge : ∃ L, HasBridge L := by
    obtain ⟨r, hr⟩ := hG.exists_isPath a c
    exact ⟨r.length, a, p.start_mem_support, c, q.start_mem_support, r, hr, rfl⟩
  obtain ⟨x, hx, y, hy, r, hr, hlen⟩ := Nat.find_spec hBridge
  have first (v) (hv : v ∈ r.support) (hv' : v ∈ p.support) : v = x := by
    by_contra hne
    have hshort : HasBridge (r.dropUntil v hv).length :=
      ⟨v, hv', y, hy, _, hr.dropUntil hv, rfl⟩
    have hMin := Nat.find_min' hBridge hshort
    rw [← hlen] at hMin
    exact (not_lt_of_ge hMin) (Walk.length_dropUntil_lt_length hv hne)
  have last (v) (hv : v ∈ r.support) (hv' : v ∈ q.support) : v = y := by
    by_contra hne
    have hshort : HasBridge (r.takeUntil v hv).length :=
      ⟨x, hx, v, hv', _, hr.takeUntil hv, rfl⟩
    have hMin := Nat.find_min' hBridge hshort
    rw [← hlen] at hMin
    exact (not_lt_of_ge hMin) (Walk.length_takeUntil_lt_length hv hne)
  obtain ⟨u, l, hl, hlsub, hlLen⟩ := longHalf p hp.1 hx
  obtain ⟨v, t, ht, htsub, htLen⟩ := longHalf q hq.1 hy
  have hlr : (l.append r).IsPath := path_append hl hr (fun z hz hz' => first z hz' (hlsub hz))
  have hNew : ((l.append r).append t.reverse).IsPath := by
    refine path_append hlr ht.reverse (fun z hz hz' => ?_)
    rw [Walk.support_reverse] at hz'
    have hzq := htsub (List.mem_reverse.mp hz')
    rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · exact (hsep z (hlsub hz) hzq).elim
    · exact last z hz hzq
  have hxy : x ≠ y := fun e => hsep y (e ▸ hx) hy
  have hrLen := Walk.not_nil_iff_lt_length.mp (r.not_nil_of_ne hxy)
  have hpq := hq.2 a b p hp.1
  have hMax := hp.2 u v _ hNew
  simp only [Walk.length_append, Walk.length_reverse] at hMax
  omega

private theorem degree_ge_k [DecidableRel G.Adj] (hG : IsKConnected G k) (v : Fin n) :
    k ≤ G.degree v := by
  classical
  by_contra! hdeg
  let S := G.neighborFinset v
  have hv : v ∉ S := G.notMem_neighborFinset_self v
  have hSmall : (insert v S).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_insert_of_notMem hv, Finset.card_univ, Fintype.card_fin]
    change G.degree v + 1 < n
    have := hG.1
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hSmall
  have hw' : w ≠ v ∧ w ∉ S := by simpa only [Finset.mem_insert, not_or] using hw
  let v' : ↥((S : Set (Fin n))ᶜ) := ⟨v, hv⟩
  let w' : ↥((S : Set (Fin n))ᶜ) := ⟨w, hw'.2⟩
  have hvw : v' ≠ w' := fun e => hw'.1 (congrArg Subtype.val e).symm
  have hconn := hG.2 S hdeg
  obtain ⟨r⟩ := hconn.preconnected v' w'
  have ha := r.adj_snd (r.not_nil_of_ne hvw)
  exact r.snd.property ((G.mem_neighborFinset v r.snd.val).mpr ha)

private theorem start_neighbor_mem {p : G.Walk a b} (hp : IsLongestPath G p)
    {v : Fin n} (ha : G.Adj a v) : v ∈ p.support := by
  by_contra hnot
  have hl := hp.2 v b (p.cons ha.symm) (hp.1.cons hnot)
  simp only [Walk.length_cons] at hl
  omega

private theorem end_neighbor_mem {p : G.Walk a b} (hp : IsLongestPath G p)
    {v : Fin n} (ha : G.Adj b v) : v ∈ p.support := by
  by_contra hnot
  have hl := hp.2 a v (p.concat ha) (hp.1.concat hnot ha)
  rw [Walk.length_concat] at hl
  omega

private theorem boundary {V : Type} {J : SimpleGraph V} (S : Set V) {u v : V}
    (p : J.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, J.Adj x y := by
  revert hu hv
  induction p with
  | nil =>
    intro hu hv
    exact (hv hu).elim
  | @cons u w v h p ih =>
    intro hu hv
    by_cases hw : w ∈ S
    · exact ih hw hv
    · exact ⟨u, hu, w, hw, h⟩

private theorem spans_of_cycle (hG : G.Connected) {p : G.Walk a b} (hp : IsLongestPath G p)
    {u : Fin n} (C : G.Walk u u) (hC : C.IsCycle) (hlen : C.length = p.length + 1)
    (hs : ∀ v, v ∈ C.support ↔ v ∈ p.support) : p.support.toFinset = Finset.univ := by
  ext v
  simp only [Finset.mem_univ, iff_true, List.mem_toFinset]
  by_contra hv
  obtain ⟨r⟩ := hG.preconnected a v
  obtain ⟨x, hx, y, hy, hxy⟩ := boundary {w | w ∈ p.support} r p.start_mem_support hv
  let c := C.rotate x ((hs x).mpr hx)
  have hc : c.IsCycle := hC.rotate _
  have hq : c.dropLast.IsPath := hc.isPath_dropLast
  have hnot : y ∉ c.dropLast.support := by
    intro hyq
    have hyc : y ∈ c.support := by
      rw [← Walk.support_dropLast_concat hc.not_nil]
      exact List.mem_append.mpr (Or.inl hyq)
    exact hy ((hs y).mp ((Walk.mem_support_rotate_iff C x _).mp hyc))
  have hl := hp.2 y _ (c.dropLast.cons hxy.symm) (hq.cons hnot)
  have hcLen : c.length = C.length := Walk.length_rotate _ _ _
  rw [Walk.length_cons, Walk.length_dropLast, hcLen, hlen] at hl
  omega

private theorem spans_of_crossing (hG : G.Connected) {p : G.Walk a b}
    (hp : IsLongestPath G p) (hLong : 1 < p.length) {i : ℕ} (hi : i < p.length)
    (ha : G.Adj a (p.getVert (i + 1))) (hb : G.Adj b (p.getVert i)) :
    p.support.toFinset = Finset.univ := by
  let l := p.take i
  let r := p.drop (i + 1)
  have hSplit : l.support ++ r.support = p.support := by
    have hle : (i + 1) ⊓ p.length = i + 1 := inf_eq_left.mpr (by omega)
    rw [show l.support = p.support.take (i + 1) from p.support_take i,
      show r.support = p.support.drop ((i + 1) ⊓ p.length) from p.drop_support_eq_support_drop_min _,
      hle, List.take_append_drop]
  have hDis : l.support.Disjoint r.support :=
    List.disjoint_of_nodup_append (hSplit.symm ▸ hp.1.support_nodup)
  have hNot : b ∉ l.support := fun h => hDis h r.end_mem_support
  let q := (l.concat hb.symm).append r.reverse
  have hq : q.IsPath := by
    refine path_append ((hp.1.take i).concat hNot hb.symm) (hp.1.drop (i + 1)).reverse ?_
    intro z hzl hzr
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hzl
    rw [Walk.support_reverse] at hzr
    exact hzl.resolve_left (fun ht => hDis ht (List.mem_reverse.mp hzr))
  have hqSupport (z) : z ∈ q.support ↔ z ∈ p.support := by
    rw [← hSplit]
    simp only [q, Walk.mem_support_append_iff, Walk.support_concat, List.mem_append,
      List.mem_singleton, Walk.support_reverse, List.mem_reverse]
    constructor
    · rintro ((hz | rfl) | hz)
      · exact Or.inl hz
      · exact Or.inr r.end_mem_support
      · exact Or.inr hz
    · rintro (hz | hz)
      · exact Or.inl (Or.inl hz)
      · exact Or.inr hz
  have hqLen : q.length = p.length := by
    simp only [q, l, r, Walk.length_append, Walk.length_concat, Walk.length_reverse,
      Walk.take_length, Walk.drop_length, inf_eq_left.mpr hi.le]
    omega
  let C := q.append ha.symm.toWalk
  have hDisTail : q.support.tail.Disjoint ha.symm.toWalk.support.tail := by
    rw [ha.symm.support_toWalk]
    apply List.disjoint_left.mpr
    intro z hz hza
    have he : z = a := by simpa using hza
    exact start_not_mem_tail hq (he ▸ hz)
  have hC : C.IsCycle := hq.isCycle_append ha.symm.isPath_toWalk hDisTail (Or.inl (hqLen.symm ▸ hLong))
  have hCLen : C.length = p.length + 1 := by
    simp only [C, Walk.length_append, Adj.length_toWalk, hqLen]
  have hCSupport (z) : z ∈ C.support ↔ z ∈ p.support := by
    simp only [C, Walk.mem_support_append_iff, hqSupport, Adj.support_toWalk, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro (hz | rfl | rfl)
      · exact hz
      · exact p.getVert_mem_support _
      · exact p.start_mem_support
    · exact Or.inl
  exact spans_of_cycle hG hp C hC hCLen hCSupport

private theorem endpoint_degree_bound [DecidableRel G.Adj] (hG : G.Connected)
    {p : G.Walk a b} (hp : IsLongestPath G p) (hdeg : 2 ≤ G.degree a) :
    p.support.toFinset = Finset.univ ∨ G.degree a + G.degree b ≤ p.length := by
  classical
  let L := (Finset.range p.length).filter (fun i => G.Adj a (p.getVert (i + 1)))
  let R := (Finset.range p.length).filter (fun i => G.Adj b (p.getVert i))
  have hLs : L ⊆ Finset.range p.length := fun _ h => (Finset.mem_filter.mp h).1
  have hRs : R ⊆ Finset.range p.length := fun _ h => (Finset.mem_filter.mp h).1
  have hL : G.degree a ≤ L.card := by
    change (G.neighborFinset a).card ≤ L.card
    have hSub : G.neighborFinset a ⊆ L.image (fun i => p.getVert (i + 1)) := by
      intro w hw
      have ha := (G.mem_neighborFinset a w).mp hw
      obtain ⟨j, he, hj⟩ := Walk.mem_support_iff_exists_getVert.mp (start_neighbor_mem hp ha)
      cases j with
      | zero => exact (ha.ne (p.getVert_zero.symm.trans he)).elim
      | succ i =>
        refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, he⟩
        rwa [he]
    exact (Finset.card_le_card hSub).trans Finset.card_image_le
  have hR : G.degree b ≤ R.card := by
    change (G.neighborFinset b).card ≤ R.card
    have hSub : G.neighborFinset b ⊆ R.image p.getVert := by
      intro w hw
      have hb := (G.mem_neighborFinset b w).mp hw
      obtain ⟨j, he, hj⟩ := Walk.mem_support_iff_exists_getVert.mp (end_neighbor_mem hp hb)
      have hne : j ≠ p.length := by
        intro e
        apply hb.ne
        simpa only [e, Walk.getVert_length] using he
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, he⟩
      rwa [he]
    exact (Finset.card_le_card hSub).trans Finset.card_image_le
  by_cases h : G.degree a + G.degree b ≤ p.length
  · exact Or.inr h
  · have hLong : 1 < p.length := by
      have hLC := Finset.card_le_card hLs
      rw [Finset.card_range] at hLC
      omega
    have hCross : ∃ i ∈ L, i ∈ R := by
      by_contra hn
      have hd : Disjoint L R := Finset.disjoint_left.mpr (fun i hi hr => hn ⟨i, hi, hr⟩)
      have hu := Finset.card_le_card (Finset.union_subset hLs hRs)
      rw [Finset.card_union_of_disjoint hd, Finset.card_range] at hu
      omega
    obtain ⟨i, hi, hir⟩ := hCross
    exact Or.inl (spans_of_crossing hG hp hLong
      (Finset.mem_range.mp (hLs hi)) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hir).2)

private theorem card_support {p : G.Walk a b} (hp : p.IsPath) :
    p.support.toFinset.card = p.length + 1 := by
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]

private theorem intersection_bound {p : G.Walk a b} {q : G.Walk c d}
    (hp : p.IsPath) (hq : q.IsPath) (h : n + k ≤ p.length + q.length + 2) :
    k ≤ (p.support.toFinset ∩ q.support.toFinset).card := by
  have hu := Finset.card_le_univ (p.support.toFinset ∪ q.support.toFinset)
  rw [Fintype.card_fin] at hu
  have he := Finset.card_union_add_card_inter p.support.toFinset q.support.toFinset
  rw [card_support hp, card_support hq] at he
  omega

/-- The smaller residual, in the connectivity range covered by published results. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 2 ≤ k → k ≤ 6 → ∀ (G : SimpleGraph (Fin n)), IsKConnected G k →
    ∀ (a b c d : Fin n) (p : G.Walk a b) (q : G.Walk c d),
      IsLongestPath G p → IsLongestPath G q → 2 * k ≤ p.length →
      p.length + q.length + 2 < n + k → k ≤ (p.support.toFinset ∩ q.support.toFinset).card

/-- The higher-connectivity residual with two supports below the counting bound. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 7 ≤ k → ∀ (G : SimpleGraph (Fin n)), IsKConnected G k →
    ∀ (a b c d : Fin n) (p : G.Walk a b) (q : G.Walk c d),
      IsLongestPath G p → IsLongestPath G q → 2 * k ≤ p.length →
      p.length + q.length + 2 < n + k → k ≤ (p.support.toFinset ∩ q.support.toFinset).card

theorem main : H1 → H2 → type_of% @OMA.S_hippchen_longest_paths_conjecture.main := by
  classical
  intro h1 h2 n k hk G hG a b c d p q hp hq
  have hConn := connected hk hG
  by_cases hOne : k = 1
  · obtain ⟨v, hv, hw⟩ := path_meeting hConn hp hq
    have hPos : 0 < (p.support.toFinset ∩ q.support.toFinset).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hv, List.mem_toFinset.mpr hw⟩⟩
    omega
  · have hpq : p.length = q.length := le_antisymm (hq.2 _ _ _ hp.1) (hp.2 _ _ _ hq.1)
    by_cases hCount : n + k ≤ p.length + q.length + 2
    · exact intersection_bound hp.1 hq.1 hCount
    · have hka := degree_ge_k hG a
      have hkb := degree_ge_k hG b
      have hWide : 2 * k ≤ p.length := by
        rcases endpoint_degree_bound hConn hp (by omega) with hSpan | hDeg
        · have hs : p.support.toFinset.card = n := by rw [hSpan, Finset.card_univ, Fintype.card_fin]
          rw [card_support hp.1] at hs
          have := hG.1
          omega
        · omega
      by_cases hSix : k ≤ 6
      · exact h1 n k (by omega) hSix G hG a b c d p q hp hq hWide (by omega)
      · exact h2 n k (by omega) G hG a b c d p q hp hq hWide (by omega)

end OMA.R_hippchen_longest_paths_conjecture_R1
