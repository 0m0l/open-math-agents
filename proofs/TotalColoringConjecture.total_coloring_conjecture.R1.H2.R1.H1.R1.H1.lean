import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H2_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `TotalColoringConjecture.total_coloring_conjecture.R1.H2.R1.H1.R1.H1`

Proves that every finite simple graph `G` with `G.maxDegree ≤ 2` is totally `4`-colourable.
Each connected component of `G` is either a path (decomposed via a longest path) or a cycle of
length `k ≥ 3` (decomposed via a simple cycle). Paths and even cycles receive alternating vertex
colours `{0, 1}` and edge colours `{2, 3}`, while odd cycles of length `k ≥ 3` receive an explicit
`4`-total-colouring; gluing component colourings across `G.ConnectedComponent` yields a global
`4`-total-colouring of `G`.
-/

namespace OMA.TotalColoringDegTwoH1

open SimpleGraph

private lemma path_decomp {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hconn : G.Connected)
    (hforest : G.IsAcyclic) (hd : ∀ w, G.degree w ≤ 2) :
    ∃ l : List W, l.Nodup ∧
      ∀ x y, G.Adj x y → ∃ (i : Fin l.length) (_ : i.val + 1 < l.length),
        s(x, y) = s(l[i.val], l[i.val + 1]) := by
  classical
  have _ : Nonempty W := hconn.nonempty
  obtain ⟨u, v, p, hp, longest⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have closed : ∀ x y, x ∈ p.support → G.Adj x y → y ∈ p.support := by
    intro x y hx hxy
    by_contra hy
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases hz : i = 0
    · subst i
      rw [Walk.getVert_zero] at hxy
      have h := longest y v (.cons hxy.symm p) (hp.cons hy)
      simp at h
    by_cases hlast : i = p.length
    · subst i
      rw [Walk.getVert_length] at hxy
      have hy' : y ∉ p.reverse.support := by simpa using hy
      have h := longest y u (.cons hxy.symm p.reverse) (hp.reverse.cons hy')
      simp at h
    have cardInternal := hp.ncard_neighborSet_toSubgraph_internal_eq_two hz (by omega : i < p.length)
    have sub : p.toSubgraph.neighborSet (p.getVert i) ⊆ G.neighborSet (p.getVert i) :=
      fun _ h' => p.toSubgraph.adj_sub h'
    have card : (G.neighborSet (p.getVert i)).ncard ≤ 2 :=
      (Nat.card_eq_fintype_card.trans (G.card_neighborSet_eq_degree (p.getVert i))).le.trans
        (hd (p.getVert i))
    have hsets := Set.eq_of_subset_of_ncard_le sub (card.trans_eq cardInternal.symm)
    have hin : y ∈ p.toSubgraph.neighborSet (p.getVert i) :=
      hsets.symm ▸ (show y ∈ G.neighborSet (p.getVert i) from hxy)
    exact hy (Walk.mem_support_of_adj_toSubgraph hin.symm)
  have transport : ∀ {a b : W} (q : G.Walk a b), a ∈ p.support → b ∈ p.support := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hab _ ih => exact fun ha => ih (closed _ _ ha hab)
  have allMem (x : W) : x ∈ p.support :=
    transport (hconn.preconnected u x).some p.start_mem_support
  let inc : p.toSubgraph.coe →g p.toSubgraph.spanningCoe := ⟨Subtype.val, fun h => h⟩
  have onto : Function.Surjective inc :=
    fun x => ⟨⟨x, p.mem_verts_toSubgraph.mpr (allMem x)⟩, rfl⟩
  have hc : p.toSubgraph.spanningCoe.Connected :=
    SimpleGraph.Connected.map inc onto p.toSubgraph_connected
  have tree : G.IsTree := ⟨hconn, hforest⟩
  have subgraph : G ≤ p.toSubgraph.spanningCoe :=
    (SimpleGraph.isTree_iff_minimal_connected.mp tree).2 hc p.toSubgraph.spanningCoe_le
  refine ⟨p.support, hp.support_nodup, ?_⟩
  intro x y h
  obtain ⟨j, hpair, hj⟩ := (p.toSubgraph_adj_iff).mp (subgraph h)
  have hlen := p.length_support
  have hj' : j + 1 < p.support.length := by omega
  refine ⟨⟨j, by omega⟩, hj', ?_⟩
  simpa only [Walk.support_getElem_eq_getVert] using hpair.symm

private lemma cycle_decomp {W : Type*} {F : SimpleGraph W} [Fintype W] [DecidableRel F.Adj]
    (hconn : F.Connected)
    (upper : ∀ x, F.degree x ≤ 2) (hcyc : ¬ F.IsAcyclic) :
    ∃ l : List W, l.Nodup ∧ 3 ≤ l.length ∧
      ∀ x y, F.Adj x y → ∃ i : Fin l.length,
        s(x, y) = s(l[i.val], l[(i.val + 1) % l.length]'(Nat.mod_lt _ (Fin.pos i))) := by
  classical
  obtain ⟨v, p, hp⟩ : ∃ (v : W) (p : F.Walk v v), p.IsCycle := by
    by_contra! ha
    exact hcyc (fun _ w => ha _ w)
  have closed : ∀ x ∈ p.toSubgraph.verts, ∀ y, F.Adj x y → p.toSubgraph.Adj x y := by
    intro x hx y hxy
    have eq : p.toSubgraph.neighborSet x = F.neighborSet x := by
      apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
      rw [hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hx)]
      exact (Nat.card_eq_fintype_card.trans (F.card_neighborSet_eq_degree x)).le.trans (upper x)
    change y ∈ p.toSubgraph.neighborSet x
    rw [eq]
    exact hxy
  have spans (x : W) : x ∈ p.toSubgraph.verts :=
    (hconn v x).mem_subgraphVerts closed (p.mem_verts_toSubgraph.mpr p.start_mem_support)
  let l := p.support.dropLast
  have length_eq : l.length = p.length := by simp [l]
  have three : 3 ≤ l.length := length_eq.symm ▸ hp.three_le_length
  have entry (n : ℕ) (h : n < l.length) : l[n] = p.getVert n := by
    simp [l, List.getElem_dropLast, p.support_getElem_eq_getVert]
  have wrap (n : ℕ) (hn : n ≤ l.length) :
      l[n % l.length]'(Nat.mod_lt _ (by omega)) = p.getVert n := by
    rw [entry]
    by_cases he : n = l.length
    · simp [he, length_eq]
    · rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨l, hp.nodup_dropLast_support, three, ?_⟩
  intro x y hxy
  obtain ⟨n, h, hn⟩ := p.toSubgraph_adj_iff.mp (closed x (spans x) y hxy)
  have hi : n < l.length := length_eq.symm ▸ hn
  refine ⟨⟨n, hi⟩, ?_⟩
  change s(x, y) = s(l[n], l[(n + 1) % l.length]'(Nat.mod_lt _ (by omega)))
  rw [entry, wrap (n + 1) (by omega)]
  exact h.symm

private lemma color_path {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) (L : List V) (hnd : L.Nodup)
    (hadj : ∀ u ∈ C.supp, ∀ v, G.Adj u v →
      ∃ (i : Fin L.length) (_ : i.val + 1 < L.length), s(u, v) = s(L[i.val], L[i.val + 1])) :
    ∃ (vc : V → Fin 4) (ec : Sym2 V → Fin 4),
      (∀ u ∈ C.supp, ∀ v, G.Adj u v → vc u ≠ vc v) ∧
      (∀ v ∈ C.supp, ∀ e f : G.edgeSet, e ≠ f →
        v ∈ (e : Sym2 V) → v ∈ (f : Sym2 V) → ec e.val ≠ ec f.val) ∧
      (∀ v ∈ C.supp, ∀ e : G.edgeSet, v ∈ (e : Sym2 V) → vc v ≠ ec e.val) := by
  classical
  let vc : V → Fin 4 := fun x => ⟨(List.idxOf x L) % 2, by omega⟩
  let ec : Sym2 V → Fin 4 := fun e =>
    if h : ∃ (i : Fin L.length) (_ : i.val + 1 < L.length), e = s(L[i.val], L[i.val + 1])
    then ⟨2 + (Classical.choose h).val % 2, by omega⟩ else ⟨0, by omega⟩
  have hvc (i : ℕ) (hi : i < L.length) : vc L[i] = ⟨i % 2, by omega⟩ := by
    ext
    dsimp only [vc]
    rw [hnd.idxOf_getElem i hi]
  have hec (i : ℕ) (hi : i + 1 < L.length) :
      ec s(L[i], L[i + 1]) = ⟨2 + i % 2, by omega⟩ := by
    have hex : ∃ (j : Fin L.length) (_ : j.val + 1 < L.length),
        s(L[i], L[i + 1]) = s(L[j.val], L[j.val + 1]) := ⟨⟨i, by omega⟩, hi, rfl⟩
    dsimp only [ec]
    rw [dif_pos hex]
    set j := Classical.choose hex
    obtain ⟨_, heq⟩ := Classical.choose_spec hex
    have hjeq : j.val = i := by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact (hnd.getElem_inj_iff.mp h1).symm
      · have h1' := hnd.getElem_inj_iff.mp h1
        have h2' := hnd.getElem_inj_iff.mp h2
        omega
    ext
    dsimp only
    rw [hjeq]
  refine ⟨vc, ec, ?_, ?_, ?_⟩
  · intro u hu v huv
    obtain ⟨i, hi, hpair⟩ := hadj u hu v huv
    rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hvc i.val i.isLt, hvc (i.val + 1) hi]
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    · rw [hvc (i.val + 1) hi, hvc i.val i.isLt]
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
  · intro v hv e f hef hve hvf
    have hew : G.Adj v (Sym2.Mem.other hve) :=
      G.mem_edgeSet.mp (by rw [Sym2.other_spec hve]; exact e.prop)
    obtain ⟨i, hi, hpe⟩ := hadj v hv _ hew
    rw [Sym2.other_spec hve] at hpe
    have hfw : G.Adj v (Sym2.Mem.other hvf) :=
      G.mem_edgeSet.mp (by rw [Sym2.other_spec hvf]; exact f.prop)
    obtain ⟨j, hj, hpf⟩ := hadj v hv _ hfw
    rw [Sym2.other_spec hvf] at hpf
    have hij : i.val ≠ j.val := by
      intro h
      have hij' : i = j := Fin.ext h
      subst hij'
      exact hef (Subtype.ext (hpe.trans hpf.symm))
    have hve' : v = L[i.val] ∨ v = L[i.val + 1] := Sym2.mem_iff.mp (hpe ▸ hve)
    have hvf' : v = L[j.val] ∨ v = L[j.val + 1] := Sym2.mem_iff.mp (hpf ▸ hvf)
    have hadj_idx : i.val = j.val + 1 ∨ j.val = i.val + 1 := by
      rcases hve' with rfl | rfl <;> rcases hvf' with hEq | hEq
      · exact absurd (hnd.getElem_inj_iff.mp hEq) hij
      · exact Or.inl (hnd.getElem_inj_iff.mp hEq)
      · exact Or.inr (hnd.getElem_inj_iff.mp hEq).symm
      · have hEq' := hnd.getElem_inj_iff.mp hEq
        omega
    rw [hpe, hpf, hec i.val hi, hec j.val hj]
    intro h
    have hv' := congrArg Fin.val h
    dsimp only at hv'
    omega
  · intro v hv e hve
    have hew : G.Adj v (Sym2.Mem.other hve) :=
      G.mem_edgeSet.mp (by rw [Sym2.other_spec hve]; exact e.prop)
    obtain ⟨i, hi, hpe⟩ := hadj v hv _ hew
    rw [Sym2.other_spec hve] at hpe
    rw [hpe, hec i.val hi]
    rcases Sym2.mem_iff.mp (hpe ▸ hve) with rfl | rfl
    · rw [hvc i.val i.isLt]
      intro h
      have hv' := congrArg Fin.val h
      dsimp only at hv'
      omega
    · rw [hvc (i.val + 1) hi]
      intro h
      have hv' := congrArg Fin.val h
      dsimp only at hv'
      omega

private lemma color_cycle {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) (L : List V) (hnd : L.Nodup) (h3 : 3 ≤ L.length)
    (hadj : ∀ u ∈ C.supp, ∀ v, G.Adj u v →
      ∃ i : Fin L.length,
        s(u, v) = s(L[i.val], L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Fin.pos i)))) :
    ∃ (vc : V → Fin 4) (ec : Sym2 V → Fin 4),
      (∀ u ∈ C.supp, ∀ v, G.Adj u v → vc u ≠ vc v) ∧
      (∀ v ∈ C.supp, ∀ e f : G.edgeSet, e ≠ f →
        v ∈ (e : Sym2 V) → v ∈ (f : Sym2 V) → ec e.val ≠ ec f.val) ∧
      (∀ v ∈ C.supp, ∀ e : G.edgeSet, v ∈ (e : Sym2 V) → vc v ≠ ec e.val) := by
  classical
  let k := L.length
  have hk3 : 3 ≤ k := h3
  have hmod (i : ℕ) (hi : i < k) : (i + 1) % k = if i = k - 1 then 0 else i + 1 := by
    split_ifs with h
    · rw [show i + 1 = k by omega, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  let vcFn : ℕ → Fin 4 := fun i =>
    if k % 2 = 0 then ⟨i % 2, by omega⟩
    else if i = k - 1 then ⟨2, by omega⟩ else ⟨i % 2, by omega⟩
  let ecFn : ℕ → Fin 4 := fun i =>
    if k % 2 = 0 then ⟨2 + i % 2, by omega⟩
    else if i = k - 1 then ⟨1, by omega⟩
    else if i = k - 2 then ⟨0, by omega⟩ else ⟨2 + i % 2, by omega⟩
  have hvc_adj (i : ℕ) (hi : i < k) : vcFn i ≠ vcFn ((i + 1) % k) := by
    rw [hmod i hi]
    intro h
    have hv := congrArg Fin.val h
    simp only [vcFn, apply_ite Fin.val] at hv
    split_ifs at hv <;> omega
  have hec_adj (i : ℕ) (hi : i < k) : ecFn i ≠ ecFn ((i + 1) % k) := by
    rw [hmod i hi]
    intro h
    have hv := congrArg Fin.val h
    simp only [ecFn, apply_ite Fin.val] at hv
    split_ifs at hv <;> omega
  have hinc1 (i : ℕ) (hi : i < k) : vcFn i ≠ ecFn i := by
    intro h
    have hv := congrArg Fin.val h
    simp only [vcFn, ecFn, apply_ite Fin.val] at hv
    split_ifs at hv <;> omega
  have hinc2 (i : ℕ) (hi : i < k) : vcFn ((i + 1) % k) ≠ ecFn i := by
    rw [hmod i hi]
    intro h
    have hv := congrArg Fin.val h
    simp only [vcFn, ecFn, apply_ite Fin.val] at hv
    split_ifs at hv <;> omega
  let vc : V → Fin 4 := fun x => vcFn (List.idxOf x L)
  let ec : Sym2 V → Fin 4 := fun e =>
    if h : ∃ i : Fin L.length,
        e = s(L[i.val], L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Fin.pos i)))
    then ecFn (Classical.choose h).val else ⟨0, by omega⟩
  have hvc (i : ℕ) (hi : i < L.length) : vc L[i] = vcFn i := by
    dsimp only [vc]
    rw [hnd.idxOf_getElem i hi]
  have hec (i : ℕ) (hi : i < L.length) :
      ec s(L[i], L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) = ecFn i := by
    have hex : ∃ j : Fin L.length,
        s(L[i], L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) =
          s(L[j.val], L[(j.val + 1) % L.length]'(Nat.mod_lt _ (Fin.pos j))) :=
      ⟨⟨i, hi⟩, rfl⟩
    dsimp only [ec]
    rw [dif_pos hex]
    set j := Classical.choose hex
    have heq := Classical.choose_spec hex
    have hjeq : j.val = i := by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact (hnd.getElem_inj_iff.mp h1).symm
      · have h1' : i = (j.val + 1) % k := hnd.getElem_inj_iff.mp h1
        have h2' : (i + 1) % k = j.val := hnd.getElem_inj_iff.mp h2
        rw [hmod j.val j.isLt] at h1'
        rw [hmod i hi] at h2'
        split_ifs at h1' h2' <;> omega
    rw [hjeq]
  refine ⟨vc, ec, ?_, ?_, ?_⟩
  · intro u hu v huv
    obtain ⟨i, hpair⟩ := hadj u hu v huv
    rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hvc i.val i.isLt, hvc _ (Nat.mod_lt _ (by omega))]
      exact hvc_adj i.val i.isLt
    · rw [hvc _ (Nat.mod_lt _ (by omega)), hvc i.val i.isLt]
      exact (hvc_adj i.val i.isLt).symm
  · intro v hv e f hef hve hvf
    have hew : G.Adj v (Sym2.Mem.other hve) :=
      G.mem_edgeSet.mp (by rw [Sym2.other_spec hve]; exact e.prop)
    obtain ⟨i, hpe⟩ := hadj v hv _ hew
    rw [Sym2.other_spec hve] at hpe
    have hfw : G.Adj v (Sym2.Mem.other hvf) :=
      G.mem_edgeSet.mp (by rw [Sym2.other_spec hvf]; exact f.prop)
    obtain ⟨j, hpf⟩ := hadj v hv _ hfw
    rw [Sym2.other_spec hvf] at hpf
    have hij : i.val ≠ j.val := by
      intro h
      have hij' : i = j := Fin.ext h
      subst hij'
      exact hef (Subtype.ext (hpe.trans hpf.symm))
    have hve' : v = L[i.val] ∨ v = L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Fin.pos i)) :=
      Sym2.mem_iff.mp (hpe ▸ hve)
    have hvf' : v = L[j.val] ∨ v = L[(j.val + 1) % L.length]'(Nat.mod_lt _ (Fin.pos j)) :=
      Sym2.mem_iff.mp (hpf ▸ hvf)
    rw [hpe, hpf, hec i.val i.isLt, hec j.val j.isLt]
    rcases hve' with rfl | rfl <;> rcases hvf' with hEq | hEq
    · exact absurd (hnd.getElem_inj_iff.mp hEq) hij
    · have hEq' : i.val = (j.val + 1) % k := hnd.getElem_inj_iff.mp hEq
      rw [hEq']
      exact (hec_adj j.val j.isLt).symm
    · have hEq' : (i.val + 1) % k = j.val := hnd.getElem_inj_iff.mp hEq
      rw [← hEq']
      exact hec_adj i.val i.isLt
    · have hEq' : (i.val + 1) % k = (j.val + 1) % k := hnd.getElem_inj_iff.mp hEq
      rw [hmod i.val i.isLt, hmod j.val j.isLt] at hEq'
      split_ifs at hEq' <;> omega
  · intro v hv e hve
    have hew : G.Adj v (Sym2.Mem.other hve) :=
      G.mem_edgeSet.mp (by rw [Sym2.other_spec hve]; exact e.prop)
    obtain ⟨i, hpe⟩ := hadj v hv _ hew
    rw [Sym2.other_spec hve] at hpe
    rw [hpe, hec i.val i.isLt]
    rcases Sym2.mem_iff.mp (hpe ▸ hve) with rfl | rfl
    · rw [hvc i.val i.isLt]
      exact hinc1 i.val i.isLt
    · rw [hvc _ (Nat.mod_lt _ (by omega))]
      exact hinc2 i.val i.isLt

private lemma exists_component_coloring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hdeg_ncard : ∀ x : V, (G.neighborSet x).ncard ≤ 2)
    (C : G.ConnectedComponent) :
    ∃ (vc : V → Fin 4) (ec : Sym2 V → Fin 4),
      (∀ u ∈ C.supp, ∀ v, G.Adj u v → vc u ≠ vc v) ∧
      (∀ v ∈ C.supp, ∀ e f : G.edgeSet, e ≠ f →
        v ∈ (e : Sym2 V) → v ∈ (f : Sym2 V) → ec e.val ≠ ec f.val) ∧
      (∀ v ∈ C.supp, ∀ e : G.edgeSet, v ∈ (e : Sym2 V) → vc v ≠ ec e.val) := by
  classical
  let H : SimpleGraph C.supp := G.induce C.supp
  have hdegH : ∀ x : C.supp, H.degree x ≤ 2 := by
    intro x
    have hsub : (Subtype.val '' H.neighborSet x) ⊆ G.neighborSet x.val := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    calc
      H.degree x = (H.neighborSet x).ncard :=
        (Nat.card_eq_fintype_card.trans (H.card_neighborSet_eq_degree x)).symm
      _ = (Subtype.val '' H.neighborSet x).ncard :=
        (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (G.neighborSet x.val).ncard := Set.ncard_le_ncard hsub
      _ ≤ 2 := hdeg_ncard x.val
  by_cases hacyc : H.IsAcyclic
  · obtain ⟨l, hnd, hadjH⟩ := path_decomp H C.connected_toSimpleGraph hacyc hdegH
    let L : List V := l.map Subtype.val
    refine color_path G C L (hnd.map Subtype.val_injective) ?_
    intro u hu v huv
    have hv : v ∈ C.supp := C.mem_supp_of_adj_mem_supp hu huv
    obtain ⟨i, hi, hpair⟩ := hadjH ⟨u, hu⟩ ⟨v, hv⟩ huv
    refine ⟨⟨i.val, by rw [List.length_map]; exact i.isLt⟩,
      by dsimp only; rw [List.length_map]; exact hi, ?_⟩
    have hm := congrArg (Sym2.map Subtype.val) hpair
    simpa only [L, Sym2.map_mk, List.getElem_map] using hm
  · obtain ⟨l, hnd, h3, hadjH⟩ := cycle_decomp (F := H) C.connected_toSimpleGraph hdegH hacyc
    let L : List V := l.map Subtype.val
    have hL3 : 3 ≤ L.length := by simpa only [L, List.length_map] using h3
    refine color_cycle G C L (hnd.map Subtype.val_injective) hL3 ?_
    intro u hu v huv
    have hv : v ∈ C.supp := C.mem_supp_of_adj_mem_supp hu huv
    obtain ⟨i, hpair⟩ := hadjH ⟨u, hu⟩ ⟨v, hv⟩ huv
    refine ⟨⟨i.val, by rw [List.length_map]; exact i.isLt⟩, ?_⟩
    have hm := congrArg (Sym2.map Subtype.val) hpair
    simpa only [L, Sym2.map_mk, List.length_map, List.getElem_map] using hm

end OMA.TotalColoringDegTwoH1

theorem OMA.solution :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro V _ _ G _ hmax
  have hdeg_ncard : ∀ x : V, (G.neighborSet x).ncard ≤ 2 := fun x =>
    (Nat.card_eq_fintype_card.trans (G.card_neighborSet_eq_degree x)).le.trans
      ((G.degree_le_maxDegree x).trans hmax)
  choose vc ec hvv hee hve using
    OMA.TotalColoringDegTwoH1.exists_component_coloring G hdeg_ncard
  have hedge_comp (e : G.edgeSet) (v : V) (hv : v ∈ (e : Sym2 V)) :
      G.connectedComponentMk e.val.out.1 = G.connectedComponentMk v := by
    by_cases h : e.val.out.1 = v
    · rw [h]
    · have hpair : (e : Sym2 V) = s(e.val.out.1, v) :=
        (Sym2.mem_and_mem_iff h).mp ⟨Sym2.out_fst_mem _, hv⟩
      have hadj : G.Adj e.val.out.1 v := G.mem_edgeSet.mp (hpair ▸ e.prop)
      exact SimpleGraph.ConnectedComponent.sound hadj.reachable
  refine ⟨fun x => match x with
    | Sum.inl v => vc (G.connectedComponentMk v) v
    | Sum.inr e => ec (G.connectedComponentMk e.val.out.1) e.val, ?_, ?_, ?_⟩
  · intro u v huv
    dsimp only
    rw [← SimpleGraph.ConnectedComponent.sound huv.reachable]
    exact hvv (G.connectedComponentMk u) u rfl v huv
  · rintro e f hef ⟨v, hve', hvf'⟩
    dsimp only
    rw [hedge_comp e v hve', hedge_comp f v hvf']
    exact hee (G.connectedComponentMk v) v rfl e f hef hve' hvf'
  · intro v e hve'
    dsimp only
    rw [hedge_comp e v hve']
    exact hve (G.connectedComponentMk v) v rfl e hve'
