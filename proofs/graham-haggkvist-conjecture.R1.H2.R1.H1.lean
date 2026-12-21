import OMAReductions.R_graham_haggkvist_conjecture_R1_H2_R1

/-!
# Proof of graham-haggkvist-conjecture.R1.H2.R1.H1: P_3-decomposition of 6-regular graphs

Proves `OMA.R_graham_haggkvist_conjecture_R1_H2_R1.H1` unconditionally: every finite `6`-regular
simple graph decomposes into edge-disjoint copies of the 3-edge path `P_3`.

Method:
1. Give `G` an Eulerian orientation `D` with out-degree and in-degree both equal to `3`
   (`eulerian_regular_orientation`), and decompose `D` into `3` edge-disjoint permutations
   `σ : Fin 3 → (V ≃ V)` via König/Hall 1-factorization (`one_factorization`).
2. Set `π = σ 0 : Equiv.Perm V`. Because `G` is loopless and `D` is asymmetric, `π v ≠ v` and
   `π (π v) ≠ v` for every `v : V`, so every orbit of `π` has length at least `3`.
3. For each `v : V`, form the 4-vertex path
   `(pickOut v (s v), v, π v, pickOut' (π v) (s (π v)))`
   where `pickOut v 0 = σ 1 v`, `pickOut v 1 = σ 2 v`,
   `pickOut' v 0 = σ 2 v`, `pickOut' v 1 = σ 1 v`.
   Each `σ 0`-arc `(v, π v)` is used once as the middle edge `(1, 2)`, and each `σ 1`- and
   `σ 2`-arc leaving `a` is used once (either as `(0, 1)` of `v = a`, or as `(2, 3)` of
   `v = π.symm a`), depending on `s a`.
4. Choose `s : V → Fin 2` via `perm_orbit_switch` so that
   `pickOut v (s v) ≠ pickOut' (π v) (s (π v))` for every `v : V`.
5. Transport along the isomorphism `pathSimpleGraph 4 ≃g T`.
-/

open scoped BigOperators
open OMA.S_graham_haggkvist_conjecture

namespace OMA.P_graham_haggkvist_conjecture_R1_H2_R1_H1

/-! ### Section 1: Path graph and isomorphism transport -/

private def pathSimpleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private lemma pathSimpleGraph_edgeFinset_card (m : ℕ)
    [Fintype (pathSimpleGraph (m + 1)).edgeSet] :
    (pathSimpleGraph (m + 1)).edgeFinset.card = m := by
  classical
  let f : Fin m → Sym2 (Fin (m + 1)) := fun i =>
    s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)
  have hfinj : Function.Injective f := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa using congrArg Fin.val h1)
    · have hv1 : i.1 = j.1 + 1 := congrArg Fin.val h1
      have hv2 : i.1 + 1 = j.1 := congrArg Fin.val h2
      omega
  have heq : (pathSimpleGraph (m + 1)).edgeFinset = Finset.univ.image f := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
      change (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ↔
        ∃ k : Fin m, f k = s(i, j)
      constructor
      · rintro (h | h)
        · refine ⟨⟨i.1, by omega⟩, ?_⟩
          apply Sym2.eq_iff.mpr
          left
          exact ⟨Fin.ext rfl, Fin.ext h⟩
        · refine ⟨⟨j.1, by omega⟩, ?_⟩
          apply Sym2.eq_iff.mpr
          right
          exact ⟨Fin.ext rfl, Fin.ext h⟩
      · rintro ⟨k, hk⟩
        rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have hv1 : k.1 = i.1 := congrArg Fin.val h1
          have hv2 : k.1 + 1 = j.1 := congrArg Fin.val h2
          omega
        · right
          have hv1 : k.1 = j.1 := congrArg Fin.val h1
          have hv2 : k.1 + 1 = i.1 := congrArg Fin.val h2
          omega
  rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_fin]

private lemma tree_iso_pathSimpleGraph {m : ℕ} (T : SimpleGraph (Fin (m + 1)))
    (hT : T.IsTree) (hdiam : ∃ x y : Fin (m + 1), T.dist x y = m) :
    Nonempty (pathSimpleGraph (m + 1) ≃g T) := by
  classical
  obtain ⟨x, y, hxy⟩ := hdiam
  obtain ⟨p0, hp0len⟩ := hT.connected.exists_walk_length_eq_dist x y
  let p : T.Walk x y := p0.bypass
  have hp : p.IsPath := p0.bypass_isPath
  have hplen_le : p.length ≤ m := by
    calc p.length ≤ p0.length := p0.length_bypass_le_length
      _ = T.dist x y := hp0len
      _ = m := hxy
  have hplen_ge : m ≤ p.length := hxy.symm.trans_le (SimpleGraph.dist_le p)
  have hplen : p.length = m := Nat.le_antisymm hplen_le hplen_ge
  let f : Fin (m + 1) → Fin (m + 1) := fun i => p.getVert i.1
  have hfinj : Function.Injective f := by
    intro i j hij
    have hi : i.1 < p.support.length := by rw [SimpleGraph.Walk.length_support, hplen]; exact i.2
    have hj : j.1 < p.support.length := by rw [SimpleGraph.Walk.length_support, hplen]; exact j.2
    have hgi : p.support[i.1]'hi = p.getVert i.1 :=
      (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
    have hgj : p.support[j.1]'hj = p.getVert j.1 :=
      (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
    have hnd := List.nodup_iff_injective_getElem.mp hp.support_nodup
    have hval : (⟨i.1, hi⟩ : Fin p.support.length) = ⟨j.1, hj⟩ :=
      hnd (hgi.trans (hij.trans hgj.symm))
    exact Fin.ext (by simpa using congrArg Fin.val hval)
  let e : Fin (m + 1) ≃ Fin (m + 1) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  have hmap_adj : ∀ {i j : Fin (m + 1)}, (pathSimpleGraph (m + 1)).Adj i j → T.Adj (e i) (e j) := by
    rintro i j (h | h)
    · have hi : i.1 < p.length := by omega
      have h1 := p.adj_getVert_succ hi
      change T.Adj (p.getVert i.1) (p.getVert j.1)
      rw [← h]
      exact h1
    · have hj : j.1 < p.length := by omega
      have h1 := p.adj_getVert_succ hj
      change T.Adj (p.getVert i.1) (p.getVert j.1)
      rw [← h]
      exact h1.symm
  have hedge_sub : (pathSimpleGraph (m + 1)).edgeFinset.image (Sym2.map e) ⊆ T.edgeFinset := by
    intro ed hed
    rcases Finset.mem_image.mp hed with ⟨ed0, hed0, rfl⟩
    induction ed0 using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeFinset] at hed0 ⊢
      exact hmap_adj hed0
  have hcard_eq : ((pathSimpleGraph (m + 1)).edgeFinset.image (Sym2.map e)).card =
      T.edgeFinset.card := by
    have hTc := hT.card_edgeFinset
    rw [Fintype.card_fin] at hTc
    rw [Finset.card_image_of_injective _ (Sym2.map.injective e.injective),
      pathSimpleGraph_edgeFinset_card]
    omega
  have hedge_eq : (pathSimpleGraph (m + 1)).edgeFinset.image (Sym2.map e) = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le hedge_sub hcard_eq.ge
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro i j
  constructor
  · intro hadj
    have hmem : s(e i, e j) ∈ (pathSimpleGraph (m + 1)).edgeFinset.image (Sym2.map e) := by
      rw [hedge_eq, SimpleGraph.mem_edgeFinset]
      exact hadj
    rcases Finset.mem_image.mp hmem with ⟨ed0, hed0, hed_eq⟩
    have hsym : Sym2.map e s(i, j) = Sym2.map e ed0 := hed_eq.symm
    have h0 : s(i, j) = ed0 := Sym2.map.injective e.injective hsym
    rw [← h0, SimpleGraph.mem_edgeFinset] at hed0
    exact hed0
  · exact hmap_adj

private lemma hasTDecomposition_of_iso {m : ℕ} {T₁ T₂ : SimpleGraph (Fin (m + 1))}
    (iso : T₁ ≃g T₂) {V : Type} {G : SimpleGraph V}
    (h : HasTDecomposition T₁ G) : HasTDecomposition T₂ G := by
  obtain ⟨k, φ, hinj, hcov⟩ := h
  refine ⟨k, fun i => (φ i).comp iso.symm.toHom, ?_, ?_⟩
  · intro i
    exact (hinj i).comp iso.symm.injective
  · intro e he
    obtain ⟨⟨i₀, e₀⟩, ⟨he₀, hmap₀⟩, huniq₀⟩ := hcov e he
    refine ⟨(i₀, Sym2.map iso e₀), ⟨?_, ?_⟩, ?_⟩
    · induction e₀ using Sym2.ind with
      | _ a b => exact iso.map_rel_iff.mpr he₀
    · dsimp only
      rw [Sym2.map_map]
      have hfun : (⇑((φ i₀).comp iso.symm.toHom) ∘ ⇑iso) = ⇑(φ i₀) := by
        funext x
        change φ i₀ (iso.symm (iso x)) = φ i₀ x
        rw [iso.symm_apply_apply]
      rw [hfun]
      exact hmap₀
    · rintro ⟨i', e'⟩ ⟨he', hmap'⟩
      have he1 : Sym2.map iso.symm e' ∈ T₁.edgeSet := by
        induction e' using Sym2.ind with
        | _ a b => exact iso.symm.map_rel_iff.mpr he'
      have hmap1 : Sym2.map ⇑(φ i') (Sym2.map iso.symm e') = e := by
        rw [Sym2.map_map]
        exact hmap'
      have heq := huniq₀ (i', Sym2.map iso.symm e') ⟨he1, hmap1⟩
      have hi : i' = i₀ := congrArg Prod.fst heq
      have he_eq : Sym2.map iso.symm e' = e₀ := congrArg Prod.snd heq
      refine Prod.ext hi ?_
      have := congrArg (Sym2.map iso) he_eq
      rw [Sym2.map_map] at this
      have hid : (⇑iso ∘ ⇑iso.symm) = id := by
        funext x
        exact iso.apply_symm_apply x
      rw [hid, Sym2.map_id, id_eq] at this
      exact this

/-! ### Section 2: Eulerian orientation of finite 2m-regular simple graphs -/

private lemma exists_cycle_of_even_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v : V, Even (G.degree v))
    (hne : G.edgeFinset.Nonempty) :
    ∃ (k : ℕ) (_hk : 3 ≤ k) (c : Fin k → V),
      Function.Injective c ∧
      ∀ i : Fin k, G.Adj (c i) (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
  classical
  let P : ℕ → Prop := fun len =>
    ∃ L : List V, L.length = len ∧ L.Nodup ∧ L.IsChain G.Adj
  have hP2 : P 2 := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := (SimpleGraph.mem_edgeFinset).mp he
      have hne_uv : u ≠ v := G.ne_of_adj huv
      refine ⟨[u, v], rfl, ?_, ?_⟩
      · simp [hne_uv]
      · simp [huv]
  have hP_bdd : ∀ len, P len → len ≤ Fintype.card V := by
    rintro len ⟨L, rfl, hnd, _⟩
    simpa using hnd.length_le_card
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter P
  have hS_ne : S.Nonempty := by
    refine ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hP2⟩⟩
    have := hP_bdd 2 hP2
    omega
  let M := S.max' hS_ne
  have hM_mem : M ∈ S := Finset.max'_mem S hS_ne
  have hPM : P M := (Finset.mem_filter.mp hM_mem).2
  have h2_le_M : 2 ≤ M := by
    have h2S : 2 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hP_bdd 2 hP2; omega), hP2⟩
    exact Finset.le_max' S 2 h2S
  have hM_max : ∀ len, P len → len ≤ M := by
    intro len hPlen
    have hlenS : len ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_bdd len hPlen)), hPlen⟩
    exact Finset.le_max' S len hlenS
  rcases hPM with ⟨L, hLlen, hLnd, hLch⟩
  match hL : L with
  | [] => simp at hLlen; omega
  | [x] => simp at hLlen; omega
  | x :: y :: rest =>
    subst hL
    have hxy : G.Adj x y := by
      cases hLch with
      | cons_cons h _ => exact h
    have hy_mem : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hxy
    have hdeg_pos : 0 < G.degree x := Finset.card_pos.mpr ⟨y, hy_mem⟩
    have hdeg_ge2 : 2 ≤ G.degree x := by
      rcases heven x with ⟨t, ht⟩
      omega
    have hex_z : ∃ z ∈ G.neighborFinset x, z ≠ y := by
      have hcard : 1 < (G.neighborFinset x).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        omega
      rcases Finset.exists_mem_ne hcard y with ⟨z, hz, hzy⟩
      exact ⟨z, hz, hzy⟩
    rcases hex_z with ⟨z, hz_nb, hzy⟩
    have hxz : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp hz_nb
    have hzx : G.Adj z x := hxz.symm
    have hz_mem_L : z ∈ x :: y :: rest := by
      by_contra hz_not
      have hL'nd : (z :: x :: y :: rest).Nodup := List.nodup_cons.mpr ⟨hz_not, hLnd⟩
      have hL'ch : (z :: x :: y :: rest).IsChain G.Adj := List.IsChain.cons_cons hzx hLch
      have hP' : P (M + 1) := ⟨z :: x :: y :: rest, by simp [hLlen], hL'nd, hL'ch⟩
      have := hM_max (M + 1) hP'
      omega
    have hzx_ne : z ≠ x := G.ne_of_adj hzx
    have hz_idx_lt : (x :: y :: rest).idxOf z < (x :: y :: rest).length :=
      List.idxOf_lt_length_of_mem hz_mem_L
    set idx := (x :: y :: rest).idxOf z with hidx_def
    have hidx_get : (x :: y :: rest)[idx]'hz_idx_lt = z := List.getElem_idxOf hz_idx_lt
    have hidx_ne0 : idx ≠ 0 := by
      intro h0
      have : (x :: y :: rest)[0] = z := by simpa [h0] using hidx_get
      exact hzx_ne this.symm
    have hidx_ne1 : idx ≠ 1 := by
      intro h1
      have : (x :: y :: rest)[1] = z := by simpa [h1] using hidx_get
      exact hzy this.symm
    let k := idx + 1
    have hk3 : 3 ≤ k := by omega
    have hk_le : k ≤ (x :: y :: rest).length := by omega
    refine ⟨k, hk3, fun i => (x :: y :: rest)[i.1]'(by omega), ?_, ?_⟩
    · intro i j hij
      have hnodup_get := List.nodup_iff_injective_getElem.mp hLnd
      have hij' : (x :: y :: rest)[(⟨i.1, by omega⟩ : Fin (x :: y :: rest).length).1] =
          (x :: y :: rest)[(⟨j.1, by omega⟩ : Fin (x :: y :: rest).length).1] := hij
      have := hnodup_get hij'
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · intro i
      dsimp only
      by_cases hlast : i.1 + 1 = k
      · have hi_eq : i.1 = idx := by omega
        have hmod : (i.1 + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        have hleft : (x :: y :: rest)[i.1]'(by omega) = z := by
          simpa [hi_eq] using hidx_get
        have hright : (x :: y :: rest)[(i.1 + 1) % k]'(by omega) = x := by
          simp [hmod]
        rw [hleft, hright]
        exact hzx
      · have hlt_k : i.1 + 1 < k := by omega
        have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt hlt_k
        have hchain_get := List.isChain_iff_getElem.mp hLch
        have hres := hchain_get i.1 (by omega)
        simpa [hmod] using hres

private lemma exists_eulerian_orientation {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card ≤ m →
      (∀ v : V, Even (G.degree v)) →
      ∃ D : Finset (V × V),
        (∀ u v, G.Adj u v ↔ ((u, v) ∈ D ∨ (v, u) ∈ D)) ∧
        (∀ u v, ¬ ((u, v) ∈ D ∧ (v, u) ∈ D)) ∧
        (∀ v, (Finset.univ.filter (fun w => (v, w) ∈ D)).card =
              (Finset.univ.filter (fun w => (w, v) ∈ D)).card) := by
  intro m
  induction m with
  | zero =>
    intro G _ hcard _
    have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨∅, ?_, ?_, ?_⟩
    · intro u v
      simp only [Finset.notMem_empty, or_self, iff_false]
      intro hadj
      have : s(u, v) ∈ G.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hadj
      rw [hempty] at this
      exact Finset.notMem_empty _ this
    · intro u v; simp
    · intro v; simp
  | succ m ih =>
    intro G _ hcard heven
    by_cases hempty : G.edgeFinset = ∅
    · refine ⟨∅, ?_, ?_, ?_⟩
      · intro u v
        simp only [Finset.notMem_empty, or_self, iff_false]
        intro hadj
        have : s(u, v) ∈ G.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hadj
        rw [hempty] at this
        exact Finset.notMem_empty _ this
      · intro u v; simp
      · intro v; simp
    · have hne : G.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      rcases exists_cycle_of_even_deg G heven hne with ⟨k, hk3, c, hc_inj, hc_adj⟩
      let next : Fin k → Fin k := fun i => ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      let prev : Fin k → Fin k := fun i => ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      have hnext_prev : ∀ i : Fin k, next (prev i) = i := by
        intro i
        apply Fin.ext
        dsimp [next, prev]
        have hi := i.2
        by_cases h0 : i.1 = 0
        · have hsub : (0 + k - 1) % k = k - 1 := by
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [h0, hsub, Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have h1 : (i.1 + k - 1) % k = i.1 - 1 := by
            have : i.1 + k - 1 = (i.1 - 1) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
      have hprev_next : ∀ i : Fin k, prev (next i) = i := by
        intro i
        apply Fin.ext
        dsimp [next, prev]
        have hi := i.2
        by_cases hlast : i.1 + 1 = k
        · have hmod0 : (i.1 + 1) % k = 0 := by rw [hlast, Nat.mod_self]
          rw [hmod0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hmod1 : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod1]
          have : i.1 + 1 + k - 1 = i.1 + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hnext_next_ne : ∀ i : Fin k, next (next i) ≠ i := by
        intro i h
        have hv : ((i.1 + 1) % k + 1) % k = i.1 := congrArg Fin.val h
        have hi := i.2
        have hmod2 : ((i.1 + 1) % k + 1) % k = (i.1 + 2) % k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod2] at hv
        by_cases h1 : i.1 + 2 < k
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · have : (i.1 + 2) % k = i.1 + 2 - k := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [this] at hv; omega
      let EC : Finset (V × V) := Finset.univ.image (fun i : Fin k => (c i, c (next i)))
      let ECsym : Set (Sym2 V) := {e | ∃ i : Fin k, e = s(c i, c (next i))}
      let G' : SimpleGraph V := G.deleteEdges ECsym
      classical
      have hEC_mem : ∀ u v, (u, v) ∈ EC ↔ ∃ i : Fin k, u = c i ∧ v = c (next i) := by
        intro u v
        simp only [EC, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨i, h1, h2⟩; exact ⟨i, h1.symm, h2.symm⟩
        · rintro ⟨i, h1, h2⟩; exact ⟨i, h1.symm, h2.symm⟩
      have hEC_no_rev : ∀ u v, ¬ ((u, v) ∈ EC ∧ (v, u) ∈ EC) := by
        rintro u v ⟨huv, hvu⟩
        rcases (hEC_mem u v).mp huv with ⟨i, rfl, rfl⟩
        rcases (hEC_mem _ _).mp hvu with ⟨j, hj1, hj2⟩
        have h1 : next i = j := hc_inj hj1
        have h2 : i = next j := hc_inj hj2
        rw [← h1] at h2
        exact hnext_next_ne i h2.symm
      have hEC_sub_G : ∀ u v, (u, v) ∈ EC → G.Adj u v := by
        intro u v h
        rcases (hEC_mem u v).mp h with ⟨i, rfl, rfl⟩
        exact hc_adj i
      have hG'_adj : ∀ u v, G'.Adj u v ↔ G.Adj u v ∧ (u, v) ∉ EC ∧ (v, u) ∉ EC := by
        intro u v
        simp only [G', SimpleGraph.deleteEdges_adj, ECsym, Set.mem_ofPred_eq, not_exists]
        constructor
        · rintro ⟨hadj, hnot⟩
          refine ⟨hadj, ?_, ?_⟩
          · intro hmem
            rcases (hEC_mem u v).mp hmem with ⟨i, rfl, rfl⟩
            exact hnot i rfl
          · intro hmem
            rcases (hEC_mem v u).mp hmem with ⟨i, rfl, rfl⟩
            exact hnot i (Sym2.eq_swap)
        · rintro ⟨hadj, h1, h2⟩
          refine ⟨hadj, ?_⟩
          intro i heq
          rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact h1 ((hEC_mem u v).mpr ⟨i, hu, hv⟩)
          · exact h2 ((hEC_mem v u).mpr ⟨i, hv, hu⟩)
      have hG'_card_lt : G'.edgeFinset.card < G.edgeFinset.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le ECsym) he
        · intro heq
          let i0 : Fin k := ⟨0, by omega⟩
          have hmem : s(c i0, c (next i0)) ∈ G.edgeFinset :=
            (SimpleGraph.mem_edgeFinset).mpr (hc_adj i0)
          rw [← heq, SimpleGraph.mem_edgeFinset] at hmem
          exact ((hG'_adj _ _).mp hmem).2.1 ((hEC_mem _ _).mpr ⟨i0, rfl, rfl⟩)
      have hEC_deg_out : ∀ v : V,
          (Finset.univ.filter (fun w => (v, w) ∈ EC)).card = if ∃ i, c i = v then 1 else 0 := by
        intro v
        by_cases hv : ∃ i, c i = v
        · rcases hv with ⟨i, rfl⟩
          rw [if_pos ⟨i, rfl⟩]
          have hset : Finset.univ.filter (fun w => (c i, w) ∈ EC) = {c (next i)} := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hEC_mem]
            constructor
            · rintro ⟨j, hj1, rfl⟩
              rw [hc_inj hj1]
            · rintro rfl; exact ⟨i, rfl, rfl⟩
          rw [hset, Finset.card_singleton]
        · rw [if_neg hv]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _ hmem
          rcases (hEC_mem v w).mp hmem with ⟨i, hi, _⟩
          exact hv ⟨i, hi.symm⟩
      have hEC_deg_in : ∀ v : V,
          (Finset.univ.filter (fun w => (w, v) ∈ EC)).card = if ∃ i, c i = v then 1 else 0 := by
        intro v
        by_cases hv : ∃ i, c i = v
        · rcases hv with ⟨i, rfl⟩
          rw [if_pos ⟨i, rfl⟩]
          have hset : Finset.univ.filter (fun w => (w, c i) ∈ EC) = {c (prev i)} := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hEC_mem]
            constructor
            · rintro ⟨j, rfl, hj2⟩
              have : next j = i := (hc_inj hj2).symm
              rw [← hprev_next j, this]
            · rintro rfl; exact ⟨prev i, rfl, by rw [hnext_prev]⟩
          rw [hset, Finset.card_singleton]
        · rw [if_neg hv]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _ hmem
          rcases (hEC_mem w v).mp hmem with ⟨i, _, hi⟩
          exact hv ⟨next i, hi.symm⟩
      have hG'_even : ∀ v : V, Even (G'.degree v) := by
        intro v
        have hpart : G.neighborFinset v =
            G'.neighborFinset v ∪
              (Finset.univ.filter (fun w => (v, w) ∈ EC)) ∪
              (Finset.univ.filter (fun w => (w, v) ∈ EC)) := by
          ext w
          simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
            Finset.mem_univ, true_and, hG'_adj]
          constructor
          · intro hadj
            by_cases h1 : (v, w) ∈ EC
            · exact Or.inl (Or.inr h1)
            · by_cases h2 : (w, v) ∈ EC
              · exact Or.inr h2
              · exact Or.inl (Or.inl ⟨hadj, h1, h2⟩)
          · rintro ((⟨hadj, _, _⟩ | h1) | h2)
            · exact hadj
            · exact hEC_sub_G v w h1
            · exact (hEC_sub_G w v h2).symm
        have hdisj1 : Disjoint (G'.neighborFinset v) (Finset.univ.filter (fun w => (v, w) ∈ EC)) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact ((hG'_adj v w).mp ((SimpleGraph.mem_neighborFinset G' v w).mp hw1)).2.1
            (Finset.mem_filter.mp hw2).2
        have hdisj2 : Disjoint (G'.neighborFinset v ∪ Finset.univ.filter (fun w => (v, w) ∈ EC))
            (Finset.univ.filter (fun w => (w, v) ∈ EC)) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          have h2 : (w, v) ∈ EC := (Finset.mem_filter.mp hw2).2
          rcases Finset.mem_union.mp hw1 with h1 | h1
          · exact ((hG'_adj v w).mp ((SimpleGraph.mem_neighborFinset G' v w).mp h1)).2.2 h2
          · exact hEC_no_rev v w ⟨(Finset.mem_filter.mp h1).2, h2⟩
        have hdeg_eq : G.degree v = G'.degree v +
            (Finset.univ.filter (fun w => (v, w) ∈ EC)).card +
            (Finset.univ.filter (fun w => (w, v) ∈ EC)).card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
            hpart, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
        rw [hEC_deg_out v, hEC_deg_in v] at hdeg_eq
        rcases heven v with ⟨t, ht⟩
        by_cases hv : ∃ i, c i = v
        · rw [if_pos hv] at hdeg_eq
          refine ⟨t - 1, ?_⟩
          omega
        · rw [if_neg hv] at hdeg_eq
          refine ⟨t, ?_⟩
          omega
      rcases ih G' (by omega) hG'_even with ⟨D', hD'_adj, hD'_asym, hD'_bal⟩
      have hdisj_D : Disjoint D' EC := by
        rw [Finset.disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        have hga : G'.Adj u v := (hD'_adj u v).mpr (Or.inl h1)
        exact ((hG'_adj u v).mp hga).2.1 h2
      refine ⟨D' ∪ EC, ?_, ?_, ?_⟩
      · intro u v
        simp only [Finset.mem_union]
        constructor
        · intro hadj
          by_cases h1 : (u, v) ∈ EC
          · exact Or.inl (Or.inr h1)
          · by_cases h2 : (v, u) ∈ EC
            · exact Or.inr (Or.inr h2)
            · rcases (hD'_adj u v).mp ((hG'_adj u v).mpr ⟨hadj, h1, h2⟩) with hd | hd
              · exact Or.inl (Or.inl hd)
              · exact Or.inr (Or.inl hd)
        · rintro ((h | h) | (h | h))
          · exact ((hG'_adj u v).mp ((hD'_adj u v).mpr (Or.inl h))).1
          · exact hEC_sub_G u v h
          · exact ((hG'_adj u v).mp ((hD'_adj u v).mpr (Or.inr h))).1
          · exact (hEC_sub_G v u h).symm
      · rintro u v ⟨h1, h2⟩
        rcases Finset.mem_union.mp h1 with hd1 | he1 <;> rcases Finset.mem_union.mp h2 with hd2 | he2
        · exact hD'_asym u v ⟨hd1, hd2⟩
        · exact ((hG'_adj u v).mp ((hD'_adj u v).mpr (Or.inl hd1))).2.2 he2
        · exact ((hG'_adj u v).mp ((hD'_adj u v).mpr (Or.inr hd2))).2.1 he1
        · exact hEC_no_rev u v ⟨he1, he2⟩
      · intro v
        have hout : Finset.univ.filter (fun w => (v, w) ∈ D' ∪ EC) =
            Finset.univ.filter (fun w => (v, w) ∈ D') ∪ Finset.univ.filter (fun w => (v, w) ∈ EC) := by
          ext w; simp
        have hin : Finset.univ.filter (fun w => (w, v) ∈ D' ∪ EC) =
            Finset.univ.filter (fun w => (w, v) ∈ D') ∪ Finset.univ.filter (fun w => (w, v) ∈ EC) := by
          ext w; simp
        have hdo : Disjoint (Finset.univ.filter (fun w => (v, w) ∈ D'))
            (Finset.univ.filter (fun w => (v, w) ∈ EC)) := by
          rw [Finset.disjoint_left]
          intro w h1 h2
          exact Finset.disjoint_left.mp hdisj_D (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hdi : Disjoint (Finset.univ.filter (fun w => (w, v) ∈ D'))
            (Finset.univ.filter (fun w => (w, v) ∈ EC)) := by
          rw [Finset.disjoint_left]
          intro w h1 h2
          exact Finset.disjoint_left.mp hdisj_D (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        rw [hout, hin, Finset.card_union_of_disjoint hdo, Finset.card_union_of_disjoint hdi,
          hD'_bal v, hEC_deg_out v, hEC_deg_in v]

private lemma eulerian_regular_orientation {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ)
    (hreg : ∀ v : V, (G.neighborSet v).ncard = 2 * m) :
    ∃ D : Finset (V × V),
      (∀ u v, G.Adj u v ↔ ((u, v) ∈ D ∨ (v, u) ∈ D)) ∧
      (∀ u v, ¬ ((u, v) ∈ D ∧ (v, u) ∈ D)) ∧
      (∀ v, (Finset.univ.filter fun w => (v, w) ∈ D).card = m) ∧
      (∀ v, (Finset.univ.filter fun w => (w, v) ∈ D).card = m) := by
  have hdeg : ∀ v : V, G.degree v = 2 * m := by
    intro v
    have h1 : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
      rw [← Set.ncard_coe_finset (G.neighborFinset v), SimpleGraph.coe_neighborFinset]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← h1, hreg v]
  have heven : ∀ v : V, Even (G.degree v) := fun v => ⟨m, by rw [hdeg v]; omega⟩
  obtain ⟨D, hD_adj, hD_asym, hD_bal⟩ := exists_eulerian_orientation G.edgeFinset.card G le_rfl heven
  refine ⟨D, hD_adj, hD_asym, ?_, ?_⟩
  · intro v
    have hpart : G.neighborFinset v =
        Finset.univ.filter (fun w => (v, w) ∈ D) ∪ Finset.univ.filter (fun w => (w, v) ∈ D) := by
      ext w
      simp [SimpleGraph.mem_neighborFinset, hD_adj]
    have hdisj : Disjoint (Finset.univ.filter fun w => (v, w) ∈ D)
        (Finset.univ.filter fun w => (w, v) ∈ D) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hD_asym v w ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have hsum : (Finset.univ.filter fun w => (v, w) ∈ D).card +
        (Finset.univ.filter fun w => (w, v) ∈ D).card = 2 * m := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart,
        SimpleGraph.card_neighborFinset_eq_degree, hdeg v]
    have hbal := hD_bal v
    omega
  · intro v
    have hpart : G.neighborFinset v =
        Finset.univ.filter (fun w => (v, w) ∈ D) ∪ Finset.univ.filter (fun w => (w, v) ∈ D) := by
      ext w
      simp [SimpleGraph.mem_neighborFinset, hD_adj]
    have hdisj : Disjoint (Finset.univ.filter fun w => (v, w) ∈ D)
        (Finset.univ.filter fun w => (w, v) ∈ D) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hD_asym v w ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have hsum : (Finset.univ.filter fun w => (v, w) ∈ D).card +
        (Finset.univ.filter fun w => (w, v) ∈ D).card = 2 * m := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart,
        SimpleGraph.card_neighborFinset_eq_degree, hdeg v]
    have hbal := hD_bal v
    omega

/-! ### Section 3: König/Hall 1-factorization of regular relations -/

private lemma regular_bipartite_card_eq {A B : Type} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] {d : ℕ} (hd : 0 < d)
    (hA : ∀ a : A, (Finset.univ.filter fun b : B => R a b).card = d)
    (hB : ∀ b : B, (Finset.univ.filter fun a : A => R a b).card = d) :
    Fintype.card A = Fintype.card B := by
  have hsumA : ∑ a : A, (Finset.univ.filter fun b : B => R a b).card = Fintype.card A * d := by
    calc ∑ a : A, (Finset.univ.filter fun b : B => R a b).card
        = ∑ _a : A, d := Finset.sum_congr rfl (fun a _ => hA a)
      _ = Fintype.card A * d := by simp
  have hsumB : ∑ b : B, (Finset.univ.filter fun a : A => R a b).card = Fintype.card B * d := by
    calc ∑ b : B, (Finset.univ.filter fun a : A => R a b).card
        = ∑ _b : B, d := Finset.sum_congr rfl (fun b _ => hB b)
      _ = Fintype.card B * d := by simp
  have hswap : ∑ a : A, (Finset.univ.filter fun b : B => R a b).card =
      ∑ b : B, (Finset.univ.filter fun a : A => R a b).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hmul : Fintype.card A * d = Fintype.card B * d := by rw [← hsumA, hswap, hsumB]
  exact Nat.eq_of_mul_eq_mul_right hd hmul

private lemma exists_perfect_matching {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (R : A → B → Prop) [DecidableRel R] {d : ℕ} (hd : 0 < d)
    (hA : ∀ a : A, (Finset.univ.filter fun b : B => R a b).card = d)
    (hB : ∀ b : B, (Finset.univ.filter fun a : A => R a b).card = d) :
    ∃ f : A ≃ B, ∀ a : A, R a (f a) := by
  let t : A → Finset B := fun a => Finset.univ.filter fun b : B => R a b
  have hHall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    let U : Finset B := s.biUnion t
    have hlow : s.card * d = ∑ a ∈ s, (U.filter fun b => R a b).card := by
      have heq : ∀ a ∈ s, (U.filter fun b => R a b).card = d := by
        intro a ha
        have hsub : U.filter (fun b => R a b) = t a := by
          ext b
          simp only [Finset.mem_filter, t, Finset.mem_univ, true_and]
          constructor
          · exact And.right
          · intro hRab
            refine ⟨Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩, hRab⟩
            simp [t, hRab]
        rw [hsub]
        exact hA a
      calc s.card * d
          = ∑ _a ∈ s, d := by simp
        _ = ∑ a ∈ s, (U.filter fun b => R a b).card :=
            Finset.sum_congr rfl (fun a ha => (heq a ha).symm)
    have hup : ∑ a ∈ s, (U.filter fun b => R a b).card ≤ U.card * d := by
      have hswap : ∑ a ∈ s, (U.filter fun b => R a b).card =
          ∑ b ∈ U, (s.filter fun a => R a b).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      calc ∑ b ∈ U, (s.filter fun a => R a b).card
          ≤ ∑ b ∈ U, (Finset.univ.filter fun a : A => R a b).card := by
            refine Finset.sum_le_sum fun b _ => Finset.card_le_card ?_
            intro a ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
        _ = ∑ _b ∈ U, d := Finset.sum_congr rfl (fun b _ => hB b)
        _ = U.card * d := by simp
    exact Nat.le_of_mul_le_mul_right (hlow.le.trans hup) hd
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  have hcard : Fintype.card A = Fintype.card B := regular_bipartite_card_eq R hd hA hB
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩
  refine ⟨Equiv.ofBijective f hfbij, fun a => ?_⟩
  exact (Finset.mem_filter.mp (hfmem a)).2

private lemma one_factorization {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    ∀ (d : ℕ) (R : A → B → Prop) [DecidableRel R],
      (∀ a : A, (Finset.univ.filter fun b : B => R a b).card = d) →
      (∀ b : B, (Finset.univ.filter fun a : A => R a b).card = d) →
      ∃ σ : Fin d → (A ≃ B),
        (∀ i a, R a (σ i a)) ∧
        (∀ i j a, σ i a = σ j a → i = j) ∧
        (∀ a b, R a b → ∃ i, σ i a = b) := by
  intro d
  induction d with
  | zero =>
    intro R _ hA _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro a b hRab
    have hmem : b ∈ Finset.univ.filter (fun b' : B => R a b') := by simp [hRab]
    have hpos : 0 < (Finset.univ.filter fun b' : B => R a b').card := Finset.card_pos.mpr ⟨b, hmem⟩
    have hz := hA a
    omega
  | succ d ih =>
    intro R _ hA hB
    obtain ⟨f, hfR⟩ := exists_perfect_matching R (Nat.succ_pos d) hA hB
    let R' : A → B → Prop := fun a b => R a b ∧ b ≠ f a
    have hA' : ∀ a : A, (Finset.univ.filter fun b : B => R' a b).card = d := by
      intro a
      have hset : (Finset.univ.filter fun b : B => R' a b) =
          (Finset.univ.filter fun b : B => R a b).erase (f a) := by
        ext b
        simp [R', and_comm]
      rw [hset, Finset.card_erase_of_mem (by simp [hfR a]), hA a]
      omega
    have hB' : ∀ b : B, (Finset.univ.filter fun a : A => R' a b).card = d := by
      intro b
      have hset : (Finset.univ.filter fun a : A => R' a b) =
          (Finset.univ.filter fun a : A => R a b).erase (f.symm b) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, R']
        constructor
        · rintro ⟨hRab, hne⟩
          refine ⟨fun heq => hne ?_, hRab⟩
          rw [heq, Equiv.apply_symm_apply]
        · rintro ⟨hne, hRab⟩
          refine ⟨hRab, fun heq => hne ?_⟩
          have := congrArg f.symm heq
          simpa using this.symm
      have hmem : f.symm b ∈ Finset.univ.filter (fun a : A => R a b) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using hfR (f.symm b)
      rw [hset, Finset.card_erase_of_mem hmem, hB b]
      omega
    obtain ⟨σ', hσ'R, hσ'inj, hσ'cov⟩ := ih R' hA' hB'
    refine ⟨Fin.cons f σ', ?_, ?_, ?_⟩
    · intro i a
      cases i using Fin.cases with
      | zero => simpa using hfR a
      | succ j => simpa using (hσ'R j a).1
    · intro i j a hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j' =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact absurd hij.symm (hσ'R j' a).2
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact absurd hij (hσ'R i' a).2
        | succ j' =>
          simp only [Fin.cons_succ] at hij
          exact congrArg Fin.succ (hσ'inj i' j' a hij)
    · intro a b hRab
      by_cases hbeq : b = f a
      · exact ⟨0, by simp [hbeq]⟩
      · obtain ⟨j, hj⟩ := hσ'cov a b ⟨hRab, hbeq⟩
        exact ⟨j.succ, by simpa using hj⟩

/-! ### Section 4: Orbit switching lemma for fixed-point-free permutations -/

private lemma perm_exists_period {X : Type} [Fintype X] (π : Equiv.Perm X) (x : X) :
    ∃ k : ℕ, 0 < k ∧ (π ^ k) x = x ∧ ∀ i j : ℕ, i < k → j < k → (π ^ i) x = (π ^ j) x → i = j := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (π ^ n) x = x := by
    have hnot : ¬ Function.Injective (fun n : ℕ => (π ^ n) x) := by
      intro hinj
      exact not_injective_infinite_finite (fun n : ℕ => (π ^ n) x) hinj
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨i, j, heq, hne⟩ := hnot
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨j - i, by omega, ?_⟩
      apply (π ^ i).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]
    · refine ⟨i - j, by omega, ?_⟩
      apply (π ^ j).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, heq.symm]
  let k := Nat.find hex
  have hk_spec : 0 < k ∧ (π ^ k) x = x := Nat.find_spec hex
  refine ⟨k, hk_spec.1, hk_spec.2, ?_⟩
  intro i j hi hj heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hfix : (π ^ (j - i)) x = x := by
      apply (π ^ i).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]
    have hlt_k : j - i < k := by omega
    exact Nat.find_min hex hlt_k ⟨by omega, hfix⟩
  · have hfix : (π ^ (i - j)) x = x := by
      apply (π ^ j).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, heq.symm]
    have hlt_k : i - j < k := by omega
    exact Nat.find_min hex hlt_k ⟨by omega, hfix⟩

private lemma perm_orbit_switch {X : Type} [Fintype X] (π : Equiv.Perm X)
    (hfpf : ∀ x, π x ≠ x)
    (R : X → Fin 2 → Fin 2 → Prop)
    (hcol : ∀ x b, ∃ a, R x a b)
    (h2 : ∀ x, π (π x) = x → ∃ a0 b0, R x a0 b0 ∧ R (π x) b0 a0)
    (h3 : ∀ x, π (π x) ≠ x → (∃ a0, ∀ b, R x a0 b) ∨ (∃ a0, ∀ b, R (π x) a0 b)) :
    ∃ s : X → Fin 2, ∀ x, R x (s x) (s (π x)) := by
  classical
  let orbSetoid : Setoid X :=
    { r := fun x y => ∃ n : ℕ, (π ^ n) x = y
      iseqv :=
        { refl := fun x => ⟨0, by simp⟩
          symm := by
            intro x y ⟨n, hn⟩
            obtain ⟨k, hkpos, hpk, _⟩ := perm_exists_period π x
            refine ⟨k - n % k, ?_⟩
            have hmod : (π ^ (n % k)) x = (π ^ n) x := by
              have hyk : ∀ r, (π ^ (r * k)) x = x := by
                intro r
                induction r with
                | zero => simp
                | succ r ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hpk, ih]
              have hnk : n = n / k * k + n % k := by rw [mul_comm, Nat.div_add_mod]
              calc (π ^ (n % k)) x
                  = (π ^ (n % k)) ((π ^ (n / k * k)) x) := by rw [hyk]
                _ = (π ^ (n / k * k + n % k)) x := by rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm]
                _ = (π ^ n) x := by rw [← hnk]
            rw [← hn, ← hmod, ← Equiv.Perm.mul_apply, ← pow_add]
            have : k - n % k + n % k = k := by have := Nat.mod_lt n hkpos; omega
            rw [this, hpk]
          trans := by
            rintro x y z ⟨n, rfl⟩ ⟨m, rfl⟩
            exact ⟨m + n, by rw [pow_add, Equiv.Perm.mul_apply]⟩ } }
  let orbRep : X → X := fun x => Quotient.out (Quotient.mk orbSetoid x)
  have hrep_rel : ∀ x, ∃ n : ℕ, (π ^ n) (orbRep x) = x := fun x =>
    Quotient.exact (Quotient.out_eq (Quotient.mk orbSetoid x))
  have hrep_pi : ∀ x, orbRep (π x) = orbRep x := by
    intro x
    change Quotient.out (Quotient.mk orbSetoid (π x)) = Quotient.out (Quotient.mk orbSetoid x)
    congr 1
    apply Quotient.sound
    exact orbSetoid.iseqv.symm ⟨1, by simp⟩
  have horb_good : ∀ r : X, ∃ f : X → Fin 2,
      ∀ x, (∃ n : ℕ, (π ^ n) r = x) → R x (f x) (f (π x)) := by
    intro r
    by_cases h2c : π (π r) = r
    · obtain ⟨a0, b0, hab, hba⟩ := h2 r h2c
      refine ⟨fun x => if x = r then a0 else b0, ?_⟩
      rintro x ⟨n, rfl⟩
      have hpow : (π ^ n) r = if Even n then r else π r := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih]
          by_cases he : Even n
          · rw [if_pos he, if_neg (by rw [Nat.even_add_one]; exact not_not.mpr he)]
          · rw [if_neg he, if_pos (by rw [Nat.even_add_one]; exact he), h2c]
      rw [hpow]
      by_cases he : Even n
      · simp only [if_pos he, if_neg (hfpf r)]
        exact hab
      · simp only [if_neg he, h2c, if_neg (hfpf r)]
        exact hba
    · have hbase : ∃ (y : X) (a0 : Fin 2), (∃ n : ℕ, (π ^ n) r = y) ∧ ∀ b, R y a0 b := by
        rcases h3 r h2c with ⟨a0, ha0⟩ | ⟨a0, ha0⟩
        · exact ⟨r, a0, ⟨0, by simp⟩, ha0⟩
        · exact ⟨π r, a0, ⟨1, by simp⟩, ha0⟩
      obtain ⟨y, a0, hy_orb, ha0⟩ := hbase
      obtain ⟨k, hkpos, hpk, hpinj⟩ := perm_exists_period π y
      let g : ℕ → Fin 2 := Nat.rec a0 (fun t gt => Classical.choose (hcol ((π ^ (k - 1 - t)) y) gt))
      have hg_step : ∀ t, R ((π ^ (k - 1 - t)) y) (g (t + 1)) (g t) := fun t =>
        Classical.choose_spec (hcol ((π ^ (k - 1 - t)) y) (g t))
      let f' : X → Fin 2 := fun x =>
        if h : ∃ j : ℕ, j < k ∧ (π ^ j) y = x then
          let j := Classical.choose h
          if j = 0 then a0 else g (k - j)
        else a0
      have hf'_eq : ∀ j : ℕ, j < k → f' ((π ^ j) y) = if j = 0 then a0 else g (k - j) := by
        intro j hj
        have hex : ∃ j' : ℕ, j' < k ∧ (π ^ j') y = (π ^ j) y := ⟨j, hj, rfl⟩
        change (if h : ∃ j' : ℕ, j' < k ∧ (π ^ j') y = (π ^ j) y then
          let j' := Classical.choose h
          if j' = 0 then a0 else g (k - j') else a0) = _
        rw [dif_pos hex]
        have hspec := Classical.choose_spec hex
        have hjeq : Classical.choose hex = j := hpinj _ _ hspec.1 hj hspec.2
        dsimp only
        rw [hjeq]
      refine ⟨f', ?_⟩
      intro x hx_orb
      have hyx : ∃ m : ℕ, (π ^ m) y = x :=
        orbSetoid.iseqv.trans (orbSetoid.iseqv.symm hy_orb) hx_orb
      obtain ⟨m, rfl⟩ := hyx
      have hmod : (π ^ (m % k)) y = (π ^ m) y := by
        have hyk : ∀ q, (π ^ (q * k)) y = y := by
          intro q
          induction q with
          | zero => simp
          | succ q ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hpk, ih]
        have hmk : m = m / k * k + m % k := by rw [mul_comm, Nat.div_add_mod]
        calc (π ^ (m % k)) y
            = (π ^ (m % k)) ((π ^ (m / k * k)) y) := by rw [hyk]
          _ = (π ^ (m / k * k + m % k)) y := by rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm]
          _ = (π ^ m) y := by rw [← hmk]
      rw [← hmod]
      set j := m % k
      have hj : j < k := Nat.mod_lt m hkpos
      by_cases hj0 : j = 0
      · rw [hj0, pow_zero, Equiv.Perm.one_apply]
        have hf0 : f' y = a0 := by
          have := hf'_eq 0 hkpos
          simpa using this
        rw [hf0]
        exact ha0 _
      · have hfj : f' ((π ^ j) y) = g (k - j) := by
          rw [hf'_eq j hj, if_neg hj0]
        have hpi_j : π ((π ^ j) y) = (π ^ (j + 1)) y := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hfj, hpi_j]
        by_cases hjlast : j + 1 = k
        · rw [hjlast, hpk]
          have hf0 : f' y = a0 := by
            have := hf'_eq 0 hkpos
            simpa using this
          rw [hf0]
          have hsub1 : k - j = 1 := by omega
          rw [hsub1]
          have hstep := hg_step 0
          have hidx : k - 1 - 0 = j := by omega
          rw [hidx] at hstep
          exact hstep
        · have hj1 : j + 1 < k := by omega
          have hfj1 : f' ((π ^ (j + 1)) y) = g (k - (j + 1)) := by
            rw [hf'_eq (j + 1) hj1, if_neg (by omega)]
          rw [hfj1]
          have hstep := hg_step (k - (j + 1))
          have hidx1 : k - 1 - (k - (j + 1)) = j := by omega
          have hidx2 : k - (j + 1) + 1 = k - j := by omega
          rw [hidx1, hidx2] at hstep
          exact hstep
  let chosenF : X → X → Fin 2 := fun r => Classical.choose (horb_good r)
  have hchosenF : ∀ r x, (∃ n : ℕ, (π ^ n) r = x) → R x (chosenF r x) (chosenF r (π x)) :=
    fun r => Classical.choose_spec (horb_good r)
  refine ⟨fun x => chosenF (orbRep x) x, fun x => ?_⟩
  dsimp only
  rw [hrep_pi x]
  exact hchosenF (orbRep x) x (hrep_rel x)

/-! ### Section 5: P_3-decomposition of any 6-regular finite simple graph -/

private def fin4Case {α : Type} (v0 v1 v2 v3 : α) : Fin 4 → α
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3

private lemma six_regular_p3_decomp {V : Type} [Finite V] (G : SimpleGraph V)
    (hreg : ∀ v, (G.neighborSet v).ncard = 6) :
    HasTDecomposition (pathSimpleGraph 4) G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨D, hD_adj, hD_asym, hD_out, hD_in⟩ := eulerian_regular_orientation G 3 hreg
  obtain ⟨σ, hσ_mem, hσ_inj, hσ_cov⟩ :=
    one_factorization 3 (fun u v : V => (u, v) ∈ D) hD_out hD_in
  have hσ_adj : ∀ c v, G.Adj v (σ c v) := fun c v => (hD_adj _ _).mpr (Or.inl (hσ_mem c v))
  have hσ_ne_self : ∀ c v, σ c v ≠ v := by
    intro c v h
    have hadj := hσ_adj c v
    rw [h] at hadj
    exact G.loopless.irrefl v hadj
  have hD_sym_eq : ∀ u1 u2 w1 w2, (u1, w1) ∈ D → (u2, w2) ∈ D →
      s(u1, w1) = s(u2, w2) → u1 = u2 ∧ w1 = w2 := by
    intro u1 u2 w1 w2 h1 h2 hs
    rcases Sym2.eq_iff.mp hs with ⟨hu, hw⟩ | ⟨h12, h21⟩
    · exact ⟨hu, hw⟩
    · exfalso
      subst h12; subst h21
      exact hD_asym u1 w1 ⟨h1, h2⟩
  let π : Equiv.Perm V := σ 0
  have hpi_fpf : ∀ v, π v ≠ v := hσ_ne_self 0
  have hpi2_ne : ∀ v, π (π v) ≠ v := by
    intro v h
    have h1 : (v, π v) ∈ D := hσ_mem 0 v
    have h2 : (π v, v) ∈ D := by
      have h' : (π v, π (π v)) ∈ D := hσ_mem 0 (π v)
      rwa [h] at h'
    exact hD_asym v (π v) ⟨h1, h2⟩
  have hσ1_ne_2 : ∀ v, σ 1 v ≠ σ 2 v := fun v h => absurd (hσ_inj 1 2 v h) (by decide)
  have hσ1_ne_0 : ∀ v, σ 1 v ≠ σ 0 v := fun v h => absurd (hσ_inj 1 0 v h) (by decide)
  have hσ2_ne_0 : ∀ v, σ 2 v ≠ σ 0 v := fun v h => absurd (hσ_inj 2 0 v h) (by decide)
  let pickOut : V → Fin 2 → V := fun v t => if t = 0 then σ 1 v else σ 2 v
  let pickOut' : V → Fin 2 → V := fun v t => if t = 0 then σ 2 v else σ 1 v
  let R : V → Fin 2 → Fin 2 → Prop := fun v s1 s2 => pickOut v s1 ≠ pickOut' (π v) s2
  have hcol : ∀ v s2, ∃ s1, R v s1 s2 := by
    intro v s2
    by_cases h0 : R v 0 s2
    · exact ⟨0, h0⟩
    · refine ⟨1, ?_⟩
      simp only [R, pickOut, not_not] at h0
      simp only [R, pickOut, show (1 : Fin 2) ≠ 0 by decide, if_false]
      intro h1
      exact hσ1_ne_2 v (h0.trans h1.symm)
  have h2 : ∀ v, π (π v) = v → ∃ a0 b0, R v a0 b0 ∧ R (π v) b0 a0 :=
    fun v hv => absurd hv (hpi2_ne v)
  have h3 : ∀ v, π (π v) ≠ v → (∃ a0, ∀ s2, R v a0 s2) ∨ (∃ a0, ∀ s2, R (π v) a0 s2) := by
    intro v hne2
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnot1, hnot2⟩
    obtain ⟨t1, ht1⟩ := hnot1 0
    obtain ⟨t2, ht2⟩ := hnot2 1
    simp only [R, pickOut, not_not] at ht1
    simp only [R, pickOut, show (1 : Fin 2) ≠ 0 by decide, if_false, not_not] at ht2
    have h_eq1 : σ 1 v = σ 2 (π v) := by
      fin_cases t1
      · simp only [pickOut'] at ht1; exact ht1
      · simp only [pickOut'] at ht1
        exact absurd ((σ 1).injective ht1).symm (hpi_fpf v)
    have h_eq2 : σ 2 (π v) = σ 1 (π (π v)) := by
      fin_cases t2
      · simp only [pickOut'] at ht2
        exact absurd ((σ 2).injective ht2).symm (hpi_fpf (π v))
      · simp only [pickOut'] at ht2; exact ht2
    exact hne2 ((σ 1).injective (h_eq1.trans h_eq2)).symm
  obtain ⟨s, hs⟩ := perm_orbit_switch π hpi_fpf R hcol h2 h3
  let ψFun : V → Fin 4 → V := fun v =>
    fin4Case (pickOut v (s v)) v (π v) (pickOut' (π v) (s (π v)))
  have hpickOut_mem : ∀ v t, (v, pickOut v t) ∈ D := by
    intro v t
    by_cases ht : t = 0
    · simp only [pickOut, ht, if_pos rfl]; exact hσ_mem 1 v
    · simp only [pickOut, ht, if_false]; exact hσ_mem 2 v
  have hpickOut'_mem : ∀ v t, (v, pickOut' v t) ∈ D := by
    intro v t
    by_cases ht : t = 0
    · simp only [pickOut', ht, if_pos rfl]; exact hσ_mem 2 v
    · simp only [pickOut', ht, if_false]; exact hσ_mem 1 v
  have hstep_adj : ∀ v (i : ℕ) (hi : i < 3), G.Adj (ψFun v ⟨i, by omega⟩) (ψFun v ⟨i + 1, by omega⟩) := by
    intro v i hi
    match i with
    | 0 => exact ((hD_adj _ _).mpr (Or.inl (hpickOut_mem v (s v)))).symm
    | 1 => exact hσ_adj 0 v
    | 2 => exact (hD_adj _ _).mpr (Or.inl (hpickOut'_mem (π v) (s (π v))))
    | n + 3 => omega
  let ψ : V → (pathSimpleGraph 4 →g G) := fun v =>
    { toFun := ψFun v
      map_rel' := by
        rintro i j (h | h)
        · have hi : i.1 < 3 := by omega
          have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h.symm
          rw [hj]
          exact hstep_adj v i.1 hi
        · have hj : j.1 < 3 := by omega
          have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h.symm
          rw [hi]
          exact (hstep_adj v j.1 hj).symm }
  have hψ_inj : ∀ v, Function.Injective ⇑(ψ v) := by
    intro v i j hij
    change ψFun v i = ψFun v j at hij
    have h01 : pickOut v (s v) ≠ v := by
      by_cases ht : s v = 0
      · simp only [pickOut, ht, if_pos rfl]; exact hσ_ne_self 1 v
      · simp only [pickOut, ht, if_false]; exact hσ_ne_self 2 v
    have h02 : pickOut v (s v) ≠ π v := by
      by_cases ht : s v = 0
      · simp only [pickOut, ht, if_pos rfl]; exact hσ1_ne_0 v
      · simp only [pickOut, ht, if_false]; exact hσ2_ne_0 v
    have h32 : pickOut' (π v) (s (π v)) ≠ π v := by
      by_cases ht : s (π v) = 0
      · simp only [pickOut', ht, if_pos rfl]; exact hσ_ne_self 2 (π v)
      · simp only [pickOut', ht, if_false]; exact hσ_ne_self 1 (π v)
    have h31 : pickOut' (π v) (s (π v)) ≠ v := by
      intro h
      have h2 : (π v, v) ∈ D := by
        have h' := hpickOut'_mem (π v) (s (π v))
        rwa [h] at h'
      exact hD_asym v (π v) ⟨hσ_mem 0 v, h2⟩
    have h03 : pickOut v (s v) ≠ pickOut' (π v) (s (π v)) := hs v
    fin_cases i <;> fin_cases j <;> dsimp only [ψFun, fin4Case] at hij
    · rfl
    · exact absurd hij h01
    · exact absurd hij h02
    · exact absurd hij h03
    · exact absurd hij.symm h01
    · rfl
    · exact absurd hij.symm (hpi_fpf v)
    · exact absurd hij.symm h31
    · exact absurd hij.symm h02
    · exact absurd hij (hpi_fpf v)
    · rfl
    · exact absurd hij.symm h32
    · exact absurd hij.symm h03
    · exact absurd hij h31
    · exact absurd hij h32
    · rfl
  have hedge_cases : ∀ eP : Sym2 (Fin 4), eP ∈ (pathSimpleGraph 4).edgeSet →
      eP = s(0, 1) ∨ eP = s(1, 2) ∨ eP = s(2, 3) := by
    intro eP heP
    induction eP using Sym2.ind with
    | _ i j =>
      have hadj : (pathSimpleGraph 4).Adj i j := heP
      fin_cases i <;> fin_cases j <;> simp [pathSimpleGraph] at hadj ⊢
  have hψ_edge_mem : ∀ v eP, eP ∈ (pathSimpleGraph 4).edgeSet →
      (eP = s(0, 1) ∧ Sym2.map ⇑(ψ v) eP = s(v, pickOut v (s v))) ∨
      (eP = s(1, 2) ∧ Sym2.map ⇑(ψ v) eP = s(v, σ 0 v)) ∨
      (eP = s(2, 3) ∧ Sym2.map ⇑(ψ v) eP = s(π v, pickOut' (π v) (s (π v)))) := by
    intro v eP heP
    rcases hedge_cases eP heP with rfl | rfl | rfl
    · left; exact ⟨rfl, by rw [Sym2.map_mk, Sym2.eq_swap]; rfl⟩
    · right; left; exact ⟨rfl, rfl⟩
    · right; right; exact ⟨rfl, rfl⟩
  have huniq_arc : ∀ a : V, ∀ k : Fin 3,
      ∃! q : V × Sym2 (Fin 4), q.2 ∈ (pathSimpleGraph 4).edgeSet ∧
        Sym2.map ⇑(ψ q.1) q.2 = s(a, σ k a) := by
    intro a k
    fin_cases k
    · -- σ 0 arc (a, σ 0 a)
      refine ⟨(a, s(1, 2)), ⟨Or.inl rfl, rfl⟩, ?_⟩
      rintro ⟨v', eP'⟩ ⟨heP', hmap'⟩
      rcases hψ_edge_mem v' eP' heP' with ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩
      · exfalso
        have ⟨hv, hw⟩ := hD_sym_eq _ _ _ _ (hpickOut_mem v' (s v')) (hσ_mem 0 a) (hm.symm.trans hmap')
        rw [hv] at hw
        by_cases ht : s a = 0
        · simp only [pickOut, ht, if_pos rfl] at hw; exact hσ1_ne_0 a hw
        · simp only [pickOut, ht, if_false] at hw; exact hσ2_ne_0 a hw
      · have ⟨hv, _⟩ := hD_sym_eq _ _ _ _ (hσ_mem 0 v') (hσ_mem 0 a) (hm.symm.trans hmap')
        exact Prod.ext hv heq
      · exfalso
        have ⟨hv, hw⟩ := hD_sym_eq _ _ _ _ (hpickOut'_mem (π v') (s (π v'))) (hσ_mem 0 a)
          (hm.symm.trans hmap')
        rw [hv] at hw
        by_cases ht : s a = 0
        · simp only [pickOut', ht, if_pos rfl] at hw; exact hσ2_ne_0 a hw
        · simp only [pickOut', ht, if_false] at hw; exact hσ1_ne_0 a hw
    · -- σ 1 arc (a, σ 1 a)
      by_cases hs1 : s a = 0
      · refine ⟨(a, s(0, 1)), ⟨Or.inl rfl, by rw [Sym2.map_mk, Sym2.eq_swap]; change s(a, pickOut a (s a)) = s(a, σ 1 a); simp [pickOut, hs1]⟩, ?_⟩
        rintro ⟨v', eP'⟩ ⟨heP', hmap'⟩
        rcases hψ_edge_mem v' eP' heP' with ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩
        · have ⟨hv, _⟩ := hD_sym_eq _ _ _ _ (hpickOut_mem v' (s v')) (hσ_mem 1 a) (hm.symm.trans hmap')
          exact Prod.ext hv heq
        · exfalso
          have ⟨hv, hw⟩ := hD_sym_eq _ _ _ _ (hσ_mem 0 v') (hσ_mem 1 a) (hm.symm.trans hmap')
          rw [hv] at hw
          exact hσ1_ne_0 a hw.symm
        · exfalso
          have ⟨hv, hw⟩ := hD_sym_eq _ _ _ _ (hpickOut'_mem (π v') (s (π v'))) (hσ_mem 1 a)
            (hm.symm.trans hmap')
          rw [hv] at hw
          simp only [pickOut', hs1, if_pos rfl] at hw
          exact hσ1_ne_2 a hw.symm
      · refine ⟨(π.symm a, s(2, 3)),
          ⟨Or.inl rfl, by rw [Sym2.map_mk]; change s(π (π.symm a), pickOut' (π (π.symm a)) (s (π (π.symm a)))) = s(a, σ 1 a); simp [pickOut', hs1]⟩, ?_⟩
        rintro ⟨v', eP'⟩ ⟨heP', hmap'⟩
        rcases hψ_edge_mem v' eP' heP' with ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩
        · exfalso
          have ⟨hv, hw⟩ := hD_sym_eq _ _ _ _ (hpickOut_mem v' (s v')) (hσ_mem 1 a) (hm.symm.trans hmap')
          rw [hv] at hw
          simp only [pickOut, hs1, if_false] at hw
          exact hσ1_ne_2 a hw.symm
        · exfalso
          have ⟨hv, hw⟩ := hD_sym_eq _ _ _ _ (hσ_mem 0 v') (hσ_mem 1 a) (hm.symm.trans hmap')
          rw [hv] at hw
          exact hσ1_ne_0 a hw.symm
        · have ⟨hv, _⟩ := hD_sym_eq _ _ _ _ (hpickOut'_mem (π v') (s (π v'))) (hσ_mem 1 a)
            (hm.symm.trans hmap')
          have hv' : v' = π.symm a := by rw [← hv, Equiv.symm_apply_apply]
          exact Prod.ext hv' heq
    · -- σ 2 arc (a, σ 2 a)
      by_cases hs2 : s a = 0
      · refine ⟨(π.symm a, s(2, 3)),
          ⟨Or.inl rfl, by rw [Sym2.map_mk]; change s(π (π.symm a), pickOut' (π (π.symm a)) (s (π (π.symm a)))) = s(a, σ 2 a); simp [pickOut', hs2]⟩, ?_⟩
        rintro ⟨v', eP'⟩ ⟨heP', hmap'⟩
        rcases hψ_edge_mem v' eP' heP' with ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩
        · exfalso
          have ⟨hv, hw⟩ := hD_sym_eq _ _ _ _ (hpickOut_mem v' (s v')) (hσ_mem 2 a) (hm.symm.trans hmap')
          rw [hv] at hw
          simp only [pickOut, hs2, if_pos rfl] at hw
          exact hσ1_ne_2 a hw
        · exfalso
          have ⟨hv, hw⟩ := hD_sym_eq _ _ _ _ (hσ_mem 0 v') (hσ_mem 2 a) (hm.symm.trans hmap')
          rw [hv] at hw
          exact hσ2_ne_0 a hw.symm
        · have ⟨hv, _⟩ := hD_sym_eq _ _ _ _ (hpickOut'_mem (π v') (s (π v'))) (hσ_mem 2 a)
            (hm.symm.trans hmap')
          have hv' : v' = π.symm a := by rw [← hv, Equiv.symm_apply_apply]
          exact Prod.ext hv' heq
      · refine ⟨(a, s(0, 1)), ⟨Or.inl rfl, by rw [Sym2.map_mk, Sym2.eq_swap]; change s(a, pickOut a (s a)) = s(a, σ 2 a); simp [pickOut, hs2]⟩, ?_⟩
        rintro ⟨v', eP'⟩ ⟨heP', hmap'⟩
        rcases hψ_edge_mem v' eP' heP' with ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩
        · have ⟨hv, _⟩ := hD_sym_eq _ _ _ _ (hpickOut_mem v' (s v')) (hσ_mem 2 a) (hm.symm.trans hmap')
          exact Prod.ext hv heq
        · exfalso
          have ⟨hv, hw⟩ := hD_sym_eq _ _ _ _ (hσ_mem 0 v') (hσ_mem 2 a) (hm.symm.trans hmap')
          rw [hv] at hw
          exact hσ2_ne_0 a hw.symm
        · exfalso
          have ⟨hv, hw⟩ := hD_sym_eq _ _ _ _ (hpickOut'_mem (π v') (s (π v'))) (hσ_mem 2 a)
            (hm.symm.trans hmap')
          rw [hv] at hw
          simp only [pickOut', hs2, if_false] at hw
          exact hσ1_ne_2 a hw
  let eIdx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨Fintype.card V, fun i => ψ (eIdx.symm i), fun i => hψ_inj (eIdx.symm i), ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := he
    have huniq_raw : ∃! q : V × Sym2 (Fin 4),
        q.2 ∈ (pathSimpleGraph 4).edgeSet ∧ Sym2.map ⇑(ψ q.1) q.2 = s(u, v) := by
      rcases (hD_adj u v).mp huv with hduv | hdvu
      · obtain ⟨k, hk⟩ := hσ_cov u v hduv
        rw [← hk]
        exact huniq_arc u k
      · obtain ⟨k, hk⟩ := hσ_cov v u hdvu
        rw [Sym2.eq_swap, ← hk]
        exact huniq_arc v k
    obtain ⟨⟨v0, e0⟩, ⟨he0, hm0⟩, huniq0⟩ := huniq_raw
    refine ⟨(eIdx v0, e0), ⟨he0, by simpa [Equiv.symm_apply_apply] using hm0⟩, ?_⟩
    rintro ⟨i, e'⟩ ⟨he', hm'⟩
    have h := huniq0 (eIdx.symm i, e') ⟨he', hm'⟩
    have h1 : eIdx.symm i = v0 := congrArg Prod.fst h
    have h2 : e' = e0 := congrArg Prod.snd h
    apply Prod.ext
    · dsimp only; rw [← eIdx.apply_symm_apply i, h1]
    · exact h2

end OMA.P_graham_haggkvist_conjecture_R1_H2_R1_H1

theorem OMA.solution : OMA.R_graham_haggkvist_conjecture_R1_H2_R1.H1 := by
  intro T hT hdiam V _ G _hconn _hnonbip hreg _htri
  obtain ⟨iso⟩ := OMA.P_graham_haggkvist_conjecture_R1_H2_R1_H1.tree_iso_pathSimpleGraph T hT hdiam
  apply OMA.P_graham_haggkvist_conjecture_R1_H2_R1_H1.hasTDecomposition_of_iso iso
  exact OMA.P_graham_haggkvist_conjecture_R1_H2_R1_H1.six_regular_p3_decomp G hreg
