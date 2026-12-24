import OMAReductions.R_graham_haggkvist_conjecture_R1

/-!
# Reduction of graham-haggkvist-conjecture.R1.H2: Häggkvist girth > diameter theorem (general case)

Reduces hypothesis `OMA.R_graham_haggkvist_conjecture_R1.H2` (connected non-bipartite `2m`-regular
graphs, `3 ≤ m`, non-star trees on `Fin (m + 1)`) by proving unconditionally:
1. **Eulerian orientation** (`eulerian_regular_orientation`): every finite `2m`-regular simple
   graph admits an orientation with out-degree and in-degree both equal to `m` at every vertex.
2. **König/Hall 1-factorization** (`one_factorization`): the oriented edges decompose into `m`
   edge-disjoint permutations `σ : Fin m → (V ≃ V)` with no anti-parallel pair.
3. **Häggkvist's 1989 girth > diameter theorem** (`haggkvist_girth_gt_diam`): whenever every cycle
   of `G` has length strictly greater than `T.dist x y` for all `x, y`, the edge set of `G`
   decomposes into edge-disjoint injective copies of `T`. This resolves all non-bipartite cases
   with `girth(G) > diam(T)`.
4. Tree diameter bound `T.dist x y ≤ m` (`tree_dist_le_m`).

Splits the remaining low-girth non-bipartite cases into:
- `H1`: `m = 3` (`T` the 3-edge path on `Fin 4`, and `G` a `6`-regular graph with a triangle).
- `H2`: `4 ≤ m` (`T` with `3 ≤ diam(T)`, and `G` containing a cycle of length `3 ≤ c.length ≤ T.dist x y`).
-/

namespace OMA.R_graham_haggkvist_conjecture_R1_H2_R1

open scoped BigOperators
open OMA.S_graham_haggkvist_conjecture
open OMA.R_graham_haggkvist_conjecture_R1

/-! ### Part 1: Eulerian orientation of finite 2m-regular simple graphs -/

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

/-! ### Part 2: König/Hall 1-factorization of regular relations -/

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

/-! ### Part 3: Directed permutation walk action along rooted tree paths -/

private def walkActEquiv {m : ℕ} {T : SimpleGraph (Fin (m + 1))} {V : Type}
    (edgeColor : ∀ {x y : Fin (m + 1)}, T.Adj x y → Fin m)
    (σ : Fin m → (V ≃ V)) :
    ∀ {x y : Fin (m + 1)}, T.Walk x y → (V ≃ V)
  | _, _, .nil => Equiv.refl V
  | _, _, .cons h p => (σ (edgeColor h)).trans (walkActEquiv edgeColor σ p)

private lemma walkActEquiv_append {m : ℕ} {T : SimpleGraph (Fin (m + 1))} {V : Type}
    (edgeColor : ∀ {x y : Fin (m + 1)}, T.Adj x y → Fin m)
    (σ : Fin m → (V ≃ V)) {x y z : Fin (m + 1)}
    (p : T.Walk x y) (q : T.Walk y z) :
    walkActEquiv edgeColor σ (p.append q) =
      (walkActEquiv edgeColor σ p).trans (walkActEquiv edgeColor σ q) := by
  induction p with
  | nil => simp [walkActEquiv]
  | cons h p' ih => simp [walkActEquiv, ih, Equiv.trans_assoc]

private lemma tree_adj_pathFromRoot {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree)
    (pathFromRoot : ∀ x : Fin (m + 1), T.Walk 0 x)
    (hpath : ∀ x, (pathFromRoot x).IsPath)
    {x y : Fin (m + 1)} (h : T.Adj x y) :
    pathFromRoot y = (pathFromRoot x).append (.cons h .nil) ∨
    pathFromRoot x = (pathFromRoot y).append (.cons h.symm .nil) := by
  by_cases hy : y ∈ (pathFromRoot x).support
  · right
    have hqy_path : ((pathFromRoot x).takeUntil y hy).IsPath := (hpath x).takeUntil hy
    have hpy_eq : pathFromRoot y = (pathFromRoot x).takeUntil y hy :=
      (hT.existsUnique_path 0 y).unique (hpath y) hqy_path
    have hx_not_mem : x ∉ (pathFromRoot y).support := by
      rw [hpy_eq]
      have hspec : ((pathFromRoot x).takeUntil y hy).append ((pathFromRoot x).dropUntil y hy) =
          pathFromRoot x := SimpleGraph.Walk.take_spec (pathFromRoot x) hy
      have hnd : ((pathFromRoot x).takeUntil y hy).support.Nodup ∧
          ((pathFromRoot x).dropUntil y hy).support.tail.Nodup ∧
          ∀ a ∈ ((pathFromRoot x).takeUntil y hy).support,
            ∀ b ∈ ((pathFromRoot x).dropUntil y hy).support.tail, a ≠ b := by
        have hnod := (hpath x).support_nodup
        rw [← hspec, SimpleGraph.Walk.support_append] at hnod
        exact List.nodup_append.mp hnod
      have hx_in_tail : x ∈ ((pathFromRoot x).dropUntil y hy).support.tail := by
        have hne : y ≠ x := (T.ne_of_adj h).symm
        cases hdrop : (pathFromRoot x).dropUntil y hy with
        | nil => exact absurd rfl hne
        | cons _ r =>
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
          exact r.end_mem_support
      intro hx_in_take
      exact hnd.2.2 x hx_in_take x hx_in_tail rfl
    have hpx_path : ((pathFromRoot y).append (.cons h.symm .nil)).IsPath := by
      refine SimpleGraph.Walk.IsPath.mk' ?_
      rw [SimpleGraph.Walk.support_append]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
      refine List.nodup_append.mpr ⟨(hpath y).support_nodup, List.nodup_singleton x, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun heq => hx_not_mem (heq ▸ ha)
    exact (hT.existsUnique_path 0 x).unique (hpath x) hpx_path
  · left
    have hpy_path : ((pathFromRoot x).append (.cons h .nil)).IsPath := by
      refine SimpleGraph.Walk.IsPath.mk' ?_
      rw [SimpleGraph.Walk.support_append]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
      refine List.nodup_append.mpr ⟨(hpath x).support_nodup, List.nodup_singleton y, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun heq => hy (heq ▸ ha)
    exact (hT.existsUnique_path 0 y).unique (hpath y) hpy_path

/-! ### Part 4: Häggkvist's girth > diameter theorem for general 2m-regular graphs -/

private lemma haggkvist_girth_gt_diam {m : ℕ}
    (T : SimpleGraph (Fin (m + 1))) (hT : T.IsTree)
    {V : Type} [Finite V] (G : SimpleGraph V)
    (hreg : ∀ v, (G.neighborSet v).ncard = 2 * m)
    (hNoShort : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      ∀ x y : Fin (m + 1), T.dist x y < c.length) :
    HasTDecomposition T G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨D, hD_adj, hD_asym, hD_out, hD_in⟩ := eulerian_regular_orientation G m hreg
  obtain ⟨σ, hσ_mem, hσ_inj, hσ_cov⟩ :=
    one_factorization m (fun u v : V => (u, v) ∈ D) hD_out hD_in
  have hσ_sym2_inj : ∀ c₁ c₂ : Fin m, ∀ u₁ u₂ : V,
      s(u₁, σ c₁ u₁) = s(u₂, σ c₂ u₂) → c₁ = c₂ ∧ u₁ = u₂ := by
    intro c₁ c₂ u₁ u₂ h
    rcases Sym2.eq_iff.mp h with ⟨hu, hσ⟩ | ⟨h1, h2⟩
    · subst hu
      exact ⟨hσ_inj c₁ c₂ u₁ hσ, rfl⟩
    · exfalso
      have hm1 : (u₁, u₂) ∈ D := h2 ▸ hσ_mem c₁ u₁
      have hm2 : (u₂, u₁) ∈ D := h1 ▸ hσ_mem c₂ u₂
      exact hD_asym u₁ u₂ ⟨hm1, hm2⟩
  have hTcard : T.edgeFinset.card = m := by
    have h := hT.card_edgeFinset
    simp only [Fintype.card_fin] at h
    omega
  let edgeEquiv : T.edgeFinset ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])
  let edgeColor : ∀ {x y : Fin (m + 1)}, T.Adj x y → Fin m := fun h =>
    edgeEquiv ⟨s(_, _), SimpleGraph.mem_edgeFinset.mpr h⟩
  have hEC_symm : ∀ {x y : Fin (m + 1)} (h : T.Adj x y), edgeColor h.symm = edgeColor h := by
    intro x y h
    change edgeEquiv ⟨s(y, x), _⟩ = edgeEquiv ⟨s(x, y), _⟩
    congr 1
    exact Subtype.ext Sym2.eq_swap
  let pathFromRoot : ∀ x : Fin (m + 1), T.Walk 0 x := fun x =>
    Classical.choose (hT.existsUnique_path 0 x)
  have hpath : ∀ x, (pathFromRoot x).IsPath := fun x =>
    (Classical.choose_spec (hT.existsUnique_path 0 x)).1
  let φFun : V → Fin (m + 1) → V := fun w x =>
    walkActEquiv edgeColor σ (pathFromRoot x) w
  have hstep_dir : ∀ w {x y : Fin (m + 1)} (h : T.Adj x y),
      pathFromRoot y = (pathFromRoot x).append (.cons h .nil) →
      φFun w y = σ (edgeColor h) (φFun w x) := by
    intro w x y h hy
    change walkActEquiv edgeColor σ (pathFromRoot y) w =
      σ (edgeColor h) (walkActEquiv edgeColor σ (pathFromRoot x) w)
    rw [hy, walkActEquiv_append]
    rfl
  let φHom : V → (T →g G) := fun w =>
    { toFun := φFun w
      map_rel' := fun {x y} h => by
        rcases tree_adj_pathFromRoot hT pathFromRoot hpath h with hy | hx
        · rw [hstep_dir w h hy]
          exact (hD_adj _ _).mpr (Or.inl (hσ_mem (edgeColor h) (φFun w x)))
        · rw [hstep_dir w h.symm hx]
          exact (hD_adj _ _).mpr (Or.inr (hσ_mem (edgeColor h.symm) (φFun w y))) }
  have h_edge_rep : ∀ w {x y : Fin (m + 1)} (h : T.Adj x y),
      ∃ z : V, Sym2.map ⇑(φHom w) s(x, y) = s(z, σ (edgeColor h) z) := by
    intro w x y h
    rcases tree_adj_pathFromRoot hT pathFromRoot hpath h with hy | hx
    · refine ⟨φFun w x, ?_⟩
      rw [Sym2.map_mk]
      change s(φFun w x, φFun w y) = s(φFun w x, σ (edgeColor h) (φFun w x))
      rw [hstep_dir w h hy]
    · refine ⟨φFun w y, ?_⟩
      rw [Sym2.map_mk, Sym2.eq_swap]
      change s(φFun w y, φFun w x) = s(φFun w y, σ (edgeColor h) (φFun w y))
      rw [hstep_dir w h.symm hx, hEC_symm h]
  have hφ_edge_inj : ∀ w {e1 e2 : Sym2 (Fin (m + 1))},
      e1 ∈ T.edgeSet → e2 ∈ T.edgeSet →
      Sym2.map ⇑(φHom w) e1 = Sym2.map ⇑(φHom w) e2 → e1 = e2 := by
    intro w e1 e2 he1 he2 hmap
    induction e1 using Sym2.ind with
    | _ x1 y1 =>
      induction e2 using Sym2.ind with
      | _ x2 y2 =>
        have h1 : T.Adj x1 y1 := he1
        have h2 : T.Adj x2 y2 := he2
        obtain ⟨z1, hz1⟩ := h_edge_rep w h1
        obtain ⟨z2, hz2⟩ := h_edge_rep w h2
        have heq_sym : s(z1, σ (edgeColor h1) z1) = s(z2, σ (edgeColor h2) z2) :=
          hz1.symm.trans (hmap.trans hz2)
        have hcol_eq : edgeColor h1 = edgeColor h2 := (hσ_sym2_inj _ _ _ _ heq_sym).1
        have hsub : (⟨s(x1, y1), SimpleGraph.mem_edgeFinset.mpr h1⟩ : T.edgeFinset) =
            ⟨s(x2, y2), SimpleGraph.mem_edgeFinset.mpr h2⟩ := edgeEquiv.injective hcol_eq
        exact congrArg Subtype.val hsub
  have hφ_inj : ∀ w, Function.Injective ⇑(φHom w) := by
    intro w x y hxy
    by_contra hne
    obtain ⟨p0, hp0len⟩ := hT.connected.exists_walk_length_eq_dist x y
    let p : T.Walk x y := p0.bypass
    have hp : p.IsPath := p0.bypass_isPath
    have hplen : p.length ≤ T.dist x y := p0.length_bypass_le_length.trans_eq hp0len
    let q : G.Walk (φHom w x) (φHom w x) := (p.map (φHom w)).copy rfl hxy.symm
    have hq_ne : q ≠ .nil := by
      intro hnil
      have hlen0 : q.length = 0 := by rw [hnil]; rfl
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map] at hlen0
      have hpnil : p.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp hlen0
      exact hne hpnil.eq
    have hq_edges_nodup : q.edges.Nodup := by
      rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_map]
      refine hp.isTrail.edges_nodup.map_on ?_
      intro e1 he1 e2 he2 hmap
      exact hφ_edge_inj w (SimpleGraph.Walk.edges_subset_edgeSet p he1)
        (SimpleGraph.Walk.edges_subset_edgeSet p he2) hmap
    have hq_trail : q.IsTrail := ⟨hq_edges_nodup⟩
    have hc : q.cycleBypass.IsCycle := hq_trail.isCycle_cycleBypass hq_ne
    have hclen : q.cycleBypass.length ≤ T.dist x y := by
      calc q.cycleBypass.length
          ≤ q.length := SimpleGraph.Walk.length_cycleBypass_le_length q
        _ = p.length := by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
        _ ≤ T.dist x y := hplen
    have hlt := hNoShort (φHom w x) q.cycleBypass hc x y
    omega
  have horient_edge : ∀ {x y : Fin (m + 1)}, T.Adj x y →
      ∃ (p q : Fin (m + 1)) (hpq : T.Adj p q),
        s(p, q) = s(x, y) ∧ pathFromRoot q = (pathFromRoot p).append (.cons hpq .nil) := by
    intro x y h
    rcases tree_adj_pathFromRoot hT pathFromRoot hpath h with hy | hx
    · exact ⟨x, y, h, rfl, hy⟩
    · exact ⟨y, x, h.symm, Sym2.eq_swap, hx⟩
  have huniq_dir : ∀ a b : V, (a, b) ∈ D →
      ∃! r : V × Sym2 (Fin (m + 1)), r.2 ∈ T.edgeSet ∧ Sym2.map ⇑(φHom r.1) r.2 = s(a, b) := by
    intro a b hab
    obtain ⟨c0, hc0⟩ := hσ_cov a b hab
    let eT0 : Sym2 (Fin (m + 1)) := (edgeEquiv.symm c0).1
    have heT0 : eT0 ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp (edgeEquiv.symm c0).2
    induction heT0_eq : eT0 using Sym2.ind with
    | _ x y =>
      have hxyT : T.Adj x y := by
        rw [← SimpleGraph.mem_edgeSet, ← heT0_eq]
        exact heT0
      obtain ⟨p0, q0, hpq0, hsym0, hpath0⟩ := horient_edge hxyT
      have hEC0 : edgeColor hpq0 = c0 := by
        have hsub : (⟨s(p0, q0), SimpleGraph.mem_edgeFinset.mpr hpq0⟩ : T.edgeFinset) =
            edgeEquiv.symm c0 := Subtype.ext (hsym0.trans heT0_eq.symm)
        change edgeEquiv ⟨s(p0, q0), _⟩ = c0
        rw [hsub, Equiv.apply_symm_apply]
      let ψ : V ≃ V := walkActEquiv edgeColor σ (pathFromRoot p0)
      let w0 : V := ψ.symm a
      have hmap0 : Sym2.map ⇑(φHom w0) s(p0, q0) = s(a, b) := by
        rw [Sym2.map_mk]
        have hp_val : φFun w0 p0 = a := ψ.apply_symm_apply a
        have hq_val : φFun w0 q0 = b := by
          rw [hstep_dir w0 hpq0 hpath0, hEC0, hp_val, hc0]
        change s(φFun w0 p0, φFun w0 q0) = s(a, b)
        rw [hp_val, hq_val]
      refine ⟨(w0, s(p0, q0)), ⟨hpq0, hmap0⟩, ?_⟩
      rintro ⟨w', eT'⟩ ⟨heT', hmap'⟩
      induction eT' using Sym2.ind with
      | _ x' y' =>
        have hxy' : T.Adj x' y' := heT'
        obtain ⟨p', q', hpq', hsym', hpath'⟩ := horient_edge hxy'
        have hmap_pq' : s(φFun w' p', σ (edgeColor hpq') (φFun w' p')) = s(a, σ c0 a) := by
          calc s(φFun w' p', σ (edgeColor hpq') (φFun w' p'))
              = s(φFun w' p', φFun w' q') := by rw [← hstep_dir w' hpq' hpath']
            _ = Sym2.map ⇑(φHom w') s(p', q') := rfl
            _ = Sym2.map ⇑(φHom w') s(x', y') := by rw [hsym']
            _ = s(a, b) := hmap'
            _ = s(a, σ c0 a) := by rw [hc0]
        obtain ⟨hc_eq, ha_eq⟩ := hσ_sym2_inj _ _ _ _ hmap_pq'
        have hsym_eq : s(p', q') = s(p0, q0) := by
          have hsub : (⟨s(p', q'), SimpleGraph.mem_edgeFinset.mpr hpq'⟩ : T.edgeFinset) =
              ⟨s(p0, q0), SimpleGraph.mem_edgeFinset.mpr hpq0⟩ :=
            edgeEquiv.injective (hc_eq.trans hEC0.symm)
          exact congrArg Subtype.val hsub
        have hp_eq : p' = p0 := by
          rcases Sym2.eq_iff.mp hsym_eq with ⟨hp, _⟩ | ⟨hp, hq⟩
          · exact hp
          · exfalso
            have hl0 : (pathFromRoot q0).length = (pathFromRoot p0).length + 1 := by
              rw [hpath0, SimpleGraph.Walk.length_append]
              rfl
            have hl' : (pathFromRoot q').length = (pathFromRoot p').length + 1 := by
              rw [hpath', SimpleGraph.Walk.length_append]
              rfl
            rw [hp, hq] at hl'
            omega
        have hw_eq : w' = w0 := by
          apply ψ.injective
          calc ψ w'
              = φFun w' p0 := rfl
            _ = φFun w' p' := by rw [hp_eq]
            _ = a := ha_eq
            _ = ψ w0 := (ψ.apply_symm_apply a).symm
        exact Prod.ext hw_eq (hsym'.symm.trans hsym_eq)
  let eIdx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨Fintype.card V, fun i => φHom (eIdx.symm i), ?_, ?_⟩
  · intro i
    exact hφ_inj (eIdx.symm i)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he
      have huniq_raw : ∃! r : V × Sym2 (Fin (m + 1)),
          r.2 ∈ T.edgeSet ∧ Sym2.map ⇑(φHom r.1) r.2 = s(u, v) := by
        rcases (hD_adj u v).mp huv with hduv | hdvu
        · exact huniq_dir u v hduv
        · have h := huniq_dir v u hdvu
          rw [Sym2.eq_swap] at h
          exact h
      obtain ⟨⟨w0, eT0⟩, ⟨heT0, hmap0⟩, huniq0⟩ := huniq_raw
      refine ⟨(eIdx w0, eT0), ⟨heT0, ?_⟩, ?_⟩
      · simpa [Equiv.symm_apply_apply] using hmap0
      · rintro ⟨i, eT'⟩ ⟨heT', hmap'⟩
        have h := huniq0 (eIdx.symm i, eT') ⟨heT', hmap'⟩
        have h1 : eIdx.symm i = w0 := congrArg Prod.fst h
        have h2 : eT' = eT0 := congrArg Prod.snd h
        apply Prod.ext
        · rw [← eIdx.apply_symm_apply i, h1]
        · exact h2

/-! ### Part 5: Tree diameter bound -/

private lemma tree_dist_le_m {m : ℕ} (T : SimpleGraph (Fin (m + 1))) (hT : T.IsTree)
    (x y : Fin (m + 1)) : T.dist x y ≤ m := by
  obtain ⟨p, hp⟩ := (hT.connected x y).exists_isPath
  have hlen_supp : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  have hcard := hp.support_nodup.length_le_card
  rw [hlen_supp, Fintype.card_fin] at hcard
  exact (SimpleGraph.dist_le p).trans (by omega)

/-! ### Hypotheses and main reduction theorem -/

/-- Remaining `m = 3` non-bipartite case: `T` is the 3-edge path on `Fin 4` and `G` is a connected
non-bipartite `6`-regular finite graph containing a triangle. -/
def H1 : Prop :=
  ∀ (T : SimpleGraph (Fin 4)), T.IsTree →
    (∃ x y : Fin 4, T.dist x y = 3) →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsEmpty (G.Coloring (Fin 2)) →
      (∀ v, (G.neighborSet v).ncard = 6) →
      (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = 3) →
      HasTDecomposition T G

/-- Remaining `4 ≤ m` low-girth non-bipartite case: `T` has diameter at least `3` and `G` contains
a cycle of length at most `T.dist x y`. -/
def H2 : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ (T : SimpleGraph (Fin (m + 1))), T.IsTree →
    (∃ x y : Fin (m + 1), 3 ≤ T.dist x y) →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsEmpty (G.Coloring (Fin 2)) →
      (∀ v, (G.neighborSet v).ncard = 2 * m) →
      (∃ (u : V) (c : G.Walk u u) (x y : Fin (m + 1)),
        c.IsCycle ∧ 3 ≤ c.length ∧ c.length ≤ T.dist x y) →
      HasTDecomposition T G

theorem main : H1 → H2 → OMA.R_graham_haggkvist_conjecture_R1.H2 := by
  intro h1 h2 m hm3 T hT _hnostar V _ G hconn hnonbip hreg
  by_cases hNoShort : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      ∀ x y : Fin (m + 1), T.dist x y < c.length
  · exact haggkvist_girth_gt_diam T hT G hreg hNoShort
  · push Not at hNoShort
    obtain ⟨u, c, hc, x, y, hle⟩ := hNoShort
    have h3c : 3 ≤ c.length := hc.isCircuit.three_le_length
    have hdm : T.dist x y ≤ m := tree_dist_le_m T hT x y
    by_cases hm3eq : m = 3
    · subst hm3eq
      exact h1 T hT ⟨x, y, by omega⟩ V G hconn hnonbip (by simpa using hreg)
        ⟨u, c, hc, by omega⟩
    · exact h2 m (by omega) T hT ⟨x, y, by omega⟩ V G hconn hnonbip hreg
        ⟨u, c, x, y, hc, h3c, hle⟩

end OMA.R_graham_haggkvist_conjecture_R1_H2_R1
