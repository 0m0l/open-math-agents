import OMAStatements.S_graham_haggkvist_conjecture

namespace OMA.R_graham_haggkvist_conjecture_R1

open scoped BigOperators
open OMA.S_graham_haggkvist_conjecture

/-- Bipartite non-star connected case (`m ≥ 3`): every connected bipartite `2m`-regular finite
graph decomposes into copies of any non-star tree with `m` edges. -/
def H1 : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ (T : SimpleGraph (Fin (m + 1))), T.IsTree →
    (¬ ∃ c : Fin (m + 1), ∀ x : Fin (m + 1), x ≠ c → T.Adj c x) →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → Nonempty (G.Coloring (Fin 2)) →
      (∀ v, (G.neighborSet v).ncard = 2 * m) →
      HasTDecomposition T G

/-- Non-bipartite non-star connected case (`m ≥ 3`): every connected non-bipartite `2m`-regular
finite graph decomposes into copies of any non-star tree with `m` edges. -/
def H2 : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ (T : SimpleGraph (Fin (m + 1))), T.IsTree →
    (¬ ∃ c : Fin (m + 1), ∀ x : Fin (m + 1), x ≠ c → T.Adj c x) →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsEmpty (G.Coloring (Fin 2)) →
      (∀ v, (G.neighborSet v).ncard = 2 * m) →
      HasTDecomposition T G

section

/-! ### Part 1: Eulerian orientation of finite even-degree simple graphs -/

private lemma exists_cycle_of_even_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v : V, Even (G.degree v))
    (hne : G.edgeFinset.Nonempty) :
    ∃ (k : ℕ) (hk : 3 ≤ k) (c : Fin k → V),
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
    have hzx : G.Adj z x := G.symm.symm _ _ hxz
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
            · exact G.symm.symm _ _ (hEC_sub_G w v h2)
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
          · exact G.symm.symm _ _ (hEC_sub_G v u h)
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

/-! ### Part 2: Unconditional star decomposition for all `m` (and hence all `m ≤ 2`) -/

private lemma hasTDecomposition_of_star {m : ℕ} (T : SimpleGraph (Fin (m + 1))) (hT : T.IsTree)
    (c : Fin (m + 1)) (hstar : ∀ x : Fin (m + 1), x ≠ c → T.Adj c x)
    {V : Type} [Finite V] (G : SimpleGraph V) (hreg : ∀ v, (G.neighborSet v).ncard = 2 * m) :
    HasTDecomposition T G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hT_adj_iff : ∀ u v : Fin (m + 1), T.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c) := by
    intro u v
    constructor
    · intro huv
      by_cases huc : u = c
      · exact Or.inl ⟨huc, by subst huc; exact (T.ne_of_adj huv).symm⟩
      · by_cases hvc : v = c
        · exact Or.inr ⟨hvc, huc⟩
        · exfalso
          have hcu : T.Adj c u := hstar u huc
          have hvc' : T.Adj v c := T.symm.symm _ _ (hstar v hvc)
          let w : T.Walk c c :=
            SimpleGraph.Walk.cons hcu
              (SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons hvc' SimpleGraph.Walk.nil))
          have hcyc : w.IsCycle := by
            rw [SimpleGraph.Walk.isCycle_def]
            refine ⟨?_, ?_, ?_⟩
            · simp [w, SimpleGraph.Walk.isTrail_def, huc, hvc, Ne.symm hvc, T.ne_of_adj huv]
            · simp [w]
            · simp [w, huc, hvc, T.ne_of_adj huv]
          exact hT.isAcyclic w hcyc
    · rintro (⟨rfl, hne⟩ | ⟨rfl, hne⟩)
      · exact hstar v hne
      · exact T.symm.symm _ _ (hstar u hne)
  have hdeg : ∀ v : V, G.degree v = 2 * m := by
    intro v
    have h1 : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← h1, hreg v]
  have heven : ∀ v : V, Even (G.degree v) := fun v => ⟨m, by rw [hdeg v]; ring⟩
  rcases exists_eulerian_orientation G.edgeFinset.card G le_rfl heven with ⟨D, hD_adj, hD_asym, hD_bal⟩
  have hout_card : ∀ v : V, (Finset.univ.filter (fun w => (v, w) ∈ D)).card = m := by
    intro v
    have hpart : G.neighborFinset v =
        (Finset.univ.filter (fun w => (v, w) ∈ D)) ∪ (Finset.univ.filter (fun w => (w, v) ∈ D)) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact hD_adj v w
    have hdisj : Disjoint (Finset.univ.filter (fun w => (v, w) ∈ D))
        (Finset.univ.filter (fun w => (w, v) ∈ D)) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hD_asym v w ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have hsum : G.degree v =
        (Finset.univ.filter (fun w => (v, w) ∈ D)).card +
        (Finset.univ.filter (fun w => (w, v) ∈ D)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj]
    have hbal := hD_bal v
    have hdv := hdeg v
    omega
  have hcard_ne : Fintype.card {x : Fin (m + 1) // x ≠ c} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    omega
  let eT : {x : Fin (m + 1) // x ≠ c} ≃ Fin m := Fintype.equivFinOfCardEq hcard_ne
  let outN : V → Finset V := fun v => Finset.univ.filter (fun w => (v, w) ∈ D)
  let eOut : ∀ v : V, Fin m ≃ {w : V // w ∈ outN v} := fun v =>
    (Fintype.equivFinOfCardEq ((Fintype.card_coe (outN v)).trans (hout_card v))).symm
  let fV : V → Fin (m + 1) → V := fun v x =>
    if h : x = c then v else (eOut v (eT ⟨x, h⟩)).1
  have hfV_inj : ∀ v : V, Function.Injective (fV v) := by
    intro v x y hxy
    by_cases hx : x = c <;> by_cases hy : y = c
    · rw [hx, hy]
    · simp only [fV, dif_pos hx, dif_neg hy] at hxy
      have hy2 : (eOut v (eT ⟨y, hy⟩)).1 ∈ outN v := (eOut v (eT ⟨y, hy⟩)).2
      rw [← hxy] at hy2
      have hvv : (v, v) ∈ D := (Finset.mem_filter.mp hy2).2
      exact False.elim (G.loopless.irrefl v ((hD_adj v v).mpr (Or.inl hvv)))
    · simp only [fV, dif_neg hx, dif_pos hy] at hxy
      have hx2 : (eOut v (eT ⟨x, hx⟩)).1 ∈ outN v := (eOut v (eT ⟨x, hx⟩)).2
      rw [hxy] at hx2
      have hvv : (v, v) ∈ D := (Finset.mem_filter.mp hx2).2
      exact False.elim (G.loopless.irrefl v ((hD_adj v v).mpr (Or.inl hvv)))
    · simp only [fV, dif_neg hx, dif_neg hy] at hxy
      have hsub : eOut v (eT ⟨x, hx⟩) = eOut v (eT ⟨y, hy⟩) := Subtype.ext hxy
      have h1 : (⟨x, hx⟩ : {z : Fin (m + 1) // z ≠ c}) = ⟨y, hy⟩ :=
        eT.injective ((eOut v).injective hsub)
      exact congrArg Subtype.val h1
  let homV : V → (T →g G) := fun v => {
    toFun := fV v
    map_rel' := by
      intro x y hxy
      rcases (hT_adj_iff x y).mp hxy with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
      · simp only [fV, dif_pos rfl, dif_neg hne]
        have hmem : (v, (eOut v (eT ⟨y, hne⟩)).1) ∈ D :=
          (Finset.mem_filter.mp (eOut v (eT ⟨y, hne⟩)).2).2
        exact (hD_adj v _).mpr (Or.inl hmem)
      · simp only [fV, dif_neg hne, dif_pos rfl]
        have hmem : (v, (eOut v (eT ⟨x, hne⟩)).1) ∈ D :=
          (Finset.mem_filter.mp (eOut v (eT ⟨x, hne⟩)).2).2
        exact (hD_adj _ v).mpr (Or.inr hmem)
  }
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨Fintype.card V, fun i => homV (eV.symm i), fun i => hfV_inj (eV.symm i), ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ u w =>
    have hadj : G.Adj u w := he
    rcases (hD_adj u w).mp hadj with huw | hwu
    · have hw_out : w ∈ outN u := Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw⟩
      let xsub : {x : Fin (m + 1) // x ≠ c} := eT.symm ((eOut u).symm ⟨w, hw_out⟩)
      refine ⟨(eV u, s(c, xsub.1)), ⟨?_, ?_⟩, ?_⟩
      · exact hstar xsub.1 xsub.2
      · change s(fV (eV.symm (eV u)) c, fV (eV.symm (eV u)) xsub.1) = s(u, w)
        simp only [Equiv.symm_apply_apply, fV, dif_pos rfl, dif_neg xsub.2, Subtype.coe_eta]
        simp only [xsub, Equiv.apply_symm_apply]
      · rintro ⟨i, eT'⟩ ⟨heT', hmap⟩
        induction eT' using Sym2.ind with
        | _ a b =>
          have hab : T.Adj a b := heT'
          rcases (hT_adj_iff a b).mp hab with ⟨ha_eq, hb⟩ | ⟨hb_eq, ha⟩
          · subst a
            simp only [Sym2.map_mk] at hmap
            change s(fV (eV.symm i) c, fV (eV.symm i) b) = s(u, w) at hmap
            simp only [fV, dif_pos rfl, dif_neg hb] at hmap
            have hDmem : (eV.symm i, (eOut (eV.symm i) (eT ⟨b, hb⟩)).1) ∈ D :=
              (Finset.mem_filter.mp (eOut (eV.symm i) (eT ⟨b, hb⟩)).2).2
            rcases Sym2.eq_iff.mp hmap with ⟨hv_eq, hw_eq⟩ | ⟨hv_eq, hw_eq⟩
            · have hi_eq : i = eV u := by rw [← hv_eq, Equiv.apply_symm_apply]
              rw [hv_eq] at hw_eq
              subst hi_eq
              have hsub : (⟨b, hb⟩ : {x : Fin (m + 1) // x ≠ c}) = xsub := by
                apply eT.injective
                apply (eOut u).injective
                apply Subtype.ext
                simpa [xsub] using hw_eq
              refine Prod.ext rfl ?_
              exact congrArg (fun z => s(c, z)) (congrArg Subtype.val hsub)
            · exfalso
              rw [hw_eq, hv_eq] at hDmem
              exact hD_asym u w ⟨huw, hDmem⟩
          · subst b
            simp only [Sym2.map_mk] at hmap
            change s(fV (eV.symm i) a, fV (eV.symm i) c) = s(u, w) at hmap
            simp only [fV, dif_pos rfl, dif_neg ha] at hmap
            have hDmem : (eV.symm i, (eOut (eV.symm i) (eT ⟨a, ha⟩)).1) ∈ D :=
              (Finset.mem_filter.mp (eOut (eV.symm i) (eT ⟨a, ha⟩)).2).2
            rcases Sym2.eq_iff.mp hmap with ⟨hw_eq, hv_eq⟩ | ⟨hw_eq, hv_eq⟩
            · exfalso
              rw [hw_eq, hv_eq] at hDmem
              exact hD_asym u w ⟨huw, hDmem⟩
            · have hi_eq : i = eV u := by rw [← hv_eq, Equiv.apply_symm_apply]
              rw [hv_eq] at hw_eq
              subst hi_eq
              have hsub : (⟨a, ha⟩ : {x : Fin (m + 1) // x ≠ c}) = xsub := by
                apply eT.injective
                apply (eOut u).injective
                apply Subtype.ext
                simpa [xsub] using hw_eq
              refine Prod.ext rfl ?_
              rw [Sym2.eq_swap]
              exact congrArg (fun z => s(c, z)) (congrArg Subtype.val hsub)
    · have hu_out : u ∈ outN w := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hwu⟩
      let xsub : {x : Fin (m + 1) // x ≠ c} := eT.symm ((eOut w).symm ⟨u, hu_out⟩)
      refine ⟨(eV w, s(c, xsub.1)), ⟨?_, ?_⟩, ?_⟩
      · exact hstar xsub.1 xsub.2
      · change s(fV (eV.symm (eV w)) c, fV (eV.symm (eV w)) xsub.1) = s(u, w)
        simp only [Equiv.symm_apply_apply, fV, dif_pos rfl, dif_neg xsub.2, Subtype.coe_eta]
        simp only [xsub, Equiv.apply_symm_apply]
        exact Sym2.eq_swap
      · rintro ⟨i, eT'⟩ ⟨heT', hmap⟩
        induction eT' using Sym2.ind with
        | _ a b =>
          have hab : T.Adj a b := heT'
          rcases (hT_adj_iff a b).mp hab with ⟨ha_eq, hb⟩ | ⟨hb_eq, ha⟩
          · subst a
            simp only [Sym2.map_mk] at hmap
            change s(fV (eV.symm i) c, fV (eV.symm i) b) = s(u, w) at hmap
            simp only [fV, dif_pos rfl, dif_neg hb] at hmap
            have hDmem : (eV.symm i, (eOut (eV.symm i) (eT ⟨b, hb⟩)).1) ∈ D :=
              (Finset.mem_filter.mp (eOut (eV.symm i) (eT ⟨b, hb⟩)).2).2
            rcases Sym2.eq_iff.mp hmap with ⟨hv_eq, hw_eq⟩ | ⟨hv_eq, hw_eq⟩
            · exfalso
              rw [hw_eq, hv_eq] at hDmem
              exact hD_asym u w ⟨hDmem, hwu⟩
            · have hi_eq : i = eV w := by rw [← hv_eq, Equiv.apply_symm_apply]
              rw [hv_eq] at hw_eq
              subst hi_eq
              have hsub : (⟨b, hb⟩ : {x : Fin (m + 1) // x ≠ c}) = xsub := by
                apply eT.injective
                apply (eOut w).injective
                apply Subtype.ext
                simpa [xsub] using hw_eq
              refine Prod.ext rfl ?_
              exact congrArg (fun z => s(c, z)) (congrArg Subtype.val hsub)
          · subst b
            simp only [Sym2.map_mk] at hmap
            change s(fV (eV.symm i) a, fV (eV.symm i) c) = s(u, w) at hmap
            simp only [fV, dif_pos rfl, dif_neg ha] at hmap
            have hDmem : (eV.symm i, (eOut (eV.symm i) (eT ⟨a, ha⟩)).1) ∈ D :=
              (Finset.mem_filter.mp (eOut (eV.symm i) (eT ⟨a, ha⟩)).2).2
            rcases Sym2.eq_iff.mp hmap with ⟨hw_eq, hv_eq⟩ | ⟨hw_eq, hv_eq⟩
            · have hi_eq : i = eV w := by rw [← hv_eq, Equiv.apply_symm_apply]
              rw [hv_eq] at hw_eq
              subst hi_eq
              have hsub : (⟨a, ha⟩ : {x : Fin (m + 1) // x ≠ c}) = xsub := by
                apply eT.injective
                apply (eOut w).injective
                apply Subtype.ext
                simpa [xsub] using hw_eq
              refine Prod.ext rfl ?_
              rw [Sym2.eq_swap]
              exact congrArg (fun z => s(c, z)) (congrArg Subtype.val hsub)
            · exfalso
              rw [hw_eq, hv_eq] at hDmem
              exact hD_asym u w ⟨hDmem, hwu⟩

private lemma tree_is_star_of_le_two {m : ℕ} (hm : m ≤ 2)
    (T : SimpleGraph (Fin (m + 1))) (hT : T.IsTree) :
    ∃ c : Fin (m + 1), ∀ x : Fin (m + 1), x ≠ c → T.Adj c x := by
  match m with
  | 0 =>
    refine ⟨0, fun x hx => False.elim (hx (Fin.ext (by omega)))⟩
  | 1 =>
    refine ⟨0, ?_⟩
    intro x hx
    have hx1 : x = 1 := by
      fin_cases x
      · exact absurd rfl hx
      · rfl
    subst hx1
    rcases hT.connected 0 1 with ⟨w⟩
    cases w with
    | cons h w' =>
      rename_i u
      have hu : u = 1 := by
        have hne : (0 : Fin 2) ≠ u := T.ne_of_adj h
        fin_cases u
        · exact absurd rfl hne
        · rfl
      subst hu
      exact h
  | 2 =>
    have hreach : ∀ a b : Fin 3, a ≠ b → T.Adj a b ∨ ∃ c : Fin 3, T.Adj a c ∧ T.Adj c b := by
      intro a b hab
      rcases (hT.connected a b).exists_isPath with ⟨w, hw⟩
      cases w with
      | nil => exact absurd rfl hab
      | cons h1 w1 =>
        rename_i u
        cases w1 with
        | nil => exact Or.inl h1
        | cons h2 w2 =>
          rename_i v
          cases w2 with
          | nil => exact Or.inr ⟨u, h1, h2⟩
          | cons h3 w3 =>
            exfalso
            have hnd : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                (SimpleGraph.Walk.cons h3 w3))).support.Nodup := hw.support_nodup
            have hlen : 4 ≤ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                (SimpleGraph.Walk.cons h3 w3))).support.length := by simp
            have hcard := hnd.length_le_card
            simp at hcard
            omega
    by_cases h01 : T.Adj 0 1
    · by_cases h02 : T.Adj 0 2
      · refine ⟨0, fun x hx => ?_⟩
        fin_cases x <;> first | exact absurd rfl hx | exact h01 | exact h02
      · rcases hreach 0 2 (by decide) with h | ⟨u, h0u, hu2⟩
        · exact absurd h h02
        · have hu1 : u = 1 := by
            have h1 : (0 : Fin 3) ≠ u := T.ne_of_adj h0u
            have h2 : u ≠ 2 := T.ne_of_adj hu2
            fin_cases u <;> first | exact absurd rfl h1 | rfl | exact absurd rfl h2
          subst hu1
          refine ⟨1, fun x hx => ?_⟩
          fin_cases x
          · exact T.symm.symm _ _ h01
          · exact absurd rfl hx
          · exact hu2
    · rcases hreach 0 1 (by decide) with h | ⟨u, h0u, hu1⟩
      · exact absurd h h01
      · have hu2 : u = 2 := by
          have h1 : (0 : Fin 3) ≠ u := T.ne_of_adj h0u
          have h2 : u ≠ 1 := T.ne_of_adj hu1
          fin_cases u <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
        subst hu2
        refine ⟨2, fun x hx => ?_⟩
        fin_cases x
        · exact T.symm.symm _ _ h0u
        · exact hu1
        · exact absurd rfl hx

/-! ### Part 3: Reduction to connected components -/

private lemma connected_induce_comp {V : Type} (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected := by
  have hne : Nonempty C.supp := by
    rcases Quot.exists_rep C with ⟨v, rfl⟩
    exact ⟨⟨v, rfl⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  have hreach : G.Reachable u v :=
    SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
  rcases hreach with ⟨w⟩
  have hsub : ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ C.supp),
      ∃ hb : b ∈ C.supp, Nonempty ((G.induce C.supp).Walk ⟨a, ha⟩ ⟨b, hb⟩) := by
    intro a b p
    induction p with
    | nil =>
      intro ha
      exact ⟨ha, ⟨SimpleGraph.Walk.nil⟩⟩
    | cons hadj p' ih =>
      rename_i a' x b'
      intro ha'
      have hx : x ∈ C.supp := by
        change G.connectedComponentMk x = C
        rw [← ha']
        exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).symm
      rcases ih hx with ⟨hb', ⟨q⟩⟩
      have hadj' : (G.induce C.supp).Adj ⟨a', ha'⟩ ⟨x, hx⟩ := hadj
      exact ⟨hb', ⟨SimpleGraph.Walk.cons hadj' q⟩⟩
  rcases hsub w hu with ⟨_, ⟨q⟩⟩
  exact ⟨q⟩

private lemma hasTDecomposition_of_connected {m : ℕ} (T : SimpleGraph (Fin (m + 1)))
    (hconn_case : ∀ (W : Type) [Finite W] (H : SimpleGraph W),
      H.Connected → (∀ w, (H.neighborSet w).ncard = 2 * m) → HasTDecomposition T H)
    {V : Type} [Finite V] (G : SimpleGraph V) (hreg : ∀ v, (G.neighborSet v).ncard = 2 * m) :
    HasTDecomposition T G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.ConnectedComponent := Fintype.ofSurjective G.connectedComponentMk Quot.exists_rep
  have hcomp_dec : ∀ C : G.ConnectedComponent, HasTDecomposition T (G.induce C.supp) := by
    intro C
    apply hconn_case C.supp (G.induce C.supp) (connected_induce_comp G C)
    intro ⟨v, hv⟩
    have hbij : ((G.induce C.supp).neighborSet ⟨v, hv⟩).ncard = (G.neighborSet v).ncard := by
      have himg : Subtype.val '' ((G.induce C.supp).neighborSet ⟨v, hv⟩) = G.neighborSet v := by
        ext w
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj, Subtype.exists]
        constructor
        · rintro ⟨u, _, hvu, rfl⟩; exact hvu
        · intro hvw
          have hwC : w ∈ C.supp := by
            change G.connectedComponentMk w = C
            rw [← hv]
            exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hvw)).symm
          exact ⟨w, hwC, hvw, rfl⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    rw [hbij, hreg v]
  choose kC φC hφC_inj hφC_cov using hcomp_dec
  let idxType := Σ C : G.ConnectedComponent, Fin (kC C)
  let eIdx : idxType ≃ Fin (Fintype.card idxType) := Fintype.equivFin idxType
  let liftHom : ∀ C : G.ConnectedComponent, Fin (kC C) → (T →g G) := fun C i =>
    (SimpleGraph.Embedding.induce C.supp).toHom.comp (φC C i)
  refine ⟨Fintype.card idxType, fun j => liftHom (eIdx.symm j).1 (eIdx.symm j).2, ?_, ?_⟩
  · intro j
    exact Subtype.val_injective.comp (hφC_inj (eIdx.symm j).1 (eIdx.symm j).2)
  · intro e he
    induction e using Sym2.ind with
    | _ u w =>
      have huw : G.Adj u w := he
      let C := G.connectedComponentMk u
      have huC : u ∈ C.supp := rfl
      have hwC : w ∈ C.supp := by
        change G.connectedComponentMk w = G.connectedComponentMk u
        exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huw)).symm
      have heC : s(⟨u, huC⟩, ⟨w, hwC⟩) ∈ (G.induce C.supp).edgeSet := huw
      rcases hφC_cov C _ heC with ⟨⟨i0, eT0⟩, ⟨heT0, hmap0⟩, huniq0⟩
      refine ⟨(eIdx ⟨C, i0⟩, eT0), ⟨heT0, ?_⟩, ?_⟩
      · have hsymm : eIdx.symm (eIdx ⟨C, i0⟩) = ⟨C, i0⟩ := eIdx.symm_apply_apply ⟨C, i0⟩
        change Sym2.map (⇑(liftHom (eIdx.symm (eIdx ⟨C, i0⟩)).1 (eIdx.symm (eIdx ⟨C, i0⟩)).2)) eT0 = s(u, w)
        rw [hsymm]
        have hcomp : Sym2.map (⇑(liftHom C i0)) eT0 =
            Sym2.map Subtype.val (Sym2.map (⇑(φC C i0)) eT0) := by
          rw [Sym2.map_map]; rfl
        rw [hcomp, hmap0]
        rfl
      · rintro ⟨j, eT'⟩ ⟨heT', hmap'⟩
        rcases hpair_eq : eIdx.symm j with ⟨C', i'⟩
        have hj_eq : j = eIdx ⟨C', i'⟩ := by rw [← hpair_eq, Equiv.apply_symm_apply]
        induction eT' using Sym2.ind with
        | _ a b =>
          have hmap_ab : s((φC C' i' a).1, (φC C' i' b).1) = s(u, w) := by
            have hmap'' : Sym2.map (⇑(liftHom (eIdx.symm j).1 (eIdx.symm j).2)) s(a, b) = s(u, w) := hmap'
            rw [hpair_eq] at hmap''
            simpa [liftHom, Sym2.map_mk] using hmap''
          have hC'_eq : C' = C := by
            rcases Sym2.eq_iff.mp hmap_ab with ⟨ha, _⟩ | ⟨ha, _⟩
            · have haC : (φC C' i' a).1 ∈ C'.supp := (φC C' i' a).2
              rw [ha] at haC
              exact haC.symm
            · have haC : (φC C' i' a).1 ∈ C'.supp := (φC C' i' a).2
              rw [ha] at haC
              exact haC.symm.trans hwC
          subst hC'_eq
          have hsub_map : Sym2.map (⇑(φC C i')) s(a, b) = s(⟨u, huC⟩, ⟨w, hwC⟩) := by
            have hinj : Function.Injective (Sym2.map (Subtype.val : C.supp → V)) :=
              Sym2.map.injective Subtype.val_injective
            apply hinj
            simpa [Sym2.map_mk] using hmap_ab
          have hpair := huniq0 (i', s(a, b)) ⟨heT', hsub_map⟩
          have hi'_eq : i' = i0 := congrArg Prod.fst hpair
          have he_eq : s(a, b) = eT0 := congrArg Prod.snd hpair
          apply Prod.ext
          · rw [hj_eq, hi'_eq]
          · exact he_eq

end

theorem main : H1 → H2 → type_of% @OMA.S_graham_haggkvist_conjecture.main := by
  intro h1 h2 m T hT V _ G hreg
  by_cases hstar : ∃ c : Fin (m + 1), ∀ x : Fin (m + 1), x ≠ c → T.Adj c x
  · rcases hstar with ⟨c, hc⟩
    exact hasTDecomposition_of_star T hT c hc G hreg
  · have hm3 : 3 ≤ m := by
      by_contra hlt
      exact hstar (tree_is_star_of_le_two (by omega) T hT)
    apply hasTDecomposition_of_connected T _ G hreg
    intro W _ H hHconn hHreg
    by_cases hbip : Nonempty (H.Coloring (Fin 2))
    · exact h1 m hm3 T hT hstar W H hHconn hbip hHreg
    · exact h2 m hm3 T hT hstar W H hHconn (not_nonempty_iff.mp hbip) hHreg

end OMA.R_graham_haggkvist_conjecture_R1
