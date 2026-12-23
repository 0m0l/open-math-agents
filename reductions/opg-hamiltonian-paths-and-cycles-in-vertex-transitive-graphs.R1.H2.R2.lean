import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1

namespace OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R2

open OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

/-- Even composite sparse vertex-transitive case (`8 ≤ |V|`, even, `3 ≤ deg`, `2 * deg < |V|`):
every finite connected vertex-transitive graph of even composite order `≥ 8` and degree `3 ≤ d < |V|/2`
has a Hamiltonian path. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    8 ≤ Fintype.card V → ¬ (Fintype.card V).Prime → Fintype.card V % 2 = 0 →
    G.Connected → IsVertexTransitive G →
    (∀ v : V, 3 ≤ (G.neighborSet v).ncard ∧ 2 * (G.neighborSet v).ncard < Fintype.card V) →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

/-- Odd composite sparse vertex-transitive case (`9 ≤ |V|`, odd, `3 ≤ deg`, `2 * deg < |V|`):
every finite connected vertex-transitive graph of odd composite order `≥ 9` and degree `3 ≤ d < |V|/2`
has a Hamiltonian path. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    9 ≤ Fintype.card V → ¬ (Fintype.card V).Prime → Fintype.card V % 2 = 1 →
    G.Connected → IsVertexTransitive G →
    (∀ v : V, 3 ≤ (G.neighborSet v).ncard ∧ 2 * (G.neighborSet v).ncard < Fintype.card V) →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

section

/-- Convert a nonempty `IsChain G.Adj` list into a `SimpleGraph.Walk` with the same `support`. -/
private lemma walk_of_chain {V : Type} {G : SimpleGraph V} :
    ∀ (L : List V), L ≠ [] → L.IsChain G.Adj →
      ∃ (u v : V) (p : G.Walk u v), p.support = L := by
  intro L
  induction L with
  | nil => intro hne; exact absurd rfl hne
  | cons a rest ih =>
    intro _ hch
    match rest with
    | [] => exact ⟨a, a, SimpleGraph.Walk.nil, rfl⟩
    | b :: tl =>
      have hab : G.Adj a b := by
        cases hch with
        | cons_cons h _ => exact h
      have hch' : (b :: tl).IsChain G.Adj := by
        cases hch with
        | cons_cons _ h => exact h
      rcases ih (List.cons_ne_nil b tl) hch' with ⟨u, v, p, hp⟩
      have hub : u = b := by
        have h1 : p.support.head? = some b := by rw [hp]; rfl
        rw [← SimpleGraph.Walk.cons_tail_support] at h1
        exact Option.some.inj h1
      subst hub
      exact ⟨a, v, SimpleGraph.Walk.cons hab p, by simp [hp]⟩

/-- Any `Nodup` `IsChain G.Adj` list of length `Fintype.card V` yields a Hamiltonian path. -/
private lemma hamiltonian_of_full_chain {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : List V} (hnd : L.Nodup) (hch : L.IsChain G.Adj)
    (hlen : L.length = Fintype.card V) (hpos : 0 < Fintype.card V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  have hne : L ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  rcases walk_of_chain L hne hch with ⟨u, v, p, hp⟩
  refine ⟨u, v, p, ?_⟩
  intro x
  rw [hp]
  have hmem : x ∈ L := by
    have hcard : L.toFinset.card = Fintype.card V := by
      rw [List.toFinset_card_of_nodup hnd, hlen]
    have huniv : L.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    have : x ∈ L.toFinset := by rw [huniv]; exact Finset.mem_univ x
    exact List.mem_toFinset.mp this
  exact List.count_eq_one_of_mem hnd hmem

/-- Connectedness cut lemma: if `G` is connected and `L` is a nonempty list with `L.length < |V|`
and `L.Nodup`, there exists an edge between some vertex `x ∈ L` and some vertex `w ∉ L`. -/
private lemma exists_edge_out_of_list {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {L : List V}
    (hne : L ≠ []) (hnd : L.Nodup) (hlt : L.length < Fintype.card V) :
    ∃ x ∈ L, ∃ w, w ∉ L ∧ G.Adj x w := by
  have hcard : L.toFinset.card < Fintype.card V := by
    rw [List.toFinset_card_of_nodup hnd]; exact hlt
  have hne_univ : L.toFinset ≠ Finset.univ := by
    intro h; rw [h, Finset.card_univ] at hcard; omega
  have hex_out : ∃ y : V, y ∉ L := by
    by_contra hall
    push Not at hall
    apply hne_univ
    ext y
    simp [hall y]
  rcases hex_out with ⟨y, hy_not⟩
  rcases List.exists_mem_of_ne_nil L hne with ⟨x0, hx0⟩
  rcases hconn x0 y with ⟨w⟩
  have hwalk : ∀ {a b : V} (p : G.Walk a b), a ∈ L → b ∉ L →
      ∃ x ∈ L, ∃ z, z ∉ L ∧ G.Adj x z := by
    intro a b p
    induction p with
    | nil => intro ha hna; exact absurd ha hna
    | cons hadj p' ih =>
      rename_i a' c b'
      intro ha' hnb'
      by_cases hc : c ∈ L
      · exact ih hc hnb'
      · exact ⟨a', ha', c, hc, hadj⟩
  exact hwalk w hx0 hy_not

/-- Rotation-extension lemma: if `C` is a `Nodup` cyclic chain of length `k` (`2 ≤ k < |V|`)
in a connected graph `G`, there exists a `Nodup` chain of length `k + 1`. -/
private lemma exists_longer_chain_of_cycle {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {C : List V}
    (hnd : C.Nodup) (hch : C.IsChain G.Adj) (hge2 : 2 ≤ C.length)
    (hlt : C.length < Fintype.card V)
    (hclose : G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega))) :
    ∃ L' : List V, L'.length = C.length + 1 ∧ L'.Nodup ∧ L'.IsChain G.Adj := by
  have hne : C ≠ [] := by intro h; subst h; simp at hge2
  rcases exists_edge_out_of_list hconn hne hnd hlt with ⟨x, hxC, w, hw_not, hxw⟩
  set k := C.length with hk_def
  set r := C.idxOf x with hr_def
  have hr_lt : r < k := List.idxOf_lt_length_of_mem hxC
  have hr_get : C[r]'hr_lt = x := List.getElem_idxOf hr_lt
  -- Build the rotated list `R = [C[r], C[(r+1)%k], ..., C[(r+k-1)%k]]` of length `k`,
  -- then prepend `w` to get length `k + 1`.
  let rot : Fin k → V := fun i => C[(r + i.1) % k]'(Nat.mod_lt _ (by omega))
  have hrot_inj : Function.Injective rot := by
    intro i j hij
    have hnd_get := List.nodup_iff_injective_getElem.mp hnd
    have hidx : (⟨(r + i.1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
        ⟨(r + j.1) % k, Nat.mod_lt _ (by omega)⟩ := hnd_get hij
    have hmod : (r + i.1) % k = (r + j.1) % k := congrArg Fin.val hidx
    have hi := i.2; have hj := j.2
    apply Fin.ext
    by_cases hri : r + i.1 < k <;> by_cases hrj : r + j.1 < k
    · rw [Nat.mod_eq_of_lt hri, Nat.mod_eq_of_lt hrj] at hmod; omega
    · rw [Nat.mod_eq_of_lt hri, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_of_lt hrj, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  let R : List V := List.ofFn rot
  have hR_len : R.length = k := List.length_ofFn
  have hR_nd : R.Nodup := List.nodup_ofFn.mpr hrot_inj
  have hR_ch : R.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [R, List.getElem_ofFn, rot]
    have hstep_mod : ∀ (a : ℕ) (ha : a < k),
        G.Adj (C[a]'(by omega)) (C[(a + 1) % k]'(by have := Nat.mod_lt (a + 1) (by omega : 0 < k); omega)) := by
      intro a ha
      by_cases hlast : a + 1 = k
      · have hmod0 : (a + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        have ha_eq : a = C.length - 1 := by omega
        have h1 : C[a]'(by omega) = C[C.length - 1]'(by omega) := by congr 1
        have h2 : C[(a + 1) % k]'(by have := Nat.mod_lt (a + 1) (by omega : 0 < k); omega) =
            C[0]'(by omega) := by congr 1
        rw [h1, h2]
        exact hclose
      · have hmod1 : (a + 1) % k = a + 1 := Nat.mod_eq_of_lt (by omega)
        have hch_get := List.isChain_iff_getElem.mp hch
        have h2 : C[(a + 1) % k]'(by have := Nat.mod_lt (a + 1) (by omega : 0 < k); omega) =
            C[a + 1]'(by omega) := by congr 1
        rw [h2]
        exact hch_get a (by omega)
    have hmod_next : (r + (i + 1)) % k = ((r + i) % k + 1) % k := by
      rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
    have hres := hstep_mod ((r + i) % k) (Nat.mod_lt _ (by omega))
    have h2 : C[(r + (i + 1)) % k]'(Nat.mod_lt _ (by omega)) =
        C[((r + i) % k + 1) % k]'(Nat.mod_lt _ (by omega)) := by congr 1
    rw [h2]
    exact hres
  have hw_not_R : w ∉ R := by
    intro hwR
    rcases List.mem_ofFn.mp hwR with ⟨j, hj⟩
    apply hw_not
    rw [← hj]
    exact List.getElem_mem _
  have hR_head_adj : G.Adj w (R[0]'(by rw [hR_len]; omega)) := by
    simp only [R, List.getElem_ofFn, rot, add_zero, Nat.mod_eq_of_lt hr_lt, hr_get]
    exact G.symm.symm _ _ hxw
  refine ⟨w :: R, by simp [hR_len], List.nodup_cons.mpr ⟨hw_not_R, hR_nd⟩, ?_⟩
  match hR_eq : R with
  | [] => rw [hR_eq] at hR_len; simp at hR_len; omega
  | a :: tl =>
    have ha0 : a = R[0]'(by rw [hR_len]; omega) := by simp [hR_eq]
    have hch_tl : (a :: tl).IsChain G.Adj := hR_eq ▸ hR_ch
    exact List.IsChain.cons_cons (ha0 ▸ hR_head_adj) hch_tl

/-- Unified maximal-path theorem: in any finite connected graph `G` on `V` (`3 ≤ |V|`), if EITHER
`∀ v, |V| ≤ 2 * deg(v)` (Dirac) OR `∀ v, deg(v) = 2` (2-regular), then `G` has a Hamiltonian path. -/
private lemma hamiltonian_of_dirac_or_deg_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : 3 ≤ Fintype.card V) (hconn : G.Connected)
    (hcond : (∀ v : V, Fintype.card V ≤ 2 * G.degree v) ∨ (∀ v : V, G.degree v = 2)) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  classical
  let P : ℕ → Prop := fun len =>
    ∃ L : List V, L.length = len ∧ L.Nodup ∧ L.IsChain G.Adj
  have hP1 : P 1 := by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rcases hne with ⟨v0⟩
    exact ⟨[v0], rfl, by simp, by simp⟩
  have hP_bdd : ∀ len, P len → len ≤ Fintype.card V := by
    rintro len ⟨L, rfl, hnd, _⟩
    simpa using hnd.length_le_card
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter P
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP1⟩⟩
  let k := S.max' hS_ne
  have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
  have hPk : P k := (Finset.mem_filter.mp hk_mem).2
  have hk_le : k ≤ Fintype.card V := hP_bdd k hPk
  have hk_max : ∀ len, P len → len ≤ k := fun len hPlen =>
    Finset.le_max' S len (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_bdd len hPlen)), hPlen⟩)
  rcases hPk with ⟨L, hLlen, hLnd, hLch⟩
  -- Since `G` is connected on `≥ 3` vertices, `k ≥ 2` (and in fact `k ≥ 3`!).
  have hk_ge2 : 2 ≤ k := by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rcases hne with ⟨v0⟩
    rcases Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v0 with ⟨v1, hv1⟩
    rcases hconn v0 v1 with ⟨w⟩
    cases w with
    | nil => exact absurd rfl hv1.symm
    | @cons _ u _ hadj _ =>
      have hP2 : P 2 := ⟨[v0, u], rfl, by simp [G.ne_of_adj hadj], by simp [hadj]⟩
      exact hk_max 2 hP2
  by_cases hfull : k = Fintype.card V
  · exact hamiltonian_of_full_chain hLnd hLch (hLlen.trans hfull) (by omega)
  · exfalso
    have hk_lt : k < Fintype.card V := by omega
    let v0 : V := L[0]'(by omega)
    let vk : V := L[k - 1]'(by omega)
    -- Every neighbor of `v0` lies in `L`, and every neighbor of `vk` lies in `L`.
    have hv0_nb_in : ∀ w : V, G.Adj v0 w → w ∈ L := by
      intro w hadj
      by_contra hw_not
      have hnd' : (w :: L).Nodup := List.nodup_cons.mpr ⟨hw_not, hLnd⟩
      have hch' : (w :: L).IsChain G.Adj := by
        match hLeq : L with
        | [] => simp at hLlen; omega
        | a :: tl =>
          have ha : a = v0 := by simp [v0, hLeq]
          exact List.IsChain.cons_cons (ha ▸ G.symm.symm _ _ hadj) hLch
      have hP' : P (k + 1) := ⟨w :: L, by simp [hLlen], hnd', hch'⟩
      have := hk_max (k + 1) hP'
      omega
    have hvk_nb_in : ∀ w : V, G.Adj vk w → w ∈ L := by
      intro w hadj
      by_contra hw_not
      have hnd' : (w :: L.reverse).Nodup :=
        List.nodup_cons.mpr ⟨fun h => hw_not (List.mem_reverse.mp h), List.nodup_reverse.mpr hLnd⟩
      have hch_rev : L.reverse.IsChain G.Adj := by
        rw [List.isChain_reverse]
        exact hLch.imp (fun {a b} h => G.symm.symm _ _ h)
      have hch' : (w :: L.reverse).IsChain G.Adj := by
        match hLeq : L.reverse with
        | [] =>
          have : L.length = 0 := by simpa [hLeq] using (List.length_reverse (as := L)).symm
          omega
        | a :: tl =>
          have ha : a = vk := by
            have hget0 : L.reverse[0]'(by rw [List.length_reverse]; omega) = a := by simp [hLeq]
            have hrev0 : L.reverse[0]'(by rw [List.length_reverse]; omega) = L[L.length - 1]'(by omega) := by
              rw [List.getElem_reverse]; congr 1
            rw [← hget0, hrev0]
            simp [vk, hLlen]
          have hch_tl : (a :: tl).IsChain G.Adj := hLeq ▸ hch_rev
          exact List.IsChain.cons_cons (ha ▸ G.symm.symm _ _ hadj) hch_tl
      have hP' : P (k + 1) := ⟨w :: L.reverse, by simp [hLlen], hnd', hch'⟩
      have := hk_max (k + 1) hP'
      omega
    -- Produce a `k`-cycle `C` contradicting maximality via `exists_longer_chain_of_cycle`.
    have hex_cycle : ∃ C : List V, ∃ (hClen : C.length = k), C.Nodup ∧ C.IsChain G.Adj ∧
        G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega)) := by
      rcases hcond with hdirac | hdeg2
      · -- Dirac case: pigeonhole on `Fin (k - 1)` produces `i` with `v0 ~ L[i + 1]` and `vk ~ L[i]`.
        let A : Finset (Fin (k - 1)) :=
          Finset.univ.filter (fun i => G.Adj v0 (L[i.1 + 1]'(by omega)))
        let B : Finset (Fin (k - 1)) :=
          Finset.univ.filter (fun i => G.Adj vk (L[i.1]'(by omega)))
        have hA_card : A.card = G.degree v0 := by
          have himg : G.neighborFinset v0 = A.image (fun i => L[i.1 + 1]'(by omega)) := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, A, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · intro hadj
              have hwL := hv0_nb_in w hadj
              set idx := L.idxOf w
              have hidx_lt : idx < L.length := List.idxOf_lt_length_of_mem hwL
              have hidx_get : L[idx]'hidx_lt = w := List.getElem_idxOf hidx_lt
              have hidx_ne0 : idx ≠ 0 := by
                intro h0
                have : v0 = w := by simpa [v0, h0] using hidx_get
                exact G.loopless.irrefl v0 (this ▸ hadj)
              refine ⟨⟨idx - 1, by omega⟩, ?_, ?_⟩
              · simpa [Nat.sub_add_cancel (by omega : 1 ≤ idx), hidx_get] using hadj
              · simpa [Nat.sub_add_cancel (by omega : 1 ≤ idx)] using hidx_get
            · rintro ⟨i, hadj, rfl⟩; exact hadj
          rw [← SimpleGraph.card_neighborFinset_eq_degree, himg, Finset.card_image_of_injective]
          intro i j hij
          have hnd_get := List.nodup_iff_injective_getElem.mp hLnd
          have heq := congrArg Fin.val (hnd_get (a₁ := ⟨i.1 + 1, by omega⟩) (a₂ := ⟨j.1 + 1, by omega⟩) hij)
          exact Fin.ext (by dsimp only at heq; omega)
        have hB_card : B.card = G.degree vk := by
          have himg : G.neighborFinset vk = B.image (fun i => L[i.1]'(by omega)) := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, B, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · intro hadj
              have hwL := hvk_nb_in w hadj
              set idx := L.idxOf w
              have hidx_lt : idx < L.length := List.idxOf_lt_length_of_mem hwL
              have hidx_get : L[idx]'hidx_lt = w := List.getElem_idxOf hidx_lt
              have hidx_ne : idx ≠ k - 1 := by
                intro hlast
                have : vk = w := by simpa [vk, hlast] using hidx_get
                exact G.loopless.irrefl vk (this ▸ hadj)
              refine ⟨⟨idx, by omega⟩, ?_, hidx_get⟩
              simpa [hidx_get] using hadj
            · rintro ⟨i, hadj, rfl⟩; exact hadj
          rw [← SimpleGraph.card_neighborFinset_eq_degree, himg, Finset.card_image_of_injective]
          intro i j hij
          have hnd_get := List.nodup_iff_injective_getElem.mp hLnd
          have heq := congrArg Fin.val (hnd_get (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij)
          exact Fin.ext (by dsimp only at heq; omega)
        have hinter_ne : (A ∩ B).Nonempty := by
          have h1 := Finset.card_union_add_card_inter A B
          have h2 : (A ∪ B).card ≤ k - 1 := by
            simpa using Finset.card_le_univ (A ∪ B)
          have hd0 := hdirac v0
          have hdk := hdirac vk
          have hpos : 0 < (A ∩ B).card := by omega
          exact Finset.card_pos.mp hpos
        rcases hinter_ne with ⟨i, hiAB⟩
        have hiA : G.Adj v0 (L[i.1 + 1]'(by omega)) := (Finset.mem_filter.mp (Finset.mem_inter.mp hiAB).1).2
        have hiB : G.Adj vk (L[i.1]'(by omega)) := (Finset.mem_filter.mp (Finset.mem_inter.mp hiAB).2).2
        -- Construct the cycle `C := L.take (i + 1) ++ (L.drop (i + 1)).reverse`.
        let L1 := L.take (i.1 + 1)
        let L2 := (L.drop (i.1 + 1)).reverse
        let C := L1 ++ L2
        have hL1_len : L1.length = i.1 + 1 := by simp [L1]; omega
        have hL2_len : L2.length = k - (i.1 + 1) := by simp [L2, hLlen]
        have hC_len : C.length = k := by simp [C, hL1_len, hL2_len]; omega
        have hC_perm : C.Perm L := by
          have h1 : L.take (i.1 + 1) ++ L.drop (i.1 + 1) = L := List.take_append_drop (i.1 + 1) L
          have h2 : L2.Perm (L.drop (i.1 + 1)) := List.reverse_perm _
          simpa [C, L1, h1] using List.Perm.append_left L1 h2
        have hC_nd : C.Nodup := hC_perm.nodup_iff.mpr hLnd
        have hL1_ch : L1.IsChain G.Adj := by
          rw [List.isChain_iff_getElem]
          intro j hj
          have hch_get := List.isChain_iff_getElem.mp hLch
          simpa [L1] using hch_get j (by omega)
        have hL2_ch : L2.IsChain G.Adj := by
          rw [List.isChain_reverse]
          have hdrop_ch : (L.drop (i.1 + 1)).IsChain G.Adj := by
            rw [List.isChain_iff_getElem]
            intro j hj
            have hch_get := List.isChain_iff_getElem.mp hLch
            simpa [Nat.add_assoc] using hch_get (i.1 + 1 + j) (by simp at hj; omega)
          exact hdrop_ch.imp (fun {a b} h => G.symm.symm _ _ h)
        have hC_ch : C.IsChain G.Adj := by
          rw [List.isChain_iff_getElem]
          intro j hj
          by_cases hj1 : j + 1 < L1.length
          · have hget1 : C[j]'(by omega) = L1[j]'(by omega) := List.getElem_append_left (by omega)
            have hget2 : C[j + 1]'(by omega) = L1[j + 1]'hj1 := List.getElem_append_left hj1
            rw [hget1, hget2]
            exact List.isChain_iff_getElem.mp hL1_ch j hj1
          · by_cases hjeq : j + 1 = L1.length
            · have hget1 : C[j]'(by omega) = L[i.1]'(by omega) := by
                rw [List.getElem_append_left (by omega)]
                simp [L1, show j = i.1 by omega]
              have hget2 : C[j + 1]'(by omega) = vk := by
                rw [List.getElem_append_right (by omega)]
                have h0 : j + 1 - L1.length = 0 := by omega
                simp only [L2, h0, List.getElem_reverse, List.length_drop, hLlen, List.getElem_drop,
                  vk]
                congr 1; omega
              rw [hget1, hget2]
              exact G.symm.symm _ _ hiB
            · have hget1 : C[j]'(by omega) = L2[j - L1.length]'(by omega) :=
                List.getElem_append_right (by omega)
              have hget2 : C[j + 1]'(by omega) = L2[j - L1.length + 1]'(by omega) := by
                rw [List.getElem_append_right (by omega)]
                congr 1; omega
              rw [hget1, hget2]
              exact List.isChain_iff_getElem.mp hL2_ch (j - L1.length) (by omega)
        have hC_close : G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega)) := by
          have hlast : C[C.length - 1]'(by omega) = L[i.1 + 1]'(by omega) := by
            rw [List.getElem_append_right (by omega)]
            simp only [L2, List.getElem_reverse, List.length_drop, hLlen, List.getElem_drop]
            congr 1; omega
          have hfirst : C[0]'(by omega) = v0 := by
            rw [List.getElem_append_left (by omega)]
            simp [L1, v0]
          rw [hlast, hfirst]
          exact G.symm.symm _ _ hiA
        exact ⟨C, hC_len, hC_nd, hC_ch, hC_close⟩
      · -- 2-regular case: `v0` has 2 neighbors in `L`, one is `L[1]` and the other must be `L[k-1]`.
        have hv1_adj : G.Adj v0 (L[1]'(by omega)) := by
          have hch_get := List.isChain_iff_getElem.mp hLch
          exact hch_get 0 (by omega)
        have hcard2 : 1 < (G.neighborFinset v0).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 v0]; omega
        rcases Finset.exists_mem_ne hcard2 (L[1]'(by omega)) with ⟨z, hz_nb, hz_ne1⟩
        have hv0z : G.Adj v0 z := (SimpleGraph.mem_neighborFinset G v0 z).mp hz_nb
        have hzL : z ∈ L := hv0_nb_in z hv0z
        set idx := L.idxOf z
        have hidx_lt : idx < L.length := List.idxOf_lt_length_of_mem hzL
        have hidx_get : L[idx]'hidx_lt = z := List.getElem_idxOf hidx_lt
        have hidx_ne0 : idx ≠ 0 := by
          intro h0
          have : v0 = z := by simpa [v0, h0] using hidx_get
          exact G.loopless.irrefl v0 (this ▸ hv0z)
        have hidx_ne1 : idx ≠ 1 := by
          intro h1
          have : L[1]'(by omega) = z := by simpa [h1] using hidx_get
          exact hz_ne1 this.symm
        have hidx_last : idx = k - 1 := by
          by_contra hne_last
          -- `L[idx]` has 3 distinct neighbors: `v0`, `L[idx - 1]`, `L[idx + 1]`.
          have hch_get := List.isChain_iff_getElem.mp hLch
          have hnb1 : L[idx - 1]'(by omega) ∈ G.neighborFinset z := by
            rw [SimpleGraph.mem_neighborFinset]
            have h := hch_get (idx - 1) (by omega)
            have heq_idx : L[idx - 1 + 1]'(by omega) = z := by
              have hfin : (⟨idx - 1 + 1, by omega⟩ : Fin L.length) = ⟨idx, hidx_lt⟩ :=
                Fin.ext (by dsimp only; omega)
              exact (congrArg (fun j : Fin L.length => L[j.1]'j.2) hfin).trans hidx_get
            rw [heq_idx] at h
            exact G.symm.symm _ _ h
          have hnb2 : L[idx + 1]'(by omega) ∈ G.neighborFinset z := by
            rw [SimpleGraph.mem_neighborFinset]
            have h := hch_get idx (by omega)
            rwa [hidx_get] at h
          have hnb0 : v0 ∈ G.neighborFinset z :=
            (SimpleGraph.mem_neighborFinset G z v0).mpr (G.symm.symm _ _ hv0z)
          have hnd_get := List.nodup_iff_injective_getElem.mp hLnd
          have hne01 : v0 ≠ L[idx - 1]'(by omega) := fun h => by
            have := congrArg Fin.val (hnd_get (a₁ := ⟨0, by omega⟩) (a₂ := ⟨idx - 1, by omega⟩) h)
            dsimp only at this; omega
          have hne02 : v0 ≠ L[idx + 1]'(by omega) := fun h => by
            have := congrArg Fin.val (hnd_get (a₁ := ⟨0, by omega⟩) (a₂ := ⟨idx + 1, by omega⟩) h)
            dsimp only at this; omega
          have hne12 : L[idx - 1]'(by omega) ≠ L[idx + 1]'(by omega) := fun h => by
            have := congrArg Fin.val (hnd_get (a₁ := ⟨idx - 1, by omega⟩) (a₂ := ⟨idx + 1, by omega⟩) h)
            dsimp only at this; omega
          have hsub : ({v0, L[idx - 1]'(by omega), L[idx + 1]'(by omega)} : Finset V) ⊆ G.neighborFinset z := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          have h3le : 3 ≤ (G.neighborFinset z).card := by
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
                Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton] at hc
            exact hc
          rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 z] at h3le
          omega
        have hclose : G.Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
          have : L[L.length - 1]'(by omega) = z := by simpa [hLlen, hidx_last] using hidx_get
          rw [this]
          exact G.symm.symm _ _ hv0z
        exact ⟨L, hLlen, hLnd, hLch, hclose⟩
    rcases hex_cycle with ⟨C, hClen, hCnd, hCch, hCclose⟩
    rcases exists_longer_chain_of_cycle hconn hCnd hCch (by omega) (by omega) hCclose with
      ⟨L', hL'len, hL'nd, hL'ch⟩
    have := hk_max (k + 1) ⟨L', by omega, hL'nd, hL'ch⟩
    omega

/-- Every vertex-transitive finite graph is regular, and if connected on `≥ 3` vertices has
degree `≥ 2`. -/
private lemma vt_regular_and_deg_ge_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : 3 ≤ Fintype.card V) (hconn : G.Connected) (hvt : IsVertexTransitive G) :
    (∀ u v : V, G.degree u = G.degree v) ∧ (∀ v : V, 2 ≤ G.degree v) := by
  have hreg : ∀ u v : V, G.degree u = G.degree v := by
    intro u v
    rcases hvt u v with ⟨f, hfu⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have himg : G.neighborFinset v = (G.neighborFinset u).map f.toEquiv.toEmbedding := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hvy
        refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
        have : G.Adj (f u) (f (f.symm y)) := by simpa [hfu] using hvy
        exact f.map_rel_iff.mp this
      · rintro ⟨x, hux, rfl⟩
        rw [← hfu]
        exact f.map_rel_iff.mpr hux
    rw [himg, Finset.card_map]
  refine ⟨hreg, fun v => ?_⟩
  by_contra hlt
  have hd_le1 : G.degree v ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd_le1 with hd0 | hd1
  · rcases Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v with ⟨w, hw⟩
    rcases hconn v w with ⟨p⟩
    cases p with
    | nil => exact absurd rfl hw.symm
    | @cons _ u _ hadj _ =>
      have hpos : 0 < G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr hadj⟩
      omega
  · have hcard1 : (G.neighborFinset v).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hd1]
    rcases Finset.card_eq_one.mp hcard1 with ⟨u, hu_eq⟩
    have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp (by rw [hu_eq]; simp)
    have hdu : (G.neighborFinset u).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, ← hreg v u, hd1]
    have hv_in_u : v ∈ G.neighborFinset u :=
      (SimpleGraph.mem_neighborFinset G u v).mpr (G.symm.symm _ _ huv)
    have hu_nb : G.neighborFinset u = {v} := by
      rcases Finset.card_eq_one.mp hdu with ⟨a, ha⟩
      have hva : v = a := Finset.mem_singleton.mp (ha ▸ hv_in_u)
      subst hva; exact ha
    -- Pick a 3rd vertex `w ∉ {v, u}`.
    have hne_pair : ({v, u} : Finset V) ≠ Finset.univ := by
      intro h
      have hc : ({v, u} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [h, Finset.card_univ] at hc
      omega
    have hex_w : ∃ w : V, w ≠ v ∧ w ≠ u := by
      by_contra hall
      push Not at hall
      apply hne_pair
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr (hall x hxv)
    rcases hex_w with ⟨w, hwv, hwu⟩
    rcases hconn v w with ⟨p⟩
    have hstay : ∀ {a b : V} (q : G.Walk a b), (a = v ∨ a = u) → (b = v ∨ b = u) := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a' c b' hadj _ ih =>
        rintro (ha | ha)
        · rw [ha] at hadj
          have hc : c ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v c).mpr hadj
          rw [hu_eq, Finset.mem_singleton] at hc
          exact ih (Or.inr hc)
        · rw [ha] at hadj
          have hc : c ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u c).mpr hadj
          rw [hu_nb, Finset.mem_singleton] at hc
          exact ih (Or.inl hc)
    rcases hstay p (Or.inl rfl) with rfl | rfl
    · exact hwv rfl
    · exact hwu rfl

end

theorem main : H1 → H2 →
    OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1.H2 := by
  classical
  intro h1 h2 V _ _ G h3 hnp hconn hvt
  have ⟨hreg, hge2⟩ := vt_regular_and_deg_ge_two G h3 hconn hvt
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases hne with ⟨v0⟩
  by_cases hd2 : G.degree v0 = 2
  · exact hamiltonian_of_dirac_or_deg_two G h3 hconn (Or.inr fun v => by rw [hreg v v0, hd2])
  · by_cases hdirac : Fintype.card V ≤ 2 * G.degree v0
    · exact hamiltonian_of_dirac_or_deg_two G h3 hconn (Or.inl fun v => by rw [hreg v v0]; exact hdirac)
    · have hdeg_cond : ∀ v : V, 3 ≤ (G.neighborSet v).ncard ∧
          2 * (G.neighborSet v).ncard < Fintype.card V := by
        intro v
        have hnc : (G.neighborSet v).ncard = G.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Set.ncard_eq_toFinset_card']
          congr 1
        have hdv : G.degree v = G.degree v0 := hreg v v0
        have h2v := hge2 v0
        omega
      have h8 : 8 ≤ Fintype.card V := by
        have hdv0 := hge2 v0
        have h3d : 3 ≤ G.degree v0 := by omega
        have h7 : 7 ≤ Fintype.card V := by omega
        have hne7 : Fintype.card V ≠ 7 := fun h => hnp (h ▸ (by decide : Nat.Prime 7))
        omega
      by_cases hev : Fintype.card V % 2 = 0
      · exact h1 V G h8 hnp hev hconn hvt hdeg_cond
      · have hodd : Fintype.card V % 2 = 1 := by omega
        exact h2 V G (by omega) hnp hodd hconn hvt hdeg_cond

end OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R2
