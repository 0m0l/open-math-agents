import OMAStatements.S_opg_forcing_a_2_regular_minor
import Mathlib
/- Density splitting follows Csóka, Lo, Norin, Wu and Yepremyan, The extremal function for disconnected minors, Theorems 1 and 7. arXiv:1509.01185. The Erdős–Gallai long-cycle proof is adapted from the merged R1.H1 proofs by @gertjanvdgoot and @dasante78. -/

namespace OMA.S_opg_forcing_a_2_regular_minor

namespace LongCycles

open SimpleGraph Finset

section

variable {V : Type} {G : SimpleGraph V}

def IsListPath (G : SimpleGraph V) (a : V) (L : List V) (b : V) : Prop :=
  L.IsChain G.Adj ∧ L.head? = some a ∧ L.getLast? = some b

theorem IsListPath.eq_cons {a b : V} {L : List V} (h : IsListPath G a L b) : L = a :: L.tail := by
  obtain ⟨-, h2, -⟩ := h
  cases L with
  | nil => simp at h2
  | cons y L => simp at h2; simp [h2]

theorem IsListPath.length_pos {a b : V} {L : List V} (h : IsListPath G a L b) : 1 ≤ L.length := by
  rw [h.eq_cons]; simp

theorem IsListPath.cons {a b c : V} {L : List V} (hab : G.Adj a b) (h : IsListPath G b L c) :
    IsListPath G a (a :: L) c := by
  obtain ⟨c1, hd, hl⟩ := h
  refine ⟨List.isChain_cons.2 ⟨?_, c1⟩, rfl, ?_⟩
  · intro y hy; rw [hd] at hy; cases hy; exact hab
  · rw [List.getLast?_cons, hl]; rfl

theorem IsListPath.append {a b c : V} {L M : List V} (h1 : IsListPath G a L b)
    (h2 : IsListPath G b M c) : IsListPath G a (L ++ M.tail) c := by
  have hM := h2.eq_cons
  have hL := h1.eq_cons
  obtain ⟨c1, hd1, l1⟩ := h1
  obtain ⟨c2, hd2, l2⟩ := h2
  rw [hM] at c2 l2
  rw [List.isChain_cons] at c2
  refine ⟨?_, ?_, ?_⟩
  · rw [List.isChain_append]
    refine ⟨c1, c2.2, ?_⟩
    intro x hx y hy
    rw [l1] at hx; cases hx; exact c2.1 y hy
  · rw [hL]; simp
  · rw [List.getLast?_cons] at l2
    rw [List.getLast?_append]
    rcases h : M.tail.getLast? with _ | z
    · rw [h] at l2; simp at l2; simp [l1, l2]
    · rw [h] at l2; simp at l2; simp [l2]

theorem IsListPath.reverse {a b : V} {L : List V} (h : IsListPath G a L b) :
    IsListPath G b L.reverse a := by
  obtain ⟨c1, hd, hl⟩ := h
  refine ⟨?_, by rw [List.head?_reverse, hl], by rw [List.getLast?_reverse, hd]⟩
  rw [List.isChain_reverse]
  exact c1.imp (fun _ _ h => h.symm)

theorem not_mem_edges_of_isPath {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hadj p' =>
    intro hmem
    rw [Walk.edges_cons, List.mem_cons] at hmem
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rcases hmem with h | h
    · rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · subst h2
        have hp' : p'.IsPath := hp.of_cons
        have : p'.length = 0 := by
          rcases p' with _ | ⟨h'', p''⟩
          · rfl
          · exfalso
            have := hp'.support_nodup
            simp at this
        simp [this] at hlen
      · subst h1
        exact hadj.ne rfl
    · exact hnd.1 (Walk.fst_mem_support_of_mem_edges p' h)

theorem exists_isCycle_of_isListPath {a b : V} {c : List V} (hc : IsListPath G a c b) (hba : G.Adj
    b a) (hnd : c.Nodup)
    (h3 : 3 ≤ c.length) : ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length = c.length := by
  have hne : c ≠ [] := by
    rintro rfl
    simp at h3
  obtain ⟨hch, hhd, hlt⟩ := hc
  set W := Walk.ofSupport c hne hch
  have hW : W.support = c := Walk.support_ofSupport hne hch
  have hWl : W.length = c.length - 1 := Walk.length_ofSupport hne hch
  have hpath : W.IsPath := Walk.IsPath.mk' (by rw [hW]; exact hnd)
  have hadj : G.Adj (c.head hne) (c.getLast hne) := by
    have e1 : c.head hne = a := by
      rw [List.head?_eq_some_head hne] at hhd; exact Option.some.inj hhd
    have e2 : c.getLast hne = b := by
      rw [List.getLast?_eq_some_getLast hne] at hlt; exact Option.some.inj hlt
    rw [e1, e2]; exact hba.symm
  refine ⟨c.head hne, Walk.cons hadj W.reverse, ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨hpath.reverse, ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse]
    exact not_mem_edges_of_isPath W hpath (by omega)
  · rw [Walk.length_cons, Walk.length_reverse, hWl]
    omega

end

theorem IsListPath.reroute {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {a u v : V}
    {L : List V} (h : IsListPath G a L u)
    (hd : L.length ≤ L.countP (G.Adj u ·) + L.tail.countP (G.Adj v ·)) :
    ∃ w M, IsListPath G a M w ∧ M.Perm L ∧ G.Adj w v := by
  induction L generalizing a with
  | nil => exact absurd h.length_pos (by simp)
  | cons a' T ih =>
  obtain ⟨hc, ha, hu⟩ := h
  obtain rfl : a' = a := Option.some.inj ha
  rcases T with _ | ⟨b, T⟩
  · obtain rfl : a' = u := Option.some.inj hu
    simp at hd
  obtain ⟨hab, hc'⟩ := List.isChain_cons_cons.1 hc
  have hT : IsListPath G b (b :: T) u := ⟨hc', rfl, by simpa using hu⟩
  by_cases h2 : G.Adj u a' ∧ G.Adj v b
  · exact ⟨b, a' :: (b :: T).reverse, hT.reverse.cons h2.1.symm,
      (List.reverse_perm _).cons a', h2.2.symm⟩

  have hd' : (b :: T).length ≤ (b :: T).countP (G.Adj u ·) + T.countP (G.Adj v ·) := by
    rw [List.tail_cons, List.countP_cons (p := fun x => decide (G.Adj u x)),
      List.countP_cons (p := fun x => decide (G.Adj v x)), List.length_cons] at hd
    have h1 : (if decide (G.Adj u a') = true then 1 else 0) +
        (if decide (G.Adj v b) = true then 1 else 0) ≤ 1 := by
      by_cases p : G.Adj u a' <;> by_cases q : G.Adj v b
      · exact absurd ⟨p, q⟩ h2
      all_goals simp [p, q]
    omega
  obtain ⟨w, M, hM, hp, hw⟩ := ih hT hd'
  exact ⟨w, a' :: M, hM.cons hab, hp.cons a', hw⟩

theorem exists_isListPath_perm_of_degree {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    {a u v b : V} {A B : List V} (hA : IsListPath G a A u) (hB : IsListPath G v B b)
    (hdeg : G.Adj u v ∨ A.length + B.length <
      (A ++ B).countP (G.Adj u ·) + (A ++ B).countP (G.Adj v ·)) :
    ∃ L, IsListPath G a L b ∧ L.Perm (A ++ B) := by
  rcases hdeg with h | hdeg
  · exact ⟨A ++ B, by simpa using hA.append (hB.cons h), List.Perm.refl _⟩
  have tail (L : List V) (p : V → Bool) : L.countP p ≤ L.tail.countP p + 1 := by
    cases L with
    | nil => simp
    | cons x L => simp only [List.tail_cons, List.countP_cons]; split <;> omega
  rw [List.countP_append, List.countP_append] at hdeg
  by_cases hAd : A.length < A.countP (G.Adj u ·) + A.countP (G.Adj v ·)
  ·
    obtain ⟨w, M, hM, hp, hw⟩ := hA.reroute (v := v) (by have := tail A (G.Adj v ·); omega)
    exact ⟨M ++ B, by simpa using hM.append (hB.cons hw), hp.append_right B⟩

  have hBr := hB.reverse
  obtain ⟨w, M, hM, hp, hw⟩ := hBr.reroute (v := u) (by
    have := tail B.reverse (G.Adj u ·)
    simp only [List.length_reverse, List.countP_reverse] at this ⊢
    omega)
  refine ⟨A ++ M.reverse, by simpa using hA.append (hM.reverse.cons hw.symm), ?_⟩
  exact ((List.reverse_perm M).trans (hp.trans (List.reverse_perm B))).append_left A

theorem forall_exists_isListPath_perm {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    {a w : V} {L : List V} (hL : IsListPath G a L w) (hc : G.Adj a w)
    (hdeg : ∀ u, (∃ H, IsListPath G u H w ∧ H.Perm L) → L.length < 2 * L.countP (G.Adj u ·)) :
    ∀ x ∈ L.dropLast, ∃ H, IsListPath G x H w ∧ H.Perm L := by
  have ha := hdeg a ⟨L, hL, List.Perm.refl _⟩

  have key (A : List V) : ∀ q T, L = A ++ q :: T →
      (G.Adj a q ∨ ∃ H, IsListPath G q H w ∧ H.Perm L) →
      ∀ x ∈ A, ∃ H, IsListPath G x H w ∧ H.Perm L := by
    induction A using List.reverseRecOn with
    | nil => simp
    | append_singleton A p ih =>
    intro q T hs hq
    obtain ⟨hcL, hhd, hlt⟩ := hL
    rw [hs] at hcL hhd hlt
    obtain ⟨hc1, hc2, -⟩ := List.isChain_append.1 hcL
    have h1 : IsListPath G a (A ++ [p]) p := ⟨hc1, by simpa using hhd, by simp⟩
    have h2 : IsListPath G q (q :: T) w := ⟨hc2, rfl, by simpa using hlt⟩
    have hperm : ((A ++ [p]).reverse ++ q :: T).Perm L :=
      hs ▸ (List.reverse_perm _).append_right _
    obtain ⟨H, hH, hp⟩ := exists_isListPath_perm_of_degree h1.reverse h2 (by
      rcases hq with hq | hq
      · exact Or.inl hq
      · right
        have := hdeg q hq
        rw [hperm.countP_eq, hperm.countP_eq, List.length_reverse]
        have hl : L.length = (A ++ [p]).length + (q :: T).length := by rw [hs, List.length_append]
        omega)
    have hRp : ∃ H, IsListPath G p H w ∧ H.Perm L := ⟨H, hH, hp.trans hperm⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ih p (q :: T) (by simp [hs]) (Or.inr hRp) x hx
    · rwa [List.mem_singleton.1 hx]
  exact key L.dropLast w [] (List.dropLast_append_getLast? w hL.2.2).symm (Or.inl hc)

theorem exists_isCycle_of_induce {V : Type} (G : SimpleGraph V) (S : Set V) {k : ℕ}
    (h : ∃ (u : S) (c : (G.induce S).Walk u u), c.IsCycle ∧ k ≤ c.length) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ k ≤ c.length := by
  obtain ⟨u, c, hc, hk⟩ := h
  refine ⟨_, c.map (Embedding.induce (G := G) S).toHom, ?_, ?_⟩
  · exact (Walk.isCycle_map_iff_of_injective (Embedding.induce (G := G) S).injective).2 hc
  · rw [Walk.length_map]; exact hk

theorem card_edgeFinset_inter_sym2_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    [Fintype (G.induce (s : Set V)).edgeSet] :
    #(G.edgeFinset ∩ s.sym2) ≤ #(G.induce (s : Set V)).edgeFinset := by
  let f : Sym2 (s : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  rw [← Finset.card_map f]
  apply Finset.card_le_card
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    rw [Finset.mem_inter, mem_edgeFinset, mem_edgeSet, Finset.mem_sym2_iff] at he
    obtain ⟨hxy, hs⟩ := he
    have hx : x ∈ (s : Set V) := hs x (Sym2.mem_mk_left x y)
    have hy : y ∈ (s : Set V) := hs y (Sym2.mem_mk_right x y)
    rw [Finset.mem_map]
    refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, ?_⟩
    · rw [mem_edgeFinset, mem_edgeSet]; exact hxy
    · rfl

def ErdosGallaiAt (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    Fintype.card V = n → 3 ≤ k → (k - 1) * (n - 1) < 2 * #G.edgeFinset →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ k ≤ c.length

theorem exists_isCycle_of_subset {n : ℕ} (ih : ∀ m < n, ErdosGallaiAt m) {V : Type} [Fintype V]
    [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (s : Finset V) (hs : #s < n)
    (he : (k - 1) * (#s - 1) < 2 * #(G.edgeFinset ∩ s.sym2)) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ k ≤ c.length := by
  classical
  apply exists_isCycle_of_induce G (s : Set V)
  apply ih #s hs (s : Set V) (G.induce (s : Set V)) k (Fintype.card_coe s) hk
  have := card_edgeFinset_inter_sym2_le G s
  omega

theorem exists_isCycle_of_delete {n : ℕ} (ih : ∀ m < n, ErdosGallaiAt m) {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hn : Fintype.card V = n) (he : (k - 1) * (n - 1) < 2 * #G.edgeFinset) (T : Finset V)
    (hT : T.Nonempty) (hTn : #T < n)
    (hTe : 2 * #(G.edgeFinset.filter fun e => ∃ v ∈ T, v ∈ e) ≤ (k - 1) * #T) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ k ≤ c.length := by
  have hsub : G.edgeFinset ⊆
      (G.edgeFinset ∩ (univ \ T).sym2) ∪ G.edgeFinset.filter fun e => ∃ v ∈ T, v ∈ e := by
    intro e he'
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_sym2_iff, Finset.mem_filter]
    by_cases h : ∃ v ∈ T, v ∈ e
    · exact Or.inr ⟨he', h⟩
    · simp only [not_exists, not_and] at h
      exact Or.inl ⟨he', fun a ha => Finset.mem_sdiff.2 ⟨Finset.mem_univ a, fun hT => h a hT ha⟩⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hs : #(univ \ T) = n - #T := by rw [Finset.card_univ_sdiff, hn]
  have hT1 := hT.card_pos
  apply exists_isCycle_of_subset ih G hk (univ \ T) (by omega)
  rw [hs]
  have h5 : (k - 1) * (n - 1) = (k - 1) * (n - #T - 1) + (k - 1) * #T := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

theorem two_mul_card_edgeFinset_le {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * #G.edgeFinset ≤ Fintype.card V * (Fintype.card V - 1) := by
  have h := G.card_edgeFinset_le_card_choose_two
  rw [Nat.choose_two_right] at h
  have := Nat.mul_div_le (Fintype.card V * (Fintype.card V - 1)) 2
  omega

theorem exists_isCycle_or_closed {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hdeg : ∀ v, k ≤ 2 * G.degree v) :
    (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ k ≤ c.length) ∨
      ∃ S : Finset V, ∃ b ∈ S, 2 ≤ #S ∧ #S < k ∧ ∀ u ∈ S, u ≠ b → ∀ w, G.Adj u w → w ∈ S := by
  classical

  let P (n : ℕ) : Prop := ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧ L.length = n
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hP1 : P 1 := ⟨[v₀], List.nodup_singleton _, List.isChain_singleton _, rfl⟩
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  set ℓ := Nat.findGreatest P (Fintype.card V)
  have hℓ : ∀ L : List V, L.Nodup → L.IsChain G.Adj → L.length ≤ ℓ := fun L h1 h2 =>
    Nat.le_findGreatest h1.length_le_card ⟨L, h1, h2, rfl⟩

  have F1 (a : V) (T : List V) (hn : (a :: T).Nodup) (hc : (a :: T).IsChain G.Adj)
      (hl : (a :: T).length = ℓ) (w : V) (hw : G.Adj a w) : w ∈ T := by
    by_contra hwT
    have hwL : w ∉ a :: T := by
      rw [List.mem_cons, not_or]
      exact ⟨fun e => G.irrefl (e ▸ hw), hwT⟩
    have := hℓ (w :: a :: T) (List.nodup_cons.2 ⟨hwL, hn⟩) (List.isChain_cons_cons.2 ⟨hw.symm, hc⟩)
    simp only [List.length_cons] at this hl
    omega

  let Q (r : ℕ) : Prop := ∃ (a : V) (M : List V) (w : V) (N : List V),
    (a :: (M ++ w :: N)).Nodup ∧ (a :: (M ++ w :: N)).IsChain G.Adj ∧
      (a :: (M ++ w :: N)).length = ℓ ∧ G.Adj a w ∧ M.length = r
  have hQb (r : ℕ) (h : Q r) : r ≤ Fintype.card V := by
    obtain ⟨a, M, w, N, hn, -, -, -, rfl⟩ := h
    have := hn.length_le_card
    simp only [List.length_cons, List.length_append] at this
    omega
  obtain ⟨L₀, hL₀n, hL₀c, hL₀l⟩ : P ℓ := Nat.findGreatest_spec hn1 hP1
  have hℓ1 : 1 ≤ ℓ := Nat.le_findGreatest hn1 hP1
  obtain ⟨a, T, rfl⟩ := List.exists_cons_of_ne_nil (l := L₀) (by rintro rfl; simp at hL₀l; omega)
  have hdeg2 : 1 < #(G.neighborFinset a) := by
    rw [card_neighborFinset_eq_degree]
    have := hdeg a
    omega
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.1 (by omega : 0 < #(G.neighborFinset a))
  have hw₀T := F1 a T hL₀n hL₀c hL₀l w₀ ((mem_neighborFinset _ _ _).1 hw₀)
  obtain ⟨t, T', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hw₀T)
  obtain ⟨w', hw', hne⟩ := Finset.exists_mem_ne hdeg2 t
  have hw'T : w' ∈ T' := by
    have := F1 a (t :: T') hL₀n hL₀c hL₀l w' ((mem_neighborFinset _ _ _).1 hw')
    rw [List.mem_cons] at this
    exact this.resolve_left hne
  obtain ⟨M', N', hT'⟩ := List.append_of_mem hw'T
  subst hT'
  have hQ0 : Q (M'.length + 1) :=
    ⟨a, t :: M', w', N', hL₀n, hL₀c, hL₀l, (mem_neighborFinset _ _ _).1 hw', rfl⟩
  set m := Nat.findGreatest Q (Fintype.card V)
  have hm1 : M'.length + 1 ≤ m := Nat.le_findGreatest (hQb _ hQ0) hQ0
  have hmax (r : ℕ) (h : Q r) : r ≤ m := Nat.le_findGreatest (hQb r h) h
  clear hL₀n hL₀c hL₀l hw₀T hw'T hw' hw₀ hne
  obtain ⟨a, M, w, N, hn, hc, hl, haw, hM⟩ : Q m := Nat.findGreatest_spec (hQb _ hQ0) hQ0
  set L₁ := a :: (M ++ [w])
  have hsplit : a :: (M ++ w :: N) = L₁ ++ N := by simp [L₁]
  rw [hsplit] at hn hc hl
  have hn₁ : L₁.Nodup := hn.of_append_left
  have hc₁ : L₁.IsChain G.Adj := (List.isChain_append.1 hc).1
  have hlen₁ : L₁.length = m + 2 := by simp [L₁, hM]
  have hlast : L₁.getLast? = some w := by
    rw [List.getLast?_cons, List.getLast?_append]; simp
  by_cases hkm : k ≤ m + 2
  ·
    left
    obtain ⟨u, c, hcy, hcl⟩ := exists_isCycle_of_isListPath ⟨hc₁, rfl, hlast⟩ haw.symm hn₁
      (by omega)
    exact ⟨u, c, hcy, by omega⟩
  right

  have hN (u : V) (H : List V) (hH : IsListPath G u H w) (hp : H.Perm L₁) (v : V)
      (huv : G.Adj u v) : v ∈ L₁ := by
    have hnew : (H ++ N).Nodup := (hp.append_right N).nodup_iff.2 hn
    have hcnew : (H ++ N).IsChain G.Adj := by
      obtain ⟨-, hcN, hlink⟩ := List.isChain_append.1 hc
      refine List.isChain_append.2 ⟨hH.1, hcN, fun x hx y hy => hlink x ?_ y hy⟩
      rw [hlast]
      rwa [hH.2.2] at hx
    have hlnew : (H ++ N).length = ℓ := by
      rw [List.length_append, hp.length_eq, ← List.length_append, hl]
    have hH' := hH.eq_cons
    rw [hH', List.cons_append] at hnew hcnew hlnew
    rcases List.mem_append.1 (F1 u _ hnew hcnew hlnew v huv) with hv | hv
    · exact hp.subset (hH' ▸ List.mem_cons_of_mem u hv)
    · exfalso
      obtain ⟨N₁, N₂, rfl⟩ := List.append_of_mem hv
      have hq : Q (H.tail.length + N₁.length) :=
        ⟨u, H.tail ++ N₁, v, N₂, by simpa using hnew, by simpa using hcnew,
          by simpa using hlnew, huv, by simp⟩
      have h1 := hmax _ hq
      have h2 : H.tail.length = m + 1 := by rw [List.length_tail, hp.length_eq, hlen₁]; rfl
      omega
  have hcount (u : V) (hu : ∀ v, G.Adj u v → v ∈ L₁) : L₁.countP (G.Adj u ·) = G.degree u := by
    rw [← card_neighborFinset_eq_degree, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hn₁.filter _)]
    congr 1
    ext v
    simp only [List.toFinset_filter, mem_filter, List.mem_toFinset, decide_eq_true_eq,
      mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨hu v h, h⟩⟩
  have hU := forall_exists_isListPath_perm ⟨hc₁, rfl, hlast⟩ haw fun u ⟨H, hH, hp⟩ => by
    rw [hcount u (hN u H hH hp), hlen₁]
    have := hdeg u
    omega
  refine ⟨L₁.toFinset, w, List.mem_toFinset.2 (List.mem_cons_of_mem a
    (List.mem_append_right M (List.mem_singleton_self w))), ?_, ?_, fun u hu huw v huv => ?_⟩
  · rw [List.toFinset_card_of_nodup hn₁, hlen₁]; omega
  · rw [List.toFinset_card_of_nodup hn₁, hlen₁]; omega
  · have hu' : u ∈ L₁.dropLast := by
      rw [List.mem_toFinset, show L₁ = (a :: M) ++ [w] from rfl] at hu
      rw [show L₁ = (a :: M) ++ [w] from rfl, List.dropLast_concat]
      rcases List.mem_append.1 hu with hu | hu
      · exact hu
      · exact absurd (List.mem_singleton.1 hu) huw
    obtain ⟨H, hH, hp⟩ := hU u hu'
    exact List.mem_toFinset.2 (hN _ H hH hp v huv)

theorem erdosGallaiAt (n : ℕ) : ErdosGallaiAt n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G _ k hn hk he
  have hkn : k ≤ n := by
    have h := two_mul_card_edgeFinset_le G
    rw [hn] at h
    have h' : (k - 1) * (n - 1) < n * (n - 1) := lt_of_lt_of_le he h
    have := Nat.lt_of_mul_lt_mul_right h'
    omega
  by_cases hA : ∃ v, 2 * G.degree v ≤ k - 1
  ·
    obtain ⟨v, hv⟩ := hA
    refine exists_isCycle_of_delete ih G hk hn he {v} (singleton_nonempty v)
      (by rw [card_singleton]; omega) ?_
    rw [card_singleton, mul_one, ← card_incidenceFinset_eq_degree] at *
    refine le_trans (Nat.mul_le_mul_left 2 (card_le_card fun e he' => ?_)) hv
    obtain ⟨he₁, w, hw, hwe⟩ := mem_filter.1 he'
    rw [mem_singleton] at hw
    subst hw
    rw [mem_incidenceFinset]
    exact ⟨by rwa [mem_edgeFinset] at he₁, hwe⟩
  push Not at hA
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain h | ⟨S, b, hb, hS2, hSk, hcl⟩ :=
    exists_isCycle_or_closed G hk fun v => by have := hA v; omega
  · exact h

  have hbS : #(S.erase b) = #S - 1 := card_erase_of_mem hb
  refine exists_isCycle_of_delete ih G hk hn he (S.erase b) (by rw [← card_pos]; omega)
    (by omega) ?_
  have hsub : (G.edgeFinset.filter fun e => ∃ v ∈ S.erase b, v ∈ e) ⊆ G.edgeFinset ∩ S.sym2 := by
    intro e he'
    obtain ⟨he', v, hv, hve⟩ := mem_filter.1 he'
    refine mem_inter.2 ⟨he', mem_sym2_iff.2 ?_⟩
    induction e using Sym2.ind with
    | h x y =>
    have hxy : G.Adj x y := by rwa [mem_edgeFinset, mem_edgeSet] at he'
    obtain ⟨hvb, hvS⟩ := mem_erase.1 hv
    intro a ha
    rcases Sym2.mem_iff.1 hve with rfl | rfl <;> rcases Sym2.mem_iff.1 ha with rfl | rfl
    · exact hvS
    · exact hcl _ hvS hvb _ hxy
    · exact hcl _ hvS hvb _ hxy.symm
    · exact hvS
  have h1 := card_edgeFinset_inter_sym2_le G S
  have h2 := two_mul_card_edgeFinset_le (G.induce (S : Set V))
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at h2
  have h3 := card_le_card hsub
  have h4 := Nat.mul_le_mul_right (#S - 1) (show #S ≤ k - 1 by omega)
  rw [hbS]
  omega

theorem exists_isCycle_le_length_of_lt_card_edgeFinset {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 3 ≤ k)
    (he : (k - 1) * (Fintype.card V - 1) < 2 * G.edgeFinset.card) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ k ≤ w.length := by
  classical
  exact erdosGallaiAt (Fintype.card V) V G k rfl hk he

end LongCycles

namespace TwoRegularMinor

open SimpleGraph Finset Matrix

open scoped Matrix

section

noncomputable def edgeEnergy {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) : ℝ :=
  (x ⬝ᵥ ((G.adjMatrix ℝ) *ᵥ x)) / 2

theorem edgeEnergy_add {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V → ℝ) :
    edgeEnergy G (x + y) = edgeEnergy G x + y ⬝ᵥ ((G.adjMatrix ℝ) *ᵥ x) + edgeEnergy G y := by
  have h := dotProduct_transpose_mulVec (G.adjMatrix ℝ) x y
  simp only [SimpleGraph.transpose_adjMatrix] at h
  simp only [edgeEnergy, mulVec_add, add_dotProduct, dotProduct_add]
  linarith

theorem edgeEnergy_add_single_add_single {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) (i j : V) (hij : ¬ G.Adj i j) (u v : ℝ) :
    edgeEnergy G (x + (Pi.single i u + Pi.single j v)) = edgeEnergy G x +
      u * ((G.adjMatrix ℝ) *ᵥ x) i + v * ((G.adjMatrix ℝ) *ᵥ x) j := by
  have row (l k : V) (a : ℝ) : ((G.adjMatrix ℝ) *ᵥ Pi.single k a) l = G.adjMatrix ℝ l k * a :=
    dotProduct_single _ _ _
  have hzero : edgeEnergy G (Pi.single i u + Pi.single j v) = 0 := by
    have hji : ¬ G.Adj j i := fun h => hij h.symm
    simp only [edgeEnergy, mulVec_add, add_dotProduct, single_dotProduct, Pi.add_apply, row]
    simp [SimpleGraph.adjMatrix_apply, hij, hji]
  rw [edgeEnergy_add, hzero, add_dotProduct, single_dotProduct, single_dotProduct]
  ring

end

section

theorem exists_common_nonneg_direction (a b c d : ℝ) : ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧
    0 ≤ a * u + b * v ∧ 0 ≤ c * u + d * v := by
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    by_cases hc : 0 ≤ c
    · exact ⟨1, 0, by simp, by simp, by simpa using hc⟩
    · exact ⟨-1, 0, by simp, by simp, by simpa using (le_of_not_ge hc)⟩
  · by_cases h : 0 ≤ c * b - d * a
    · refine ⟨b, -a, ?_, by linarith only [show a * b + b * (-a) = 0 by ring], by linarith⟩
      by_contra! hh
      exact hab ⟨neg_eq_zero.mp hh.2, hh.1⟩
    · refine ⟨-b, a, ?_, by linarith only [show a * (-b) + b * a = 0 by ring], by linarith⟩
      by_contra! hh
      exact hab ⟨hh.2, neg_eq_zero.mp hh.1⟩

theorem sq_div_le_of_one_le {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (s + 1 / 2) ^ 2 / (s + t + 1) ≤ s := by
  apply (div_le_iff₀ (by linarith : 0 < s + t + 1)).mpr
  linarith [mul_le_mul hs ht (by linarith) (by linarith)]

theorem exists_time_to_boundary {x u : ℝ} (hx : 0 < x) (hx' : x < 1) (hu : u ≠ 0) :
    ∃ T : ℝ, 0 < T ∧ (x + T * u = 0 ∨ x + T * u = 1) ∧
      ∀ z ∈ Set.Icc 0 T, 0 ≤ x + z * u ∧ x + z * u ≤ 1 := by
  rcases lt_or_gt_of_ne hu with h | h
  · refine ⟨-x / u, div_pos_of_neg_of_neg (by linarith) h, Or.inl ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hu]; ring
    · intro z hz
      have low := mul_le_mul_of_nonpos_right hz.2 h.le
      have upp := mul_nonpos_of_nonneg_of_nonpos hz.1 h.le
      rw [div_mul_cancel₀ _ hu] at low
      constructor <;> linarith
  · refine ⟨(1 - x) / u, div_pos (by linarith) h, Or.inr ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hu]; ring
    · intro z hz
      have upp := mul_le_mul_of_nonneg_right hz.2 h.le
      have low := mul_nonneg hz.1 h.le
      rw [div_mul_cancel₀ _ hu] at upp
      constructor <;> linarith

end

section

variable {V : Type} [Fintype V] [DecidableEq V]

def mass (x : V → ℝ) := ∑ i, x i

def oneSub (x : V → ℝ) := fun i => 1 - x i

def InUnitBox (x : V → ℝ) := ∀ i, x i ∈ Set.Icc (0 : ℝ) 1

noncomputable def fractionalSupport (x : V → ℝ) : Finset V := by
  classical exact univ.filter fun i => 0 < x i ∧ x i < 1

omit [DecidableEq V] in

@[simp] theorem mem_fractionalSupport {x : V → ℝ}
    {i : V} : i ∈ fractionalSupport x ↔ 0 < x i ∧ x i < 1 := by
  classical simp [fractionalSupport]

omit [DecidableEq V] in

theorem fractionalSupport_oneSub (x : V → ℝ) :
    fractionalSupport (oneSub x) = fractionalSupport x := by
  ext i
  simp only [mem_fractionalSupport, oneSub]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

def pairMove (x : V → ℝ) (i j : V) (u v : ℝ) := x + (Pi.single i u + Pi.single j v)

theorem mass_pairMove (x : V → ℝ) (i j : V) (u v : ℝ) :
    mass (pairMove x i j u v) = mass x + u + v := by
  simp [pairMove, mass, Pi.single_apply, Finset.sum_add_distrib, add_assoc]

theorem dotProduct_pairMove (a x : V → ℝ) (i j : V) (u v : ℝ) :
    a ⬝ᵥ pairMove x i j u v = a ⬝ᵥ x + a i * u + a j * v := by
  simp [pairMove, dotProduct_add, dotProduct_single, add_assoc]

omit [Fintype V] in

theorem oneSub_pairMove (x : V → ℝ) (i j : V) (u v : ℝ) :
    oneSub (pairMove x i j u v) = pairMove (oneSub x) i j (-u) (-v) := by
  ext k
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [pairMove, oneSub, *,
      sub_eq_add_neg] <;> ring

omit [Fintype V] [DecidableEq V] in

theorem inUnitBox_oneSub {x : V → ℝ} (hx : InUnitBox x) : InUnitBox (oneSub x) := by
  intro i
  obtain ⟨h, h'⟩ := hx i
  change 0 ≤ 1 - x i ∧ 1 - x i ≤ 1
  constructor <;> linarith

theorem exists_pair_time {x y u v : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hn : u ≠ 0 ∨ v ≠
    0) :
    ∃ T : ℝ, 0 < T ∧ (x + T * u = 0 ∨ x + T * u = 1 ∨ y + T * v = 0 ∨ y + T * v = 1) ∧
      ∀ z ∈ Set.Icc 0 T, x + z * u ∈ Set.Icc (0 : ℝ) 1 ∧ y + z * v ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hu : u = 0
  · subst u
    obtain ⟨T, hT, he, hb⟩ := exists_time_to_boundary hy.1 hy.2 (hn.resolve_left (by simp))
    exact ⟨T, hT, Or.inr (Or.inr he),
        fun z hz => ⟨by simpa using And.intro hx.1.le hx.2.le, hb z hz⟩⟩
  obtain ⟨U, hU, eu, bu⟩ := exists_time_to_boundary hx.1 hx.2 hu
  by_cases hv : v = 0
  · subst v
    exact ⟨U, hU, eu.imp_right Or.inl, fun z hz =>
        ⟨bu z hz, by simpa using And.intro hy.1.le hy.2.le⟩⟩
  obtain ⟨W, hW, ew, bw⟩ := exists_time_to_boundary hy.1 hy.2 hv
  rcases le_total U W with h | h
  · exact ⟨U, hU, eu.imp_right Or.inl, fun z hz => ⟨bu z hz, bw z ⟨hz.1, hz.2.trans h⟩⟩⟩
  · exact ⟨W, hW, Or.inr (Or.inr ew), fun z hz => ⟨bu z ⟨hz.1, hz.2.trans h⟩, bw z hz⟩⟩

theorem exists_pivot_time {x : V → ℝ} (hx : InUnitBox x) {i j : V} (hne : i ≠ j)
    (hi : i ∈ fractionalSupport x) (hj : j ∈ fractionalSupport x) {u v : ℝ} (hn : u ≠ 0 ∨ v ≠ 0) :
    ∃ T : ℝ, 0 < T ∧
      (fractionalSupport (pairMove x i j (T * u) (T * v))).card < (fractionalSupport x).card ∧
      ∀ z ∈ Set.Icc 0 T, InUnitBox (pairMove x i j (z * u) (z * v)) := by
  obtain ⟨T, hT, he, hb⟩ := exists_pair_time (mem_fractionalSupport.mp hi)
      (mem_fractionalSupport.mp hj) hn
  have ei (z : ℝ) : pairMove x i j (z * u) (z * v) i = x i + z * u := by simp [pairMove, hne.symm]
  have ej (z : ℝ) : pairMove x i j (z * u) (z * v) j = x j + z * v := by simp [pairMove, hne]
  have ek (z : ℝ) (k : V) (hik : i ≠ k) (hjk : j ≠ k) :
      pairMove x i j (z * u) (z * v) k = x k := by simp [pairMove, hik, hjk]
  refine ⟨T, hT, Finset.card_lt_card ?_, ?_⟩
  · apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro k hk
      by_cases hik : i = k
      · exact hik ▸ hi
      by_cases hjk : j = k
      · exact hjk ▸ hj
      simpa [mem_fractionalSupport, ek T k hik hjk] using hk
    · intro h
      have hi' := mem_fractionalSupport.mp (h.symm ▸ hi)
      have hj' := mem_fractionalSupport.mp (h.symm ▸ hj)
      rw [ei] at hi'
      rw [ej] at hj'
      rcases he with h|h|h|h <;> linarith
  · intro z hz k
    by_cases hik : i = k
    · subst k; rw [ei]; exact (hb z hz).1
    by_cases hjk : j = k
    · subst k; rw [ej]; exact (hb z hz).2
    rw [ek z k hik hjk]
    exact hx k

theorem exists_pivot_stable {P : (V → ℝ) → Prop} {Q : V → V → Prop} {x : V → ℝ}
    (hx : InUnitBox x) (hP : P x)
    (step : ∀ y, InUnitBox y → P y → ∀ i ∈ fractionalSupport y, ∀ j ∈ fractionalSupport y,
      i ≠ j → Q i j → ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ T : ℝ, 0 ≤ T →
        (∀ z ∈ Set.Icc 0 T, InUnitBox (pairMove y i j (z * u) (z * v))) →
          P (pairMove y i j (T * u) (T * v))) :
    ∃ y, InUnitBox y ∧ P y ∧ (∀ i ∉ fractionalSupport x, y i = x i) ∧
      ∀ i ∈ fractionalSupport y, ∀ j ∈ fractionalSupport y, i ≠ j → ¬ Q i j := by
  classical
  let R := fun y : V → ℝ => InUnitBox y ∧ P y ∧ ∀ i ∉ fractionalSupport x, y i = x i
  obtain ⟨y, hy, hm⟩ := exists_minimalFor_of_wellFoundedLT R
    (fun y => (fractionalSupport y).card) ⟨x, hx, hP, fun _ _ => rfl⟩
  refine ⟨y, hy.1, hy.2.1, hy.2.2, fun i hi j hj hij hq => ?_⟩
  obtain ⟨u, v, hn, hstep⟩ := step y hy.1 hy.2.1 i hi j hj hij hq
  obtain ⟨T, hT, hlt, hb⟩ := exists_pivot_time hy.1 hij hi hj hn
  have hfrac {k : V} (hk : k ∈ fractionalSupport y) : k ∈ fractionalSupport x := by
    by_contra h
    rw [mem_fractionalSupport, hy.2.2 k h] at hk
    exact h (mem_fractionalSupport.mpr hk)
  have hR : R (pairMove y i j (T * u) (T * v)) := by
    refine ⟨hb T ⟨hT.le, le_rfl⟩, hstep T hT.le hb, fun k hk => ?_⟩
    have hik : i ≠ k := fun e => hk (e ▸ hfrac hi)
    have hjk : j ≠ k := fun e => hk (e ▸ hfrac hj)
    simp [pairMove, hik, hjk, hy.2.2 k hk]
  exact hlt.not_ge (hm hR hlt.le)

omit [DecidableEq V] in

theorem edgeEnergy_le (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} (hx : InUnitBox x) :
    edgeEnergy G x ≤ (mass x) ^ 2 / 2 := by
  unfold edgeEnergy
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [pow_two, mass, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hx i).1
  rw [G.adjMatrix_mulVec_apply]
  exact Finset.sum_le_univ_sum_of_nonneg (fun j => (hx j).1)

omit [DecidableEq V] in

theorem edgeEnergy_add_sq_le (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx : InUnitBox x) {S : Finset V} (hS : ∀ k ∈ S, ∀ l ∈ S, ¬ G.Adj k l) :
    2 * edgeEnergy G x + (∑ k ∈ S, x k) ^ 2 ≤ mass x ^ 2 := by
  classical

  have key (k l : V) : G.adjMatrix ℝ k l * (x k * x l) ≤
      x k * x l - (if k ∈ S then x k else 0) * (if l ∈ S then x l else 0) := by
    have h0 := mul_nonneg (hx k).1 (hx l).1
    by_cases hk : k ∈ S <;> by_cases hl : l ∈ S
    · simp [hk, hl, SimpleGraph.adjMatrix_apply, hS k hk l hl]
    all_goals
      simp only [hk, hl, ↓reduceIte, zero_mul, mul_zero, sub_zero, SimpleGraph.adjMatrix_apply]
      split <;> linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => key k l
  have e1 : 2 * edgeEnergy G x = ∑ k, ∑ l, G.adjMatrix ℝ k l * (x k * x l) := by
    rw [edgeEnergy, mul_div_cancel₀ _ two_ne_zero]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have e2 : ∑ k, ∑ l, (x k * x l - (if k ∈ S then x k else 0) * (if l ∈ S then x l else 0)) =
      mass x ^ 2 - (∑ k ∈ S, x k) ^ 2 := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mass, sq,
      Finset.sum_ite_mem, Finset.univ_inter]
  linarith

noncomputable def balancedScore (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℝ) (x : V → ℝ) :=
  edgeEnergy G x - (s + 1 / 2) * mass x

theorem balancedScore_pairMove (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℝ) (x : V → ℝ)
    {i j : V} (hn : ¬ G.Adj i j) (u v : ℝ) :
    balancedScore G s (pairMove x i j u v) = balancedScore G s x +
      (((G.adjMatrix ℝ) *ᵥ x) i - (s + 1 / 2)) * u + (((G.adjMatrix ℝ) *ᵥ x) j - (s + 1 /
          2)) * v := by
  unfold balancedScore
  rw [mass_pairMove]
  unfold pairMove
  rw [edgeEnergy_add_single_add_single G x i j hn]
  ring

def IsGood (G : SimpleGraph V) [DecidableRel G.Adj] (s t : ℝ) (x : V → ℝ) : Prop :=
  s + 1 < mass x ∧ -(s + 1 / 2) ^ 2 / (s + t + 1) < balancedScore G s x

theorem isGood_pairMove (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {x : V → ℝ} (hg : IsGood G s t x) {i j : V} (hn : ¬ G.Adj i j) {u v T : ℝ}
    (hT : 0 ≤ T) (hb : ∀ z ∈ Set.Icc 0 T, InUnitBox (pairMove x i j (z * u) (z * v)))
    (hdir : 0 ≤ (((G.adjMatrix ℝ) *ᵥ x) i - (s + 1 / 2)) * u + (((G.adjMatrix ℝ) *ᵥ x) j - (s +
        1 / 2)) * v) :
    IsGood G s t (pairMove x i j (T * u) (T * v)) := by
  have hf (z : ℝ) (hz : z ∈ Set.Icc 0 T) :
      -(s + 1 / 2) ^ 2 / (s + t + 1) < balancedScore G s (pairMove x i j (z * u) (z * v)) := by
    rw [balancedScore_pairMove G s x hn]
    linarith only [hg.2, mul_nonneg hz.1 hdir]
  have hK := sq_div_le_of_one_le hs ht
  have hx : InUnitBox x := by
    have := hb 0 ⟨le_rfl, hT⟩
    rwa [zero_mul, zero_mul, pairMove, Pi.single_zero, Pi.single_zero, add_zero, add_zero] at this
  have hby := hb T ⟨hT, le_rfl⟩
  refine ⟨?_, hf T ⟨hT, le_rfl⟩⟩

  have hS : ∀ k ∈ ({i, j} : Finset V), ∀ l ∈ ({i, j} : Finset V), ¬ G.Adj k l := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro k (rfl | rfl) l (rfl | rfl)
    exacts [G.irrefl, hn, fun h => hn h.symm, G.irrefl]
  have hp : ∑ k ∈ ({i, j} : Finset V), x k < mass x - 1 := by
    have h1 := edgeEnergy_add_sq_le G hx hS
    have h2 := hg.2
    rw [balancedScore, neg_div] at h2
    by_contra! hc
    have h3 := pow_le_pow_left₀ (by linarith [hg.1]) hc 2
    have h4 := mul_pos (show 0 < 2 * s - 1 by linarith) (show 0 < mass x - 1 by linarith [hg.1])
    linarith only [h1, h2, hK, h3, h4]

  have hrest : mass x - ∑ k ∈ ({i, j} : Finset V), x k ≤
      mass (pairMove x i j (T * u) (T * v)) := by
    rw [mass, mass, ← Finset.sum_add_sum_compl {i, j} x,
      ← Finset.sum_add_sum_compl {i, j} (pairMove x i j (T * u) (T * v))]
    have e : ∑ k ∈ ({i, j} : Finset V)ᶜ, pairMove x i j (T * u) (T * v) k =
        ∑ k ∈ ({i, j} : Finset V)ᶜ, x k := Finset.sum_congr rfl fun k hk => by
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp only [pairMove, Pi.add_apply, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2,
        add_zero]
    have := Finset.sum_nonneg fun k (_ : k ∈ ({i, j} : Finset V)) => (hby k).1
    linarith only [this, e]

  have hE := edgeEnergy_le G hby
  have h5 := hf T ⟨hT, le_rfl⟩
  rw [balancedScore, neg_div] at h5
  by_contra! hc
  have h6 := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ mass (pairMove x i j (T * u) (T * v)) - 1 by linarith only [hp, hrest])
    (show mass (pairMove x i j (T * u) (T * v)) - 2 * s ≤ 0 by linarith only [hc, hs])
  linarith only [hE, h5, hK, h6]

omit [DecidableEq V] in

theorem edgeEnergy_const (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    edgeEnergy G (fun _ => a) = a ^ 2 * G.edgeFinset.card := by
  have h : ∑ i, (G.degree i : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp only [edgeEnergy, dotProduct, SimpleGraph.adjMatrix_mulVec_apply, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  simp_rw [show ∀ z : ℝ, a * (z * a) = a ^ 2 * z by intro; ring]
  rw [← Finset.mul_sum, h]
  ring

def IsDense {W : Type*} (G : SimpleGraph W) (s : ℝ) : Prop :=
  s * ((Nat.card W : ℝ) - 1) < Nat.card G.edgeSet

theorem isDense_iff {W : Type*} [Fintype W] (G : SimpleGraph W) [Fintype G.edgeSet] (s : ℝ) :
    IsDense G s ↔ s * ((Fintype.card W : ℝ) - 1) < G.edgeFinset.card := by
  rw [IsDense, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet]

theorem IsDense.mono {W : Type*} [Finite W] [Nonempty W] {G : SimpleGraph W} {s s' : ℝ}
    (h : s ≤ s') (hd : IsDense G s') : IsDense G s := by
  have hn : (1 : ℝ) ≤ Nat.card W := by exact_mod_cast (Nat.card_pos : 0 < Nat.card W)
  unfold IsDense at hd ⊢
  linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hn)]

theorem IsDense.of_iso {W W' : Type*} {G : SimpleGraph W} {G' : SimpleGraph W'} {s : ℝ}
    (e : G ≃g G') (hd : IsDense G s) : IsDense G' s := by
  unfold IsDense at hd ⊢
  rwa [← Nat.card_congr e.toEquiv, ← Nat.card_congr e.mapEdgeSet]

theorem isDense_of_two_mul_le_average {W : Type*} [Fintype W] [Nonempty W] (G : SimpleGraph W)
    [Fintype G.edgeSet] {s : ℝ} (hs : 0 < s)
    (h : 2 * s ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card W) : IsDense G s := by
  rw [isDense_iff]
  have hn : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have h' := (le_div_iff₀ hn).mp h
  linarith

omit [DecidableEq V] in

theorem two_mul_lt_card_of_isDense [Nonempty V] (G : SimpleGraph V) {d : ℝ}
    (hd : IsDense G d) : 2 * d < Fintype.card V := by
  classical
  rw [isDense_iff] at hd
  set n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos
  have hR : 2 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ) * (n - 1) := by
    have h : ((2 * G.edgeFinset.card : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (LongCycles.two_mul_card_edgeFinset_le G)
    push_cast [Nat.cast_sub hn] at h
    exact h
  rcases eq_or_lt_of_le hn with h | h
  ·
    have h0 : ((n : ℝ) - 1) = 0 := by rw [← h]; simp
    rw [h0] at hd hR
    linarith
  · have hnp : (0 : ℝ) < n - 1 := by
      have : (1 : ℝ) < n := by exact_mod_cast h
      linarith
    exact lt_of_mul_lt_mul_right (show 2 * d * ((n : ℝ) - 1) < (n : ℝ) * (n - 1) by linarith)
      hnp.le

omit [DecidableEq V] in

theorem isGood_const [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hd : IsDense G (s + t + 1)) :
    IsGood G s t (fun _ => (s + 1 / 2) / (s + t + 1)) := by
  have hn := two_mul_lt_card_of_isDense G hd
  rw [isDense_iff] at hd
  have hD : 0 < s + t + 1 := by linarith
  have ha : 0 < (s + 1 / 2) / (s + t + 1) := div_pos (by linarith) hD
  have hmul := mul_lt_mul_of_pos_left hn ha
  have hcancel := div_mul_cancel₀ (s + 1 / 2) hD.ne'
  constructor
  · simp only [mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith only [hmul, hcancel, hs]
  · rw [balancedScore, edgeEnergy_const]
    simp only [mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

    have h := mul_lt_mul_of_pos_left hd (sq_pos_of_pos ha)
    have e : -(s + 1 / 2) ^ 2 / (s + t + 1) =
        ((s + 1 / 2) / (s + t + 1)) ^ 2 * ((s + t + 1) * ((Fintype.card V : ℝ) - 1)) -
          (s + 1 / 2) * ((s + 1 / 2) / (s + t + 1)) * Fintype.card V := by
      linear_combination (-((s + 1 / 2) / (s + t + 1) * ((Fintype.card V : ℝ) - 1))) * hcancel
    rw [e]
    linarith only [h]

omit [DecidableEq V] in

theorem exists_fractional_clique [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hd : IsDense G (s + t + 1)) :
    ∃ x : V → ℝ, InUnitBox x ∧ IsGood G s t x ∧ IsGood G t s (oneSub x) ∧
      ∀ i ∈ fractionalSupport x, ∀ j ∈ fractionalSupport x, i ≠ j → G.Adj i j := by
  classical
  have hD : 0 < s + t + 1 := by linarith
  let a := (s + 1 / 2) / (s + t + 1)
  have hbox : InUnitBox (fun _ : V => a) := fun _ =>
    ⟨div_nonneg (by linarith) hD.le, (div_le_one hD).mpr (by linarith)⟩
  have hseed : IsGood G t s (oneSub fun _ : V => a) := by
    have e : oneSub (fun _ : V => a) = (fun _ => (t + 1 / 2) / (t + s + 1)) := by
      ext; dsimp [oneSub, a]
      rw [add_comm t s, eq_div_iff hD.ne', sub_mul, one_mul, div_mul_cancel₀ _ hD.ne']; ring
    rw [e]
    exact isGood_const G ht hs (by rwa [add_comm t s])
  obtain ⟨x, hx, ⟨hg, hg'⟩, -, hcl⟩ :=
    exists_pivot_stable (P := fun y => IsGood G s t y ∧ IsGood G t s (oneSub y))
      (Q := fun i j => ¬ G.Adj i j) hbox ⟨isGood_const G hs ht hd, hseed⟩ (by
    intro y _ ⟨g1, g2⟩ i _ j _ _ hn
    let c := fun (s : ℝ) (y : V → ℝ) k => ((G.adjMatrix ℝ) *ᵥ y) k - (s + 1 / 2)
    obtain ⟨u, v, hnz, d1, d2⟩ := exists_common_nonneg_direction (c s y i) (c s y j)
      (-c t (oneSub y) i) (-c t (oneSub y) j)
    refine ⟨u, v, hnz, fun T hT hb => ⟨isGood_pairMove G hs ht g1 hn hT hb d1, ?_⟩⟩
    have fbe (z : ℝ) : pairMove (oneSub y) i j (z * (-u)) (z * (-v)) =
        oneSub (pairMove y i j (z * u) (z * v)) := by
      rw [oneSub_pairMove]; simp
    rw [← fbe T]
    apply isGood_pairMove G ht hs g2 hn hT
    · intro z hz; rw [fbe]; exact inUnitBox_oneSub (hb z hz)
    · dsimp [c] at d2
      linarith only [d2])
  exact ⟨x, hx, hg, hg', fun i hi j hj hij => not_not.mp (hcl i hi j hj hij)⟩

def finsetIndicator (A : Finset V) (i : V) : ℝ := if i ∈ A then 1 else 0

theorem mass_finsetIndicator (A : Finset V) : mass (finsetIndicator A) = A.card := by
  simp [mass, finsetIndicator]

theorem edgeEnergy_finsetIndicator (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    edgeEnergy G (finsetIndicator A) = ((G.induce (A : Set V)).edgeFinset.card : ℝ) := by
  have hdot (f : V → ℝ) : finsetIndicator A ⬝ᵥ f = ∑ i : (A : Set V), f i := by
    simp only [dotProduct, finsetIndicator, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
      Finset.univ_inter]
    exact (Finset.sum_coe_sort A f).symm
  have row (i : (A : Set V)) : ((G.adjMatrix ℝ) *ᵥ finsetIndicator A) i =
      (((G.induce (A : Set V)).adjMatrix ℝ) *ᵥ fun _ => (1 : ℝ)) i := by
    rw [show ((G.adjMatrix ℝ) *ᵥ finsetIndicator A) i = finsetIndicator A ⬝ᵥ (G.adjMatrix ℝ i)
      from dotProduct_comm .., hdot]
    simp only [Matrix.mulVec, dotProduct, mul_one, SimpleGraph.adjMatrix_apply,
      SimpleGraph.induce_adj]
  have h := edgeEnergy_const (G.induce (A : Set V)) 1
  rw [one_pow, one_mul] at h
  rw [← h, edgeEnergy, edgeEnergy, hdot]
  simp_rw [row]
  simp [dotProduct]

omit [DecidableEq V] in

theorem edgeEnergy_of_clique (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j) {z : V → ℝ} (hz : ∀ i ∉ C, z i = 0) :
    edgeEnergy G z = ((mass z) ^ 2 - ∑ i, (z i) ^ 2) / 2 := by
  classical
  have hrow (i : V) : z i * ((G.adjMatrix ℝ) *ᵥ z) i = z i * (mass z - z i) := by
    by_cases hi : i ∈ C
    · congr 1
      have e (j : V) : G.adjMatrix ℝ i j * z j = z j - if i = j then z j else 0 := by
        by_cases hj : j ∈ C
        · by_cases h : i = j
          · subst j; simp
          · simp [h, SimpleGraph.adjMatrix_apply, hc i hi j hj h]
        · by_cases h : i = j
          · subst j; simp
          · simp [h, hz j hj]
      simp only [Matrix.mulVec, dotProduct, e, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, mass]
    · simp [hz i hi]
  simp only [edgeEnergy, dotProduct, hrow, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    mass, pow_two]

theorem isDense_induce_iff (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (s : ℝ) :
    IsDense (G.induce (A : Set V)) s ↔
      s * ((A.card : ℝ) - 1) < edgeEnergy G (finsetIndicator A) := by
  rw [isDense_iff, edgeEnergy_finsetIndicator]
  simp

omit [Fintype V] [DecidableEq V] in

theorem isDense_of_clique [Finite V] (G : SimpleGraph V) {K : Finset V} {t : ℝ}
    (ht : 1 ≤ t) (hk : 2 * t < K.card) (hcl : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G.Adj i j) :
    K.Nonempty ∧ IsDense (G.induce (K : Set V)) t := by
  classical
  have := Fintype.ofFinite V
  have h : (1 : ℝ) < K.card := by linarith
  refine ⟨Finset.card_pos.mp (by exact_mod_cast (show (0 : ℝ) < K.card by linarith)), ?_⟩
  have he := edgeEnergy_of_clique G hcl (z := finsetIndicator K)
    (fun i hi => by simp [finsetIndicator, hi])
  have hsq : ∑ i, finsetIndicator K i ^ 2 = K.card := by simp [finsetIndicator]
  rw [isDense_induce_iff, he, hsq, mass_finsetIndicator]
  linarith only [mul_lt_mul_of_pos_right hk (sub_pos.mpr h)]

def IsZeroOne (w : V → ℝ) := ∀ i, w i = 0 ∨ w i = 1

def AtMostOneFractional (w : V → ℝ) := ∀ i ∈ fractionalSupport w, ∀ j ∈ fractionalSupport w, i = j

omit [DecidableEq V] in

theorem eq_zero_or_eq_one_of_not_mem_fractionalSupport {w : V → ℝ} (hw : InUnitBox w) (i : V)
    (hi : i ∉ fractionalSupport w) : w i = 0 ∨ w i = 1 := by
  have := hw i
  simp only [mem_fractionalSupport] at hi
  rcases eq_or_lt_of_le this.1 with e|h
  · exact Or.inl e.symm
  · exact Or.inr (this.2.antisymm (le_of_not_gt (fun h' => hi ⟨h, h'⟩)))

omit [DecidableEq V] in

theorem exists_atMostOneFractional_dotProduct_le (a b x : V → ℝ) (hx : InUnitBox x) :
    ∃ y, InUnitBox y ∧ AtMostOneFractional y ∧ (∀ i ∉ fractionalSupport x, y i = x i) ∧
      a ⬝ᵥ x ≤ a ⬝ᵥ y ∧ b ⬝ᵥ x ≤ b ⬝ᵥ y := by
  classical
  obtain ⟨y, hy, ⟨ha, hb⟩, hag, hfr⟩ :=
    exists_pivot_stable (P := fun y => a ⬝ᵥ x ≤ a ⬝ᵥ y ∧ b ⬝ᵥ x ≤ b ⬝ᵥ y)
      (Q := fun _ _ => True) hx ⟨le_rfl, le_rfl⟩ fun y _ hP i _ j _ _ _ => by
        obtain ⟨u, v, hv, da, db⟩ := exists_common_nonneg_direction (a i) (a j) (b i) (b j)
        refine ⟨u, v, hv, fun T hT _ => ⟨?_, ?_⟩⟩ <;> rw [dotProduct_pairMove]
        · linarith only [hP.1, mul_nonneg hT da]
        · linarith only [hP.2, mul_nonneg hT db]
  exact ⟨y, hy, fun i hi j hj => by_contra fun h => hfr i hi j hj h trivial, hag, ha, hb⟩

def adjustAt (w : V → ℝ) (i : V) (d : ℝ) := w + Pi.single i d

theorem isZeroOne_adjustAt {w : V → ℝ} (hw : InUnitBox w) (ha : AtMostOneFractional w) {i : V}
    (hi : i ∈ fractionalSupport w) {d : ℝ} (h : w i + d = 0 ∨ w i + d = 1) :
    IsZeroOne (adjustAt w i d) := by
  intro j
  by_cases e : i = j
  · subst j; simpa [adjustAt] using h
  · simpa [adjustAt, e] using eq_zero_or_eq_one_of_not_mem_fractionalSupport hw j (fun hj => e
      (ha i hi j hj))

omit [Fintype V] [DecidableEq V] in

theorem isZeroOne_oneSub {w : V → ℝ} (hw : IsZeroOne w) : IsZeroOne (oneSub w) := by
  intro i
  rcases hw i with h|h <;> simp [oneSub, h]

noncomputable def onesSet (w : V → ℝ) : Finset V := by classical exact univ.filter fun i => w i = 1

omit [DecidableEq V] in

@[simp] theorem mem_onesSet {w : V → ℝ} {i : V} : i ∈ onesSet w ↔ w i = 1 := by classical simp
    [onesSet]

omit [DecidableEq V] in

theorem disjoint_onesSet_oneSub (y : V → ℝ) : Disjoint (onesSet y) (onesSet (oneSub y)) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  have h := mem_onesSet.mp hi
  have e := mem_onesSet.mp hj
  simp [oneSub, h] at e

theorem eq_finsetIndicator_onesSet {w : V → ℝ} (hw : IsZeroOne w) :
    w = finsetIndicator (onesSet w) := by
  ext i; rcases hw i with h|h <;> simp [finsetIndicator, h]

omit [DecidableEq V] in

theorem mass_eq_card_onesSet {w : V → ℝ} (hw : IsZeroOne w) : mass w = (onesSet w).card := by
  classical
  calc mass w = mass (finsetIndicator (onesSet w)) := congrArg mass (eq_finsetIndicator_onesSet hw)
       _ = _ := mass_finsetIndicator _

noncomputable def roundingScore (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℝ) (y : V → ℝ) :=
  edgeEnergy G y + (∑ i, y i ^ 2) / 2 - (s + 1 / 2) * mass y + s

noncomputable def roundingWeight (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℝ) (x : V → ℝ)
    (i : V) : ℝ :=
  ((G.adjMatrix ℝ) *ᵥ x) i + x i - (s + 1 / 2)

omit [DecidableEq V] in

theorem roundingScore_of_isZeroOne (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℝ) {y : V → ℝ}
    (iy : IsZeroOne y) : roundingScore G s y = edgeEnergy G y - s * (mass y - 1) := by
  have hsq : ∑ i, y i ^ 2 = mass y :=
    Finset.sum_congr rfl fun i _ => by rcases iy i with h|h <;> simp [h]
  rw [roundingScore, hsq]
  ring

omit [DecidableEq V] in

theorem roundingScore_eq_add (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hcl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j) (s : ℝ) {x y : V → ℝ}
    (hy : ∀ i ∉ C, y i = x i) :
    roundingScore G s y = roundingScore G s x + roundingWeight G s x ⬝ᵥ (y - x) +
      (mass y - mass x) ^ 2 / 2 := by
  obtain ⟨z, rfl⟩ : ∃ z, y = x + z := ⟨y - x, by abel⟩
  have hz : ∀ i ∉ C, z i = 0 := fun i hi => by simpa using hy i hi
  have hE := edgeEnergy_of_clique G hcl hz
  have hm : mass (x + z) = mass x + mass z := by simp [mass, Finset.sum_add_distrib]
  have hsq : ∑ i, (x + z) i ^ 2 = ∑ i, x i ^ 2 + 2 * (x ⬝ᵥ z) + ∑ i, z i ^ 2 := by
    simp only [Pi.add_apply, dotProduct, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  have hw : roundingWeight G s x ⬝ᵥ z =
      z ⬝ᵥ ((G.adjMatrix ℝ) *ᵥ x) + x ⬝ᵥ z - (s + 1 / 2) * mass z := by
    simp only [roundingWeight, dotProduct, mass, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [add_sub_cancel_left, hw, hm]
  unfold roundingScore
  rw [hm, hsq, edgeEnergy_add, hE]
  ring

omit [DecidableEq V] in

theorem lt_roundingScore (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℝ} {x : V → ℝ}
    (hg : IsGood G s t x) :
    s - (s + 1 / 2) ^ 2 / (s + t + 1) + (∑ i, x i ^ 2) / 2 < roundingScore G s x := by
  have h := hg.2
  rw [balancedScore, neg_div] at h
  unfold roundingScore
  linarith

omit [DecidableEq V] in

theorem roundingScore_pos (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℝ} (hs : 1 ≤ s)
    (ht : 1 ≤ t) {x : V → ℝ} (hg : IsGood G s t x) : 0 < roundingScore G s x := by
  have e : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith [lt_roundingScore G hg, sq_div_le_of_one_le hs ht]

omit [DecidableEq V] in

theorem roundingWeight_le (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℝ) {x : V → ℝ}
    (hx : InUnitBox x) (i : V) : roundingWeight G s x i ≤ mass x - (s + 1 / 2) := by
  classical
  have hup : ((G.adjMatrix ℝ) *ᵥ x) i ≤ mass x - x i := by
    have e : mass x - x i = ∑ j, (x j - if i = j then x j else 0) := by
      simp [mass, Finset.sum_sub_distrib]
    rw [e]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h : i = j
    · subst h; simp
    · simp only [h, ↓reduceIte, sub_zero, SimpleGraph.adjMatrix_apply]
      split <;> linarith [(hx j).1]
  unfold roundingWeight
  linarith

omit [DecidableEq V] in

theorem half_lt_roundingScore (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) {x : V → ℝ} (hg : IsGood G s t x) {C : Finset V}
    (hC : fractionalSupport x ⊆ C) (hx : InUnitBox x) (hq : ∑ i ∈ C, x i ≤ 2 * s + 1)
    (hv : C.card - ∑ i ∈ C, x i ≤ 2 * t + 1) : (mass x - 1) / 2 < roundingScore G s x := by
  set q := ∑ i ∈ C, x i
  have hF := lt_roundingScore G hg

  have hW : mass x - ∑ j, x j ^ 2 = ∑ j ∈ C, (x j - x j ^ 2) := by
    rw [mass, ← Finset.sum_sub_distrib]
    exact (Finset.sum_subset (Finset.subset_univ C) fun j _ hj => by
      rcases eq_zero_or_eq_one_of_not_mem_fractionalSupport hx j (fun h => hj (hC h)) with
        h | h <;> simp [h]).symm
  set a := (s + 1 / 2) / (s + t + 1)
  have ha : a * (s + t + 1) = s + 1 / 2 := div_mul_cancel₀ _ (by linarith)
  have hK' : (s + 1 / 2) ^ 2 / (s + t + 1) = a * (s + 1 / 2) := by
    rw [sq, mul_div_right_comm]
  have hsq : ∑ j ∈ C, (x j - x j ^ 2) ≤ (1 - a) ^ 2 * q + a ^ 2 * (C.card - q) := by
    have := Finset.sum_le_sum (s := C) fun j _ =>
      show x j - x j ^ 2 ≤ (1 - a) ^ 2 * x j + a ^ 2 * (1 - x j) by
        linarith [sq_nonneg (x j - a)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one] at this ⊢
    exact this
  have h1 := mul_le_mul_of_nonneg_left hq (sq_nonneg (1 - a))
  have h2 := mul_le_mul_of_nonneg_left hv (sq_nonneg a)
  have h3 : a ^ 2 * (s + t + 1) = a * (s + 1 / 2) := by rw [← ha]; ring
  rw [hK'] at hF
  linarith only [hF, hW, hsq, h1, h2, h3]

omit [DecidableEq V] in

theorem isDense_onesSet (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℝ} (hs : 1 ≤ s)
    {x : V → ℝ} (hg : IsGood G s t x) {C : Finset V}
    (hcl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j) {y : V → ℝ} (hy : ∀ i ∉ C, y i = x i)
    (iy : IsZeroOne y) (h : 0 < roundingScore G s x + roundingWeight G s x ⬝ᵥ (y - x)) :
    (onesSet y).Nonempty ∧ IsDense (G.induce (onesSet y : Set V)) s := by
  classical
  have e := roundingScore_eq_add G hcl s hy
  rw [roundingScore_of_isZeroOne G s iy] at e
  have hcard := mass_eq_card_onesSet iy
  have hsq := sq_nonneg (mass y - mass x)
  refine ⟨?_, ?_⟩
  ·
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hm0 : mass y = 0 := by rw [hcard, hne]; simp
    have hE0 := edgeEnergy_le G (x := y) (fun i => by rcases iy i with h|h <;> simp [h])
    rw [hm0] at hE0 e
    have hM := mul_self_lt_mul_self (by linarith) hg.1
    linarith only [e, hE0, h, hM, hs, sq_nonneg s]
  · rw [isDense_induce_iff, ← eq_finsetIndicator_onesSet iy, ← hcard]
    linarith only [e, h, hsq]

def HasDenseSplit (G : SimpleGraph V) (s t : ℝ) : Prop :=
    ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      IsDense (G.induce (A : Set V)) s ∧ IsDense (G.induce (B : Set V)) t

omit [Fintype V] [DecidableEq V] in

theorem HasDenseSplit.symm (G : SimpleGraph V) {s t : ℝ} (h : HasDenseSplit G s t) :
    HasDenseSplit G t s := by
  obtain ⟨A, B, ha, hb, hd, h1, h2⟩ := h
  exact ⟨B, A, hb, ha, hd.symm, h2, h1⟩

omit [DecidableEq V] in

theorem add_le_one_of_forall_isZeroOne {x u v : V → ℝ} (hx : InUnitBox x) (hu : ∀ i, |u i| ≤ 1)
    (hv : ∀ i, |v i| ≤ 1) {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (h : ∀ e, IsZeroOne e → (∀ i ∉ fractionalSupport x, e i = x i) →
      μ ≤ u ⬝ᵥ (x - e) ∨ ν ≤ v ⬝ᵥ (e - x)) : μ + ν ≤ 1 := by
  classical
  obtain ⟨y, hy, hay, hag, ha, hb⟩ := exists_atMostOneFractional_dotProduct_le u (-v) x hx
  have hux : u ⬝ᵥ (x - y) ≤ 0 := by rw [dotProduct_sub]; linarith
  have hvx : v ⬝ᵥ (y - x) ≤ 0 := by
    rw [dotProduct_sub]; simp only [neg_dotProduct] at hb; linarith
  by_cases hf : (fractionalSupport y).Nonempty
  ·
    obtain ⟨i, hi⟩ := hf
    have hθ := mem_fractionalSupport.mp hi
    have hoff (d : ℝ) : ∀ k ∉ fractionalSupport x, adjustAt y i d k = x k := by
      intro k hk
      have hik : i ≠ k := by
        rintro rfl
        rw [mem_fractionalSupport, hag i hk] at hi
        exact hk (mem_fractionalSupport.mpr hi)
      simp [adjustAt, hik, hag k hk]
    have key (d : ℝ) : u ⬝ᵥ (x - adjustAt y i d) = u ⬝ᵥ (x - y) - u i * d ∧
        v ⬝ᵥ (adjustAt y i d - x) = v ⬝ᵥ (y - x) + v i * d := by
      simp only [adjustAt, dotProduct_sub, dotProduct_add, dotProduct_single]
      constructor <;> ring
    have e0 := h _ (isZeroOne_adjustAt hy hay hi (d := -y i) (Or.inl (by ring))) (hoff _)
    have e1 := h _ (isZeroOne_adjustAt hy hay hi (d := 1 - y i) (Or.inr (by ring))) (hoff _)
    rw [(key _).1, (key _).2] at e0 e1
    obtain ⟨hu1, hu2⟩ := abs_le.mp (hu i)
    obtain ⟨hv1, hv2⟩ := abs_le.mp (hv i)
    have p0 : 0 ≤ y i := hθ.1.le
    have p1 : 0 ≤ 1 - y i := by linarith [hθ.2]
    rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1
    · linarith [mul_le_mul_of_nonneg_left (show μ ≤ u i * y i by linarith) p1,
        mul_le_mul_of_nonneg_left (show μ ≤ -(u i * (1 - y i)) by linarith) p0]
    · linarith [mul_le_mul_of_nonneg_right hu2 p0, mul_le_mul_of_nonneg_right hv2 p1]
    · linarith [mul_le_mul_of_nonneg_right hu1 p1, mul_le_mul_of_nonneg_right hv1 p0]
    · linarith [mul_le_mul_of_nonneg_left (show ν ≤ -(v i * y i) by linarith) p1,
        mul_le_mul_of_nonneg_left (show ν ≤ v i * (1 - y i) by linarith) p0]
  ·
    have iy : IsZeroOne y := fun i =>
      eq_zero_or_eq_one_of_not_mem_fractionalSupport hy i fun h => hf ⟨i, h⟩
    rcases h y iy hag with h | h <;> linarith

def HasNoDenseSubset (G : SimpleGraph V) (A : Finset V) (s : ℝ) : Prop :=
  ∀ B ⊆ A, B.Nonempty → ¬IsDense (G.induce (B : Set V)) s

omit [DecidableEq V] in

theorem roundingScore_le_of_hasNoDenseSubset (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℝ}
    (hs : 1 ≤ s) {x : V → ℝ} (hg : IsGood G s t x) {C : Finset V}
    (hcl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j) (hC : fractionalSupport x ⊆ C)
    (hx : InUnitBox x) {e : V → ℝ} (ie : IsZeroOne e)
    (he : ∀ i ∉ fractionalSupport x, e i = x i) (hfail : HasNoDenseSubset G (onesSet e) s) :
    roundingScore G s x ≤ ∑ i, max (roundingWeight G s x i) 0 * (x i - e i) := by
  classical
  set g := roundingWeight G s x

  set e' : V → ℝ := fun i => if i ∈ C ∧ g i < 0 then 0 else e i
  have ie' : IsZeroOne e' := fun i => by
    by_cases h : i ∈ C ∧ g i < 0
    · simp [e', h]
    · simpa [e', h] using ie i
  have he' : ∀ i ∉ C, e' i = x i := fun i hi => by
    simpa [e', hi] using he i fun h => hi (hC h)
  have hsub : onesSet e' ⊆ onesSet e := fun i hi => by
    rw [mem_onesSet] at hi ⊢
    by_cases h : i ∈ C ∧ g i < 0
    · simp [e', h] at hi
    · simpa [e', h] using hi
  have hle : roundingScore G s x + g ⬝ᵥ (e' - x) ≤ 0 := by
    by_contra hlt
    obtain ⟨hne, hd⟩ := isDense_onesSet G hs hg hcl he' ie' (lt_of_not_ge hlt)
    exact hfail _ hsub hne hd
  have hcoord (i : V) : g i * (x i - e' i) ≤ max (g i) 0 * (x i - e i) := by
    by_cases h : i ∈ C ∧ g i < 0
    · simp only [e', h, and_self, ↓reduceIte, sub_zero, max_eq_right h.2.le, zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg h.2.le (hx i).1
    · simp only [e', h, ↓reduceIte]
      by_cases hg0 : 0 ≤ g i
      · rw [max_eq_left hg0]
      · have hiC : i ∉ C := fun hi => h ⟨hi, lt_of_not_ge hg0⟩
        rw [he i fun hi => hiC (hC hi)]
        simp
  have e2 : g ⬝ᵥ (e' - x) = -∑ i, g i * (x i - e' i) := by
    simp only [dotProduct, Pi.sub_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith [Finset.sum_le_sum fun i (_ : i ∈ univ) => hcoord i]

omit [DecidableEq V] in

theorem exists_separating_weight (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) {x : V → ℝ} (hg : IsGood G s t x) {C : Finset V}
    (hcl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j) (hC : fractionalSupport x ⊆ C)
    (hx : InUnitBox x) :
    ∃ u : V → ℝ, ∃ μ : ℝ, (∀ i, |u i| ≤ 1) ∧ 0 < μ ∧
      (∀ e, IsZeroOne e → (∀ i ∉ fractionalSupport x, e i = x i) →
        HasNoDenseSubset G (onesSet e) s → μ ≤ u ⬝ᵥ (x - e)) ∧
      ((2 * s + 1 < ∑ i ∈ C, x i ∧ 1 < μ) ∨
        (∑ i ∈ C, x i ≤ 2 * s + 1 ∧ (C.card - ∑ i ∈ C, x i ≤ 2 * t + 1 → 1 / 2 < μ))) := by
  classical
  set q := ∑ i ∈ C, x i
  have hM := hg.1
  by_cases hq : 2 * s + 1 < q
  ·
    refine ⟨fun _ => 1, q - 2 * s, fun _ => by simp, by linarith, fun e ie he hfail => ?_,
      Or.inl ⟨hq, by linarith⟩⟩
    let K := C.filter fun i => e i = 1
    have hk : (K.card : ℝ) = ∑ i ∈ C, e i := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by rcases ie i with h|h <;> simp [h]
    have hK : (K.card : ℝ) ≤ 2 * s := by
      by_contra hlt
      have hsub : K ⊆ C := Finset.filter_subset _ _
      obtain ⟨hne, hd⟩ := isDense_of_clique G hs (lt_of_not_ge hlt)
        fun i hi j hj => hcl i (hsub hi) j (hsub hj)
      exact hfail K (fun i hi => mem_onesSet.mpr (Finset.mem_filter.mp hi).2) hne hd
    have e1 : (fun _ => (1 : ℝ)) ⬝ᵥ (x - e) = ∑ i ∈ C, (x i - e i) := by
      simp only [dotProduct, one_mul, Pi.sub_apply]
      exact (Finset.sum_subset (Finset.subset_univ C) fun i _ hi => by
        rw [he i fun h => hi (hC h), sub_self]).symm
    rw [e1, Finset.sum_sub_distrib, ← hk]
    linarith
  ·
    have hD : 0 < mass x - (s + 1 / 2) := by linarith
    have hpos := roundingScore_pos G hs ht hg
    refine ⟨fun i => max (roundingWeight G s x i) 0 / (mass x - (s + 1 / 2)),
      roundingScore G s x / (mass x - (s + 1 / 2)), fun i => ?_, div_pos hpos hD,
      fun e ie he hfail => ?_, Or.inr ⟨le_of_not_gt hq, fun hv => ?_⟩⟩
    · rw [abs_of_nonneg (div_nonneg (le_max_right _ _) hD.le), div_le_one hD]
      exact max_le (roundingWeight_le G s hx i) hD.le
    · have e1 : (fun i => max (roundingWeight G s x i) 0 / (mass x - (s + 1 / 2))) ⬝ᵥ (x - e) =
          (∑ i, max (roundingWeight G s x i) 0 * (x i - e i)) / (mass x - (s + 1 / 2)) := by
        simp only [dotProduct, Pi.sub_apply, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1]
      exact div_le_div_of_nonneg_right
        (roundingScore_le_of_hasNoDenseSubset G hs hg hcl hC hx ie he hfail) hD.le
    · rw [lt_div_iff₀ hD]
      linarith [half_lt_roundingScore G hs ht hg hC hx (le_of_not_gt hq) hv]

omit [Fintype V] [DecidableEq V] in

theorem hasDenseSplit_of_isDense [Finite V] [Nonempty V] (G : SimpleGraph V) (s t : ℝ)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hd : IsDense G (s + t + 1)) : HasDenseSplit G s t := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨x, hx, hg, hg', hcl⟩ := exists_fractional_clique G hs ht hd
  set C := fractionalSupport x
  by_contra hno
  have hsum : ∑ i ∈ C, oneSub x i = C.card - ∑ i ∈ C, x i := by
    simp [oneSub, Finset.sum_sub_distrib]
  obtain ⟨u, μ, hu, hμ, hmu, hcase⟩ := exists_separating_weight G hs ht hg hcl le_rfl hx
  obtain ⟨v, ν, hv, hν, hnu, hcase'⟩ := exists_separating_weight G ht hs hg' (C := C) hcl
    (fractionalSupport_oneSub x).le (inUnitBox_oneSub hx)
  rw [hsum, sub_sub_cancel] at hcase'

  have hle := add_le_one_of_forall_isZeroOne hx hu hv hμ hν fun e ie he => by
    by_cases hA : HasNoDenseSubset G (onesSet e) s
    · exact Or.inl (hmu e ie he hA)
    by_cases hB : HasNoDenseSubset G (onesSet (oneSub e)) t
    · right
      have := hnu (oneSub e) (isZeroOne_oneSub ie) (fun i hi => by
        rw [fractionalSupport_oneSub] at hi
        simp [oneSub, he i hi]) hB
      rwa [show oneSub x - oneSub e = e - x by ext; simp [oneSub]] at this
    simp only [HasNoDenseSubset, not_forall, not_not] at hA hB
    obtain ⟨A, hAs, hAn, hAd⟩ := hA
    obtain ⟨B, hBs, hBn, hBd⟩ := hB
    exact absurd ⟨A, B, hAn, hBn, (disjoint_onesSet_oneSub e).mono hAs hBs, hAd, hBd⟩ hno
  rcases hcase with ⟨-, h1⟩ | ⟨hq, h1⟩ <;> rcases hcase' with ⟨-, h2⟩ | ⟨hq', h2⟩
  · linarith
  · linarith
  · linarith
  · linarith [h1 (by linarith), h2 hq]

omit [Fintype V] [DecidableEq V] in

theorem exists_dense_family [Finite V] [Nonempty V] (G : SimpleGraph V) {ι : Type*}
    (I : Finset ι) (hI : I.Nonempty) (s : ι → ℝ) (hs : ∀ i ∈ I, 1 ≤ s i)
    (hd : IsDense G (∑ i ∈ I, (s i + 1) - 1)) :
    ∃ A : ι → Finset V, (∀ i ∈ I, (A i).Nonempty ∧ IsDense (G.induce (A i : Set V)) (s i)) ∧
      (I : Set ι).PairwiseDisjoint A := by
  classical
  induction I using Finset.induction_on generalizing V with
  | empty => exact absurd hI Finset.not_nonempty_empty
  | @insert i₀ I hi₀ ih =>
  have := Fintype.ofFinite V
  rw [Finset.sum_insert hi₀] at hd
  rcases I.eq_empty_or_nonempty with rfl | hI'
  ·
    refine ⟨fun _ => Finset.univ, fun i hi => ?_, by simp⟩
    rw [show i = i₀ by simpa using hi]
    refine ⟨Finset.univ_nonempty, ?_⟩
    rw [Finset.coe_univ]
    exact (by simpa using hd : IsDense G (s i₀)).of_iso (induceUnivIso G).symm

  set t := ∑ i ∈ I, (s i + 1) - 1
  have ht : 1 ≤ t := by
    obtain ⟨j, hj⟩ := hI'
    have h1 : s j + 1 ≤ ∑ i ∈ I, (s i + 1) :=
      Finset.single_le_sum (f := fun i => s i + 1)
        (fun i hi => by linarith [hs i (Finset.mem_insert_of_mem hi)]) hj
    linarith [hs j (Finset.mem_insert_of_mem hj)]
  obtain ⟨A₀, B, hA₀, hB, hAB, dA, dB⟩ := hasDenseSplit_of_isDense G (s i₀) t
    (hs i₀ (Finset.mem_insert_self _ _)) ht (by convert hd using 1; ring)
  have := hB.to_subtype
  obtain ⟨A', hA', dA'⟩ := ih (G.induce (B : Set V)) hI' (fun i hi => hs i
    (Finset.mem_insert_of_mem hi)) dB
  let emb : (B : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  set A : ι → Finset V := fun i => if i = i₀ then A₀ else (A' i).map emb
  have hA0 : A i₀ = A₀ := by simp [A]
  have hAi (i : ι) (hi : i ≠ i₀) : A i = (A' i).map emb := by simp [A, hi]
  refine ⟨A, fun i hi => ?_, ?_⟩
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [hA0]; exact ⟨hA₀, dA⟩
    rw [hAi i fun h => hi₀ (h ▸ hi), Finset.map_nonempty]
    refine ⟨(hA' i hi).1, (hA' i hi).2.of_iso ?_⟩

    exact
      { toFun := fun x => ⟨x.1.1, Finset.mem_map_of_mem emb x.2⟩
        invFun := fun y => ⟨⟨y.1, by
            obtain ⟨z, -, hz⟩ := Finset.mem_map.mp y.2; exact hz ▸ z.2⟩, by
            obtain ⟨z, hz, hz'⟩ := Finset.mem_map.mp y.2
            have : z = ⟨y.1, hz' ▸ z.2⟩ := Subtype.ext hz'
            exact this ▸ hz⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl
        map_rel_iff' := Iff.rfl }
  · intro i hi j hj hij
    have hi' := Finset.mem_insert.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_insert.mp (Finset.mem_coe.mp hj)
    have side (k : ι) (hk : k ∈ I) : Disjoint A₀ (A k) := by
      rw [hAi k fun h => hi₀ (h ▸ hk)]
      exact Finset.disjoint_left.mpr fun v hv hv' => by
        obtain ⟨z, -, rfl⟩ := Finset.mem_map.mp hv'
        exact Finset.disjoint_left.mp hAB hv z.2
    simp only [Function.onFun]
    rcases hi' with rfl | hi' <;> rcases hj' with rfl | hj'
    · exact absurd rfl hij
    · rw [hA0]; exact side j hj'
    · rw [hA0]; exact (side i hi').symm
    · rw [hAi i fun h => hi₀ (h ▸ hi'), hAi j fun h => hi₀ (h ▸ hj')]
      exact (Finset.disjoint_map emb).mpr
        (dA' (Finset.mem_coe.mpr hi') (Finset.mem_coe.mpr hj') hij)

end

theorem isMinor_of_isEmpty {V W : Type*} [IsEmpty W] (H : SimpleGraph W) (G : SimpleGraph V) :
    IsMinor H G :=
  ⟨fun _ => ∅, isEmptyElim, fun i => isEmptyElim i, isEmptyElim⟩

theorem isMinor_of_isCycle {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hr : H.IsRegularOfDegree 2) (hH : H.Connected) {V : Type*} (G : SimpleGraph V)
    {u : V} (c : G.Walk u u) (hcy : c.IsCycle) (hsize : Fintype.card W ≤ c.length) :
    IsMinor H G := by
  classical
  obtain ⟨b⟩ := hH.nonempty
  have hcycles : H.IsCycles := by
    intro i _
    rw [Set.ncard_eq_toFinset_card', ← H.neighborFinset_def, H.card_neighborFinset_eq_degree, hr]
  obtain ⟨p, hp, hverts⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk b) (v := b) (by rfl)
    (H.degree_pos_iff_nonempty.mp (show 0 < H.degree b by rw [hr]; decide))
  have hall (i : W) : i ∈ p.toSubgraph.verts := hverts ▸ ConnectedComponent.sound (hH i b)
  have hpos := hp.three_le_length
  have cover (i : W) : ∃ n < p.length, p.getVert n = i := by
    obtain ⟨n, e, h⟩ := Walk.mem_support_iff_exists_getVert.mp (p.mem_verts_toSubgraph.mp (hall i))
    rcases lt_or_eq_of_le h with h|rfl
    · exact ⟨n, h, e⟩
    · exact ⟨0, by omega, by simpa using e⟩
  have hlen : p.length = Fintype.card W :=
    (Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.2
      ⟨hp, fun i => List.count_eq_one_of_mem hp.support_nodup
        ((p.mem_support_iff.1 (p.mem_verts_toSubgraph.mp (hall i))).elim
          (fun h => by rw [h]; exact Walk.end_mem_tail_support hp.not_nil) id)⟩).length_eq
  let idx := fun n : ℕ => min n (p.length - 1)
  let lab := fun n : ℕ => p.getVert (idx n)
  let B := fun i : W => {z : V | ∃ n < c.length, lab n = i ∧ c.getVert n = z}
  have mem (n : ℕ) (hn : n < c.length) : c.getVert n ∈ B (lab n) := ⟨n, hn, rfl, rfl⟩
  have basic (n : ℕ) (hn : n < p.length) : lab n = p.getVert n := by
    dsimp [lab, idx]; rw [min_eq_left (by omega)]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨k, hk, hki⟩ := cover i
    let z := c.getVert k
    have start : z ∈ B i := ⟨k, by omega, (basic k hk).trans hki, rfl⟩
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨⟨z, start⟩, ?_⟩
    rintro ⟨v, n, hn, hi, rfl⟩
    have ei : idx n = k := hp.getVert_injOn' (show idx n ≤ p.length - 1 from min_le_right ..)
      (show k ≤ p.length - 1 by omega) (hi.trans hki.symm)
    have hkn : k ≤ n := ei ▸ min_le_left ..
    have inside (j : ℕ) (h1 : k ≤ j) (h2 : j ≤ n) : c.getVert j ∈ B i := by
      refine ⟨j, by omega, ?_, rfl⟩
      have e : idx j = k := by dsimp [idx] at ei ⊢; omega
      exact (congrArg p.getVert e).trans hki
    have path (j : ℕ) (h1 : k ≤ j) (h2 : j ≤ n) : (G.induce (B i)).Reachable
        ⟨z, start⟩ ⟨c.getVert j, inside j h1 h2⟩ := by
      induction j, h1 using Nat.le_induction with
      | base => exact Reachable.refl _
      | succ j h ih =>
        have edge : (G.induce (B i)).Adj ⟨c.getVert j, inside j h (by omega)⟩
            ⟨c.getVert (j + 1), inside _ (by omega) h2⟩ := c.adj_getVert_succ (by omega)
        exact (ih (by omega)).trans edge.reachable
    exact path n hkn le_rfl
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨m, hm, hmi, rfl⟩ ⟨n, hn, hnj, eq⟩
    have e : n = m := hcy.getVert_injOn' (show n ≤ c.length - 1 by omega)
      (show m ≤ c.length - 1 by omega) eq
    exact hij (hmi.symm.trans (e ▸ hnj))
  · intro i j hij
    obtain ⟨n, he, hn⟩ := p.toSubgraph_adj_iff.mp
      ((hp.adj_toSubgraph_iff_of_isCycles hcycles (hall i) j).mpr hij)
    have along : ∃ x ∈ B (p.getVert n), ∃ y ∈ B (p.getVert (n + 1)), G.Adj x y := by
      by_cases h : n + 1 < p.length
      · rw [← basic n hn, ← basic (n + 1) h]
        exact ⟨_, mem n (by omega), _, mem _ (by omega), c.adj_getVert_succ (by omega)⟩
      · have last : n + 1 = p.length := by omega
        have el : idx (c.length - 1) = n := by dsimp [idx]; omega
        rw [last, p.getVert_length]
        refine ⟨c.getVert (c.length - 1), ⟨_, by omega, congrArg p.getVert el, rfl⟩, c.getVert 0,
            ?_, ?_⟩
        · exact ⟨0, by omega, by simp [lab, idx], rfl⟩
        · simpa [Nat.sub_add_cancel (show 1 ≤ c.length by omega)] using
            c.adj_getVert_succ (i := c.length - 1) (by omega)
    obtain ⟨x, hx, y, hy, hxy⟩ := along
    rcases Sym2.eq_iff.mp he with ⟨ei, ej⟩|⟨ei, ej⟩
    · exact ⟨x, ei ▸ hx, y, ej ▸ hy, hxy⟩
    · exact ⟨y, ej ▸ hy, x, ei ▸ hx, hxy.symm⟩

theorem connected_induce_image_val {V : Type*} (G : SimpleGraph V) (A : Set V) (P : Set A)
    (h : ((G.induce A).induce P).Connected) :
    (G.induce (Subtype.val '' P : Set V)).Connected := by
  let f : (G.induce A).induce P →g G.induce (Subtype.val '' P : Set V) :=
    { toFun := fun x => ⟨x.val.val, x.val, x.property, rfl⟩
      map_rel' := fun hxy => hxy }
  apply h.map f
  rintro ⟨w, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem isMinor_of_forall_fiber {W V ι : Type*} (H : SimpleGraph W) (G : SimpleGraph V)
    (f : W → ι) (hf : ∀ {i j}, H.Adj i j → f i = f j) (A : ι → Set V)
    (hA : Pairwise fun k l => Disjoint (A k) (A l))
    (h : ∀ k, IsMinor (H.induce {i | f i = k}) (G.induce (A k))) : IsMinor H G := by
  choose P hP dP eP using h
  let F (i : W) : Set V := Subtype.val '' P (f i) ⟨i, rfl⟩
  have hF (k : ι) (i : W) (hi : f i = k) : F i = Subtype.val '' P k ⟨i, hi⟩ := by
    subst hi
    rfl
  refine ⟨F, fun i => connected_induce_image_val G _ _ (hP _ _), fun i j hij => ?_,
    fun i j hij => ?_⟩
  · apply Set.disjoint_left.mpr
    intro w hw₁ hw₂
    by_cases e : f i = f j
    · rw [hF _ i e] at hw₁
      obtain ⟨u, hu, rfl⟩ := hw₁
      obtain ⟨v, hv, he⟩ := hw₂
      have h' := Subtype.ext he
      subst h'
      exact Set.disjoint_left.mp (dP _ (show (⟨i, e⟩ : {i' | f i' = f j}) ≠ ⟨j, rfl⟩ from
        fun e' => hij (congrArg Subtype.val e'))) hu hv
    · obtain ⟨u, hu, rfl⟩ := hw₁
      obtain ⟨v, hv, he⟩ := hw₂
      exact Set.disjoint_left.mp (hA e) u.2 (he ▸ v.2)
  · have hj : f j = f i := (hf hij).symm
    obtain ⟨x, hx, y, hy, hxy⟩ := eP _ ⟨i, rfl⟩ ⟨j, hj⟩ hij
    rw [hF _ j hj]
    exact ⟨x.val, ⟨x, hx, rfl⟩, y.val, ⟨y, hy, rfl⟩, hxy⟩

noncomputable def minorBudget (k c : ℕ) : ℝ := ((k : ℝ) + c) / 2 - 1

theorem sum_ncard_supp {W : Type} [Fintype W] (H : SimpleGraph W)
    [Fintype H.ConnectedComponent] :
    ∑ C : H.ConnectedComponent, C.supp.ncard = Nat.card W := by
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := H.connectedComponentMk) (t := univ)
      (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp [ConnectedComponent.mem_supp_iff]

theorem three_mul_card_connectedComponent_le {W : Type} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (h : H.IsRegularOfDegree 2) :
    3 * Nat.card H.ConnectedComponent ≤ Fintype.card W := by
  classical

  have fiber (C : H.ConnectedComponent) : 3 ≤ C.supp.ncard := by
    induction C using ConnectedComponent.ind with | h v => ?_
    calc 3 = ((insert v (H.neighborFinset v) : Finset W) : Set W).ncard := by
          rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp),
            card_neighborFinset_eq_degree, h v]
      _ ≤ _ := Set.ncard_le_ncard (fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu
          · rfl
          · exact (ConnectedComponent.connectedComponentMk_eq_of_adj
              ((mem_neighborFinset _ _ _).mp hu)).symm)
  calc 3 * Nat.card H.ConnectedComponent = ∑ _C : H.ConnectedComponent, 3 := by
        simp [Nat.card_eq_fintype_card, mul_comm]
    _ ≤ ∑ C : H.ConnectedComponent, C.supp.ncard := Finset.sum_le_sum fun C _ => fiber C
    _ = Fintype.card W := by rw [sum_ncard_supp H, Nat.card_eq_fintype_card]

theorem three_le_card_of_isRegularOfDegree_two {W : Type} [Fintype W] [Nonempty W]
    (H : SimpleGraph W)
    [DecidableRel H.Adj] (h : H.IsRegularOfDegree 2) : 3 ≤ Fintype.card W := by
  have := three_mul_card_connectedComponent_le H h
  have : 0 < Nat.card H.ConnectedComponent := Nat.card_pos
  omega

theorem isMinor_of_connected_of_isDense {W V : Type} [Fintype W] [Finite V] [Nonempty V]
    (H : SimpleGraph W) [DecidableRel H.Adj] (G : SimpleGraph V)
    (hreg : H.IsRegularOfDegree 2) (hc : H.Connected)
    (hd : IsDense G (minorBudget (Fintype.card W) 1)) : IsMinor H G := by
  classical
  have := Fintype.ofFinite V
  let _ := hc.nonempty
  let k := Fintype.card W
  have hk : 3 ≤ k := three_le_card_of_isRegularOfDegree_two H hreg
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have he : (k - 1) * (Fintype.card V - 1) < 2 * G.edgeFinset.card := by
    rw [isDense_iff, minorBudget] at hd
    have : (((k - 1) * (Fintype.card V - 1) : ℕ) : ℝ) < ((2 * G.edgeFinset.card : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub hn]
      linarith
    exact_mod_cast this
  obtain ⟨u, w, hw, hl⟩ := LongCycles.exists_isCycle_le_length_of_lt_card_edgeFinset G k hk he
  exact isMinor_of_isCycle H hreg hc G w hw hl

theorem isMinor_of_isDense_sum_connectedComponent {W : Type*} [Nonempty W] (H : SimpleGraph W)
    [Fintype H.ConnectedComponent] (β : H.ConnectedComponent → ℝ) (hβ1 : ∀ C, 1 ≤ β C)
    (hβ : ∀ C (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V), IsDense G (β C) →
      IsMinor (H.induce C.supp) G)
    (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hd : IsDense G (∑ C, (β C + 1) - 1)) : IsMinor H G := by
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨A, hA, hdis⟩ := exists_dense_family G Finset.univ
    ⟨H.connectedComponentMk w, Finset.mem_univ _⟩ β (fun C _ => hβ1 C) hd
  refine isMinor_of_forall_fiber H G H.connectedComponentMk
    (fun h => ConnectedComponent.connectedComponentMk_eq_of_adj h) (fun C => (A C : Set V))
    (fun C D hCD => Finset.disjoint_coe.mpr (hdis (Finset.mem_coe.mpr (Finset.mem_univ C))
      (Finset.mem_coe.mpr (Finset.mem_univ D)) hCD)) fun C => ?_
  have := (hA C (Finset.mem_univ C)).1.to_subtype
  exact hβ C _ _ (hA C (Finset.mem_univ C)).2

theorem isMinor_of_isDense {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree 2) (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hd : IsDense G (minorBudget (Fintype.card W) (Nat.card H.ConnectedComponent))) :
    IsMinor H G := by
  classical
  cases isEmpty_or_nonempty W with
  | inl _ => exact isMinor_of_isEmpty H G
  | inr _ =>

  have reg (C : H.ConnectedComponent) : (H.induce C.supp).IsRegularOfDegree 2 := fun x =>
    (degree_induce_of_neighborSet_subset fun y hy =>
      ((ConnectedComponent.connectedComponentMk_eq_of_adj hy).symm.trans x.2 :
        y ∈ C.supp)).trans (hreg _)
  have h3 (C : H.ConnectedComponent) : (3 : ℝ) ≤ Fintype.card C.supp := by
    have : Nonempty C.supp := by
      induction C using ConnectedComponent.ind with | h v => exact ⟨⟨v, rfl⟩⟩
    exact_mod_cast three_le_card_of_isRegularOfDegree_two _ (reg C)
  refine isMinor_of_isDense_sum_connectedComponent H
    (fun C => minorBudget (Fintype.card C.supp) 1)
    (fun C => by unfold minorBudget; push_cast; linarith [h3 C])
    (fun C V' _ _ G' hd' => isMinor_of_connected_of_isDense _ G' (reg C)
      (ConnectedComponent.maximal_connected_induce_supp C).1 hd') V G ?_

  have hsum : ∑ C : H.ConnectedComponent, Fintype.card C.supp = Fintype.card W := by
    simpa [Set.ncard_eq_toFinset_card'] using sum_ncard_supp H
  have hsumR : ∑ C : H.ConnectedComponent, (Fintype.card C.supp : ℝ) = Fintype.card W := by
    exact_mod_cast hsum
  convert hd using 1
  simp only [minorBudget, Nat.cast_one, sub_add_cancel, ← Finset.sum_div,
    Finset.sum_add_distrib, hsumR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

theorem isMinor_of_add_card_connectedComponent_le {W : Type} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2) (V : Type) [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (havg : (Fintype.card W : ℝ) + Nat.card H.ConnectedComponent - 2 ≤
      2 * (G.edgeFinset.card : ℝ) / Fintype.card V) :
    IsMinor H G := by
  cases isEmpty_or_nonempty W with
  | inl hempty => exact isMinor_of_isEmpty H G
  | inr hne =>
    have h3 : (3 : ℝ) ≤ Fintype.card W := by
      exact_mod_cast three_le_card_of_isRegularOfDegree_two _ hreg
    have hc : (1 : ℝ) ≤ Nat.card H.ConnectedComponent := by
      exact_mod_cast (Nat.card_pos : 0 < Nat.card H.ConnectedComponent)
    apply isMinor_of_isDense H hreg V G
    exact isDense_of_two_mul_le_average G (by unfold minorBudget; linarith)
      (by unfold minorBudget; linarith)

theorem isMinor_of_four_thirds_le {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree 2) (V : Type) [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (havg : (4 / 3 : ℝ) * Fintype.card W - 2 ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) :
    IsMinor H G := by
  have hc : (3 : ℝ) * Nat.card H.ConnectedComponent ≤ Fintype.card W := by
    exact_mod_cast three_mul_card_connectedComponent_le H hreg
  exact isMinor_of_add_card_connectedComponent_le H hreg V G (by linarith)

end TwoRegularMinor

end OMA.S_opg_forcing_a_2_regular_minor

theorem OMA.solution : type_of% @OMA.S_opg_forcing_a_2_regular_minor.main := by
  intro t H _ hreg V _ _ G _ havg
  apply OMA.S_opg_forcing_a_2_regular_minor.TwoRegularMinor.isMinor_of_four_thirds_le H hreg V G
  simpa using havg
