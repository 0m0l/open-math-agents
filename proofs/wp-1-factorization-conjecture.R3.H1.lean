import OMAReductions.R_wp_1_factorization_conjecture_R3
import Mathlib

/-!
Cranston and O's Hamiltonicity bound for connected regular graphs of even order.
The list constructions and Dirac circumference lemma below come from
`opg-forcing-a-2-regular-minor.R1.H3`.
-/

namespace OMA.FactorizationH1

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private def PL (G : SimpleGraph V) (a : V) (L : List V) (b : V) : Prop :=
  L.IsChain G.Adj ∧ L.head? = some a ∧ L.getLast? = some b

private lemma PL.eq_cons {a b : V} {L : List V} (h : PL G a L b) : L = a :: L.tail := by
  obtain ⟨-, h2, -⟩ := h
  cases L with
  | nil => simp at h2
  | cons y L => simp at h2; simp [h2]

private lemma PL.length_pos {a b : V} {L : List V} (h : PL G a L b) : 1 ≤ L.length := by
  rw [h.eq_cons]; simp

private lemma PL.single (a : V) : PL G a [a] a := ⟨List.isChain_singleton _, rfl, rfl⟩

private lemma PL.cons {a b c : V} {L : List V} (hab : G.Adj a b) (h : PL G b L c) :
    PL G a (a :: L) c := by
  obtain ⟨c1, hd, hl⟩ := h
  refine ⟨List.isChain_cons.2 ⟨?_, c1⟩, rfl, ?_⟩
  · intro y hy; rw [hd] at hy; cases hy; exact hab
  · rw [List.getLast?_cons, hl]; rfl

private lemma PL.edge {a b : V} (hab : G.Adj a b) : PL G a [a, b] b := PL.cons hab (PL.single b)

private lemma PL.append {a b c : V} {L M : List V} (h1 : PL G a L b) (h2 : PL G b M c) :
    PL G a (L ++ M.tail) c := by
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

private lemma PL.reverse {a b : V} {L : List V} (h : PL G a L b) : PL G b L.reverse a := by
  obtain ⟨c1, hd, hl⟩ := h
  refine ⟨?_, by rw [List.head?_reverse, hl], by rw [List.getLast?_reverse, hd]⟩
  rw [List.isChain_reverse]
  exact c1.imp (fun _ _ h => h.symm)

private lemma length_append_tail {L M : List V} (hM : 1 ≤ M.length) :
    (L ++ M.tail).length = L.length + M.length - 1 := by
  rw [List.length_append, List.length_tail]; omega

private lemma mem_append_tail {L M : List V} {v : V} (h : v ∈ L ++ M.tail) : v ∈ L ∨ v ∈ M := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_of_mem_tail h)

private lemma nodup_append_tail {b c : V} {L M : List V} (hL : L.Nodup) (hM : M.Nodup)
    (h2 : PL G b M c) (hcap : ∀ v ∈ L, v ∈ M → v = b) : (L ++ M.tail).Nodup := by
  have hMe := h2.eq_cons
  rw [hMe, List.nodup_cons] at hM
  rw [List.nodup_append]
  refine ⟨hL, hM.2, ?_⟩
  intro v hv w hw hvw
  subst hvw
  have := hcap v hv (by rw [hMe]; exact List.mem_cons_of_mem _ hw)
  subst this
  exact hM.1 hw

/-! Closing a cyclic list into a cycle (adapted from philipsaint's Dirac proof). -/

private lemma edge_not_mem {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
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

private lemma cycle_of_PL {a b : V} {c : List V} (hc : PL G a c b) (hba : G.Adj b a) (hnd : c.Nodup)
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
    exact edge_not_mem W hpath (by omega)
  · rw [Walk.length_cons, Walk.length_reverse, hWl]
    omega

/-! Segments of the path `x 0, x 1, ..., x m`. -/

private def seg (x : ℕ → V) (c d : ℕ) : List V := (List.range' c (d + 1 - c)).map x

variable (x : ℕ → V) (m : ℕ)

private lemma mem_seg {c d : ℕ} {v : V} : v ∈ seg x c d ↔ ∃ k, c ≤ k ∧ k ≤ d ∧ x k = v := by
  simp only [seg, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, h3⟩; exact ⟨k, h1, by omega, h3⟩
  · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, ⟨h1, by omega⟩, h3⟩

private lemma length_seg (c d : ℕ) : (seg x c d).length = d + 1 - c := by simp [seg]

private lemma nodup_seg (hinj : ∀ i j, i ≤ m → j ≤ m → x i = x j → i = j) {c d : ℕ} (hd : d ≤ m) :
    (seg x c d).Nodup := by
  apply List.Nodup.map_on _ (List.nodup_range' _)
  intro i hi j hj hij
  rw [List.mem_range'_1] at hi hj
  exact hinj i j (by omega) (by omega) hij

private lemma PL_range (hadj : ∀ i, i < m → G.Adj (x i) (x (i+1))) :
    ∀ n c, c + n ≤ m → PL G (x c) ((List.range' c (n+1)).map x) (x (c+n)) := by
  intro n
  induction n with
  | zero => intro c _; simpa using PL.single (G := G) (x c)
  | succ n ih =>
    intro c hc
    rw [List.range'_succ, List.map_cons]
    have := ih (c+1) (by omega)
    rw [show c + 1 + n = c + (n+1) by omega] at this
    exact PL.cons (hadj c (by omega)) this

private lemma PL_seg (hadj : ∀ i, i < m → G.Adj (x i) (x (i+1))) {c d : ℕ} (hcd : c ≤ d)
    (hd : d ≤ m) : PL G (x c) (seg x c d) (x d) := by
  have := PL_range x m hadj (d - c) c (by omega)
  rw [show c + (d - c) = d by omega] at this
  unfold seg
  rw [show d + 1 - c = d - c + 1 by omega]
  exact this


/-! Bridges of the path. -/

private def OnP (v : V) : Prop := ∃ k, k ≤ m ∧ x k = v

private def Br (G : SimpleGraph V) (s t : ℕ) : Prop :=
  s ≤ m ∧ t ≤ m ∧ ∃ q : G.Walk (x s) (x t), ∀ z ∈ q.support, z = x s ∨ z = x t ∨ ¬ OnP x m z

private def AT (G : SimpleGraph V) (p : ℕ) (v : V) : Prop :=
  ∃ q : G.Walk (x p) v, ∀ z ∈ q.support, z = x p ∨ ¬ OnP x m z

private def AT' (G : SimpleGraph V) (v : V) (t : ℕ) : Prop :=
  ∃ q : G.Walk v (x t), ∀ z ∈ q.support, z = x t ∨ ¬ OnP x m z

private lemma br_of_AT {p t : ℕ} {v : V} (h1 : AT x m G p v) (h2 : AT' x m G v t) (hp : p ≤ m)
    (ht : t ≤ m) : Br x m G p t := by
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨q2, hq2⟩ := h2
  refine ⟨hp, ht, q1.append q2, ?_⟩
  intro z hz
  rw [Walk.support_append] at hz
  rcases List.mem_append.1 hz with hz | hz
  · rcases hq1 z hz with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rcases hq2 z (List.mem_of_mem_tail hz) with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

private lemma bridge_aux (w : ℕ) (hwm : w < m) :
    ∀ (y y2 : V) (p : G.Walk y y2), y2 = x m → x w ∉ p.support →
      (∃ s t, s < w ∧ w < t ∧ Br x m G s t) ∨
      (∃ t, w < t ∧ t ≤ m ∧ ∃ q : G.Walk y (x t), ∀ z ∈ q.support, z = x t ∨ ¬ OnP x m z) := by
  intro y y2 p
  induction p with
  | nil =>
    intro he _
    subst he
    right
    exact ⟨m, hwm, le_rfl, Walk.nil, by simp⟩
  | @cons y y' _ hadj p ih =>
    intro he hw
    rw [Walk.support_cons, List.mem_cons, not_or] at hw
    rcases ih he hw.2 with h | ⟨t, hwt, htm, q, hq⟩
    · exact Or.inl h
    · by_cases hy : OnP x m y
      · obtain ⟨k, hkm, rfl⟩ := hy
        rcases Nat.lt_or_ge k w with hk | hk
        · left
          refine ⟨k, t, hk, hwt, by omega, htm, Walk.cons hadj q, ?_⟩
          intro z hz
          rw [Walk.support_cons, List.mem_cons] at hz
          rcases hz with hz | hz
          · exact Or.inl hz
          · exact Or.inr (hq z hz)
        · right
          have hkw : k ≠ w := by rintro rfl; exact hw.1 rfl
          exact ⟨k, by omega, hkm, Walk.nil, by simp⟩
      · right
        refine ⟨t, hwt, htm, Walk.cons hadj q, ?_⟩
        intro z hz
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with hz | hz
        · subst hz; exact Or.inr hy
        · exact hq z hz

private lemma bridge_exists (hinj : ∀ i j, i ≤ m → j ≤ m → x i = x j → i = j)
    (hconn : ∀ v a b : V, a ≠ v → b ≠ v → ∃ p : G.Walk a b, v ∉ p.support)
    {w : ℕ} (hw0 : 0 < w) (hwm : w < m) : ∃ s t, s < w ∧ w < t ∧ Br x m G s t := by
  obtain ⟨p, hp⟩ := hconn (x w) (x 0) (x m)
    (fun h => by have := hinj _ _ (by omega) (by omega) h; omega)
    (fun h => by have := hinj _ _ (by omega) (by omega) h; omega)
  rcases bridge_aux x m w hwm (x 0) _ p rfl hp with h | ⟨t, hwt, htm, q, hq⟩
  · exact h
  · exfalso
    rcases hq (x 0) (Walk.start_mem_support q) with h | h
    · have := hinj _ _ (by omega) htm h; omega
    · exact h ⟨0, by omega, rfl⟩

private lemma max_bridge (hinj : ∀ i j, i ≤ m → j ≤ m → x i = x j → i = j)
    (hconn : ∀ v a b : V, a ≠ v → b ≠ v → ∃ p : G.Walk a b, v ∉ p.support)
    {w : ℕ} (hw0 : 0 < w) (hwm : w < m) :
    ∃ s t, s < w ∧ w < t ∧ Br x m G s t ∧ ∀ p t', p < w → Br x m G p t' → t' ≤ t := by
  classical
  let P : ℕ → Prop := fun t => w < t ∧ ∃ s, s < w ∧ Br x m G s t
  obtain ⟨s0, t0, hs0, ht0, hb0⟩ := bridge_exists x m hinj hconn hw0 hwm
  have hP0 : P t0 := ⟨ht0, s0, hs0, hb0⟩
  have hspec : P (Nat.findGreatest P m) := Nat.findGreatest_spec hb0.2.1 hP0
  obtain ⟨h1, s, hs, hb⟩ := hspec
  refine ⟨s, _, hs, h1, hb, ?_⟩
  intro p t' hp hb'
  rcases Nat.lt_or_ge w t' with h | h
  · exact Nat.le_findGreatest hb'.2.1 ⟨h, p, hp, hb'⟩
  · omega

private lemma path_of_br {s t : ℕ} (hb : Br x m G s t) :
    ∃ Q : List V, PL G (x s) Q (x t) ∧ Q.Nodup ∧
      (∀ v ∈ Q, v = x s ∨ v = x t ∨ ¬ OnP x m v) ∧
      (∀ v ∈ Q, ¬ OnP x m v → AT x m G s v ∧ AT' x m G v t) := by
  classical
  obtain ⟨hs, ht, q, hq⟩ := hb
  set q' := q.bypass with hq'
  have hpath : q'.IsPath := Walk.bypass_isPath q
  have hsub : q'.support ⊆ q.support := Walk.support_bypass_subset_support q
  have hmem : ∀ z ∈ q'.support, z = x s ∨ z = x t ∨ ¬ OnP x m z := fun z hz => hq z (hsub hz)
  refine ⟨q'.support, ⟨Walk.isChain_adj_support q', ?_, ?_⟩, hpath.support_nodup, hmem, ?_⟩
  · rw [← Walk.cons_tail_support]; rfl
  · rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil q'), Walk.getLast_support]
  · intro v hv hoff
    have hvs : x s ≠ v := fun h => hoff ⟨s, hs, h⟩
    have hvt : x t ≠ v := fun h => hoff ⟨t, ht, h⟩
    constructor
    · refine ⟨q'.takeUntil v hv, ?_⟩
      intro z hz
      have hz' := Walk.support_takeUntil_subset_support q' hv hz
      rcases hmem z hz' with h | h | h
      · exact Or.inl h
      · subst h
        exact absurd hz (Walk.endpoint_notMem_support_takeUntil hpath hv hvt)
      · exact Or.inr h
    · have hv' : v ∈ q'.reverse.support := by
        rw [Walk.support_reverse]; exact List.mem_reverse.2 hv
      refine ⟨(q'.reverse.takeUntil v hv').reverse, ?_⟩
      intro z hz
      rw [Walk.support_reverse, List.mem_reverse] at hz
      have hz' := Walk.support_takeUntil_subset_support q'.reverse hv' hz
      rw [Walk.support_reverse, List.mem_reverse] at hz'
      rcases hmem z hz' with h | h | h
      · subst h
        exact absurd hz (Walk.endpoint_notMem_support_takeUntil hpath.reverse hv' hvs)
      · exact Or.inl h
      · exact Or.inr h


/-! The chain of bridges (case where every neighbour of `x 0` precedes every neighbour of `x m`). -/

private def Inv (G : SimpleGraph V) (S T : Finset ℕ) (u w : ℕ) (L : List V) : Prop :=
  u < w ∧ w ≤ m ∧ (∀ k ∈ T, u ≤ k) ∧ (∀ p t, p < u → Br x m G p t → t ≤ w) ∧
  PL G (x u) L (x w) ∧ L.Nodup ∧
  (∀ v ∈ L, (∃ k, k ≤ u ∧ x k = v) ∨ v = x w ∨ (¬ OnP x m v ∧ ∃ p, p < u ∧ AT x m G p v)) ∧
  S.card + 1 ≤ L.length

private lemma close_cycle (hinj : ∀ i j, i ≤ m → j ≤ m → x i = x j → i = j)
    (hadj : ∀ i, i < m → G.Adj (x i) (x (i+1)))
    {S T : Finset ℕ} (hT : ∀ k ∈ T, k < m ∧ G.Adj (x k) (x m))
    {u w : ℕ} {L : List V} (hI : Inv x m G S T u w L) (hk : ∃ k ∈ T, k < w)
    (h3 : 3 ≤ S.card + T.card) :
    ∃ (y : V) (c : G.Walk y y), c.IsCycle ∧ S.card + T.card ≤ c.length := by
  classical
  obtain ⟨huw, hwm, hTu, -, hPL, hnd, hmem, hlen⟩ := hI
  obtain ⟨k0, hk0T, hk0w⟩ := hk
  have hne : (T.filter (· < w)).Nonempty := ⟨k0, Finset.mem_filter.2 ⟨hk0T, hk0w⟩⟩
  set j := (T.filter (· < w)).max' hne with hjdef
  have hjT : j ∈ T ∧ j < w := Finset.mem_filter.1 (Finset.max'_mem _ _)
  have hjmax : ∀ k ∈ T, k < w → k ≤ j := fun k hk hkw =>
    Finset.le_max' _ k (Finset.mem_filter.2 ⟨hk, hkw⟩)
  have huj : u ≤ j := hTu j hjT.1
  have P1 : PL G (x j) (seg x u j).reverse (x u) := (PL_seg x m hadj huj (by omega)).reverse
  have P3 : PL G (x w) (seg x w m) (x m) := PL_seg x m hadj hwm le_rfl
  have Q1 := P1.append hPL
  have Q2 := Q1.append P3
  have hnd1 : ((seg x u j).reverse ++ L.tail).Nodup := by
    refine nodup_append_tail (List.nodup_reverse.2 (nodup_seg x m hinj (by omega))) hnd hPL ?_
    intro v hv hvL
    obtain ⟨k, hk1, hk2, rfl⟩ := (mem_seg x).1 (List.mem_reverse.1 hv)
    rcases hmem _ hvL with ⟨k', hk', he⟩ | he | ⟨hoff, -⟩
    · have := hinj _ _ (by omega) (by omega) he
      have : k = u := by omega
      rw [this]
    · have := hinj _ _ (by omega) (by omega) he; omega
    · exact absurd ⟨k, by omega, rfl⟩ hoff
  have hnd2 : ((seg x u j).reverse ++ L.tail ++ (seg x w m).tail).Nodup := by
    refine nodup_append_tail hnd1 (nodup_seg x m hinj le_rfl) P3 ?_
    intro v hv hvs
    obtain ⟨k, hk1, hk2, rfl⟩ := (mem_seg x).1 hvs
    rcases mem_append_tail hv with hv | hvL
    · obtain ⟨k', hk1', hk2', he⟩ := (mem_seg x).1 (List.mem_reverse.1 hv)
      have := hinj _ _ (by omega) (by omega) he; omega
    · rcases hmem _ hvL with ⟨k', hk', he⟩ | he | ⟨hoff, -⟩
      · have := hinj _ _ (by omega) (by omega) he; omega
      · exact he
      · exact absurd ⟨k, by omega, rfl⟩ hoff
  have hTsub : T ⊆ Finset.Icc u j ∪ Finset.Ico w m := by
    intro k hk
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
    have := hTu k hk
    have := (hT k hk).1
    rcases Nat.lt_or_ge k w with h | h
    · have := hjmax k hk h; left; omega
    · right; omega
  have hTc := (Finset.card_le_card hTsub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc, Nat.card_Ico] at hTc
  have hl1 := length_append_tail (L := (seg x u j).reverse) hPL.length_pos
  have hl2 := length_append_tail (L := (seg x u j).reverse ++ L.tail) P3.length_pos
  rw [List.length_reverse, length_seg] at hl1
  rw [length_seg] at hl2
  obtain ⟨y, c, hc, hcl⟩ := cycle_of_PL Q2 (hT j hjT.1).2.symm hnd2 (by omega)
  exact ⟨y, c, hc, by omega⟩

private lemma chain_step (hinj : ∀ i j, i ≤ m → j ≤ m → x i = x j → i = j)
    (hadj : ∀ i, i < m → G.Adj (x i) (x (i+1)))
    (hconn : ∀ v a b : V, a ≠ v → b ≠ v → ∃ p : G.Walk a b, v ∉ p.support)
    {S T : Finset ℕ} (hT : ∀ k ∈ T, k < m ∧ G.Adj (x k) (x m))
    {u w : ℕ} {L : List V} (hI : Inv x m G S T u w L) (hk : ∀ k ∈ T, w ≤ k)
    (hTne : T.Nonempty) : ∃ t L', w < t ∧ Inv x m G S T w t L' := by
  obtain ⟨huw, hwm, hTu, hRB, hPL, hnd, hmem, hlen⟩ := hI
  obtain ⟨k0, hk0⟩ := hTne
  have hwm' : w < m := lt_of_le_of_lt (hk k0 hk0) (hT k0 hk0).1
  obtain ⟨s, t, hsw, hwt, hb, hmax⟩ := max_bridge x m hinj hconn (by omega : 0 < w) hwm'
  have hus : u ≤ s := by
    by_contra h
    have := hRB s t (by omega) hb
    omega
  have htm : t ≤ m := hb.2.1
  obtain ⟨Q, hQPL, hQnd, hQmem, hQat⟩ := path_of_br x m hb
  have P2 : PL G (x u) (seg x u s) (x s) := PL_seg x m hadj hus (by omega)
  have D1 := hPL.reverse.append P2
  have D := D1.append hQPL
  have hnd1 : (L.reverse ++ (seg x u s).tail).Nodup := by
    refine nodup_append_tail (List.nodup_reverse.2 hnd) (nodup_seg x m hinj (by omega)) P2 ?_
    intro v hv hvs
    obtain ⟨k, hk1, hk2, rfl⟩ := (mem_seg x).1 hvs
    rcases hmem _ (List.mem_reverse.1 hv) with ⟨k', hk', he⟩ | he | ⟨hoff, -⟩
    · have := hinj _ _ (by omega) (by omega) he
      have : k = u := by omega
      rw [this]
    · have := hinj _ _ (by omega) (by omega) he; omega
    · exact absurd ⟨k, by omega, rfl⟩ hoff
  have hnd2 : (L.reverse ++ (seg x u s).tail ++ Q.tail).Nodup := by
    refine nodup_append_tail hnd1 hQnd hQPL ?_
    intro v hv hvQ
    rcases hQmem v hvQ with he | he | hoff
    · exact he
    · exfalso
      subst he
      rcases mem_append_tail hv with hv | hv
      · rcases hmem _ (List.mem_reverse.1 hv) with ⟨k', hk', he⟩ | he | ⟨hoff, -⟩
        · have := hinj _ _ (by omega) (by omega) he; omega
        · have := hinj _ _ (by omega) (by omega) he; omega
        · exact hoff ⟨t, htm, rfl⟩
      · obtain ⟨k, hk1, hk2, he⟩ := (mem_seg x).1 hv
        have := hinj _ _ (by omega) (by omega) he; omega
    · exfalso
      rcases mem_append_tail hv with hv | hv
      · rcases hmem _ (List.mem_reverse.1 hv) with ⟨k', hk', he⟩ | he | ⟨-, p, hp, hat⟩
        · exact hoff ⟨k', by omega, he⟩
        · exact hoff ⟨w, hwm, he.symm⟩
        · have := hRB p t hp (br_of_AT x m hat (hQat v hvQ hoff).2 (by omega) htm)
          omega
      · obtain ⟨k, hk1, hk2, he⟩ := (mem_seg x).1 hv
        exact hoff ⟨k, by omega, he⟩
  refine ⟨t, _, hwt, hwt, htm, hk, hmax, D, hnd2, ?_, ?_⟩
  · intro v hv
    rcases mem_append_tail hv with hv | hvQ
    · rcases mem_append_tail hv with hv | hv
      · rcases hmem _ (List.mem_reverse.1 hv) with ⟨k', hk', he⟩ | he | ⟨hoff, p, hp, hat⟩
        · exact Or.inl ⟨k', by omega, he⟩
        · exact Or.inl ⟨w, le_rfl, he.symm⟩
        · exact Or.inr (Or.inr ⟨hoff, p, by omega, hat⟩)
      · obtain ⟨k, hk1, hk2, he⟩ := (mem_seg x).1 hv
        exact Or.inl ⟨k, by omega, he⟩
    · rcases hQmem v hvQ with he | he | hoff
      · exact Or.inl ⟨s, by omega, he.symm⟩
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr ⟨hoff, s, hsw, (hQat v hvQ hoff).1⟩)
  · have hl1 := length_append_tail (L := L.reverse) P2.length_pos
    have hl2 := length_append_tail (L := L.reverse ++ (seg x u s).tail) hQPL.length_pos
    rw [List.length_reverse, length_seg] at hl1
    have := hQPL.length_pos
    omega

private lemma chain_base (hinj : ∀ i j, i ≤ m → j ≤ m → x i = x j → i = j)
    (hadj : ∀ i, i < m → G.Adj (x i) (x (i+1)))
    (hconn : ∀ v a b : V, a ≠ v → b ≠ v → ∃ p : G.Walk a b, v ∉ p.support)
    {S T : Finset ℕ} (hS : ∀ k ∈ S, k < m ∧ G.Adj (x 0) (x (k+1)))
    (hT : ∀ k ∈ T, k < m ∧ G.Adj (x k) (x m))
    (hsep : ∀ i ∈ S, ∀ j ∈ T, i < j) (hSne : S.Nonempty) (hTne : T.Nonempty) :
    ∃ u w L, Inv x m G S T u w L := by
  classical
  set a' := S.max' hSne with ha'def
  have ha'S : a' ∈ S := Finset.max'_mem _ _
  have ha'max : ∀ k ∈ S, k ≤ a' := fun k hk => Finset.le_max' _ k hk
  obtain ⟨j0, hj0⟩ := hTne
  have h1 := hsep a' ha'S j0 hj0
  have h2 := (hT j0 hj0).1
  obtain ⟨s, t, hsa, hat, hb, hmax⟩ :=
    max_bridge x m hinj hconn (by omega : 0 < a' + 1) (by omega : a' + 1 < m)
  have htm : t ≤ m := hb.2.1
  obtain ⟨Q, hQPL, hQnd, hQmem, hQat⟩ := path_of_br x m hb
  have hne : (S.filter (fun k => s ≤ k)).Nonempty := ⟨a', Finset.mem_filter.2 ⟨ha'S, by omega⟩⟩
  set i' := (S.filter (fun k => s ≤ k)).min' hne with hi'def
  have hi'S : i' ∈ S ∧ s ≤ i' := Finset.mem_filter.1 (Finset.min'_mem _ _)
  have hi'min : ∀ k ∈ S, s ≤ k → i' ≤ k := fun k hk hsk =>
    Finset.min'_le _ k (Finset.mem_filter.2 ⟨hk, hsk⟩)
  have hi'a : i' ≤ a' := ha'max i' hi'S.1
  have P1 : PL G (x (a'+1)) (seg x (i'+1) (a'+1)).reverse (x (i'+1)) :=
    (PL_seg x m hadj (by omega) (by omega)).reverse
  have P2 : PL G (x (i'+1)) [x (i'+1), x 0] (x 0) := PL.edge (hS i' hi'S.1).2.symm
  have P3 : PL G (x 0) (seg x 0 s) (x s) := PL_seg x m hadj (Nat.zero_le _) (by omega)
  have E1 := P1.append P2
  have E2 := E1.append P3
  have E := E2.append hQPL
  have hx0 : ∀ k, k ≤ m → x k = x 0 → k = 0 := fun k hk he => hinj _ _ hk (by omega) he
  have hnd1 : ((seg x (i'+1) (a'+1)).reverse ++ [x (i'+1), x 0].tail).Nodup := by
    refine nodup_append_tail (List.nodup_reverse.2 (nodup_seg x m hinj (by omega))) ?_ P2 ?_
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      intro he; have := hx0 _ (by omega) he; omega
    · intro v hv hv2
      obtain ⟨k, hk1, hk2, rfl⟩ := (mem_seg x).1 (List.mem_reverse.1 hv)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with he | he
      · exact he
      · have := hx0 _ (by omega) he; omega
  have hmem1 : ∀ v ∈ (seg x (i'+1) (a'+1)).reverse ++ [x (i'+1), x 0].tail,
      v = x 0 ∨ ∃ k, i' + 1 ≤ k ∧ k ≤ a' + 1 ∧ x k = v := by
    intro v hv
    rcases mem_append_tail hv with hv | hv
    · exact Or.inr ((mem_seg x).1 (List.mem_reverse.1 hv))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact Or.inr ⟨i'+1, le_rfl, by omega, rfl⟩
      · exact Or.inl rfl
  have hnd2 : ((seg x (i'+1) (a'+1)).reverse ++ [x (i'+1), x 0].tail ++
      (seg x 0 s).tail).Nodup := by
    refine nodup_append_tail hnd1 (nodup_seg x m hinj (by omega)) P3 ?_
    intro v hv hvs
    obtain ⟨k, hk1, hk2, rfl⟩ := (mem_seg x).1 hvs
    rcases hmem1 _ hv with he | ⟨k', hk1', hk2', he⟩
    · exact he
    · have := hinj _ _ (by omega) (by omega) he; omega
  have hmem2 : ∀ v ∈ (seg x (i'+1) (a'+1)).reverse ++ [x (i'+1), x 0].tail ++
      (seg x 0 s).tail, ∃ k, k ≤ a' + 1 ∧ x k = v := by
    intro v hv
    rcases mem_append_tail hv with hv | hv
    · rcases hmem1 _ hv with he | ⟨k', hk1', hk2', he⟩
      · exact ⟨0, by omega, he.symm⟩
      · exact ⟨k', hk2', he⟩
    · obtain ⟨k, hk1, hk2, he⟩ := (mem_seg x).1 hv
      exact ⟨k, by omega, he⟩
  have hnd3 : ((seg x (i'+1) (a'+1)).reverse ++ [x (i'+1), x 0].tail ++
      (seg x 0 s).tail ++ Q.tail).Nodup := by
    refine nodup_append_tail hnd2 hQnd hQPL ?_
    intro v hv hvQ
    obtain ⟨k, hk, rfl⟩ := hmem2 v hv
    rcases hQmem _ hvQ with he | he | hoff
    · exact he
    · have := hinj _ _ (by omega) htm he; omega
    · exact absurd ⟨k, by omega, rfl⟩ hoff
  refine ⟨a' + 1, t, _, hat, htm, fun k hk => hsep a' ha'S k hk, hmax, E, hnd3, ?_, ?_⟩
  · intro v hv
    rcases mem_append_tail hv with hv | hvQ
    · exact Or.inl (hmem2 v hv)
    · rcases hQmem v hvQ with he | he | hoff
      · exact Or.inl ⟨s, by omega, he.symm⟩
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr ⟨hoff, s, hsa, (hQat v hvQ hoff).1⟩)
  · have hSsub : S ⊆ Finset.range s ∪ Finset.Icc i' a' := by
      intro k hk
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      rcases Nat.lt_or_ge k s with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hi'min k hk h, ha'max k hk⟩
    have hSc := (Finset.card_le_card hSsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range, Nat.card_Icc] at hSc
    have hl1 := length_append_tail (L := (seg x (i'+1) (a'+1)).reverse) P2.length_pos
    have hl2 := length_append_tail
      (L := (seg x (i'+1) (a'+1)).reverse ++ [x (i'+1), x 0].tail) P3.length_pos
    have hl3 := length_append_tail
      (L := (seg x (i'+1) (a'+1)).reverse ++ [x (i'+1), x 0].tail ++ (seg x 0 s).tail)
      hQPL.length_pos
    rw [List.length_reverse, length_seg] at hl1
    rw [length_seg] at hl2
    simp only [List.length_cons, List.length_nil] at hl1
    have := hQPL.length_pos
    omega

private lemma chain_iter (hinj : ∀ i j, i ≤ m → j ≤ m → x i = x j → i = j)
    (hadj : ∀ i, i < m → G.Adj (x i) (x (i+1)))
    (hconn : ∀ v a b : V, a ≠ v → b ≠ v → ∃ p : G.Walk a b, v ∉ p.support)
    {S T : Finset ℕ} (hT : ∀ k ∈ T, k < m ∧ G.Adj (x k) (x m))
    (h3 : 3 ≤ S.card + T.card) (hTne : T.Nonempty) :
    ∀ N u w L, m - w = N → Inv x m G S T u w L →
      ∃ (y : V) (c : G.Walk y y), c.IsCycle ∧ S.card + T.card ≤ c.length := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro u w L hN hI
    by_cases hk : ∃ k ∈ T, k < w
    · exact close_cycle x m hinj hadj hT hI hk h3
    · push Not at hk
      obtain ⟨t, L', hwt, hI'⟩ := chain_step x m hinj hadj hconn hT hI hk hTne
      have htm : t ≤ m := hI'.2.1
      exact ih (m - t) (by omega) w t L' rfl hI'


/-! Case of a neighbour of `x m` preceding a neighbour of `x 0`, and the combined lemma. -/

private lemma case_two (hinj : ∀ i j, i ≤ m → j ≤ m → x i = x j → i = j)
    (hadj : ∀ i, i < m → G.Adj (x i) (x (i+1)))
    {S T : Finset ℕ} (hS : ∀ k ∈ S, k < m ∧ G.Adj (x 0) (x (k+1)))
    (hT : ∀ k ∈ T, k < m ∧ G.Adj (x k) (x m)) (hdisj : ∀ k ∈ S, k ∉ T)
    (h : ∃ j ∈ T, ∃ i ∈ S, j < i) (h3 : 3 ≤ S.card + T.card) :
    ∃ (y : V) (c : G.Walk y y), c.IsCycle ∧ S.card + T.card ≤ c.length := by
  classical
  obtain ⟨j0, hj0T, i0, hi0S, hji⟩ := h
  have hne : (S.filter (fun k => j0 < k)).Nonempty := ⟨i0, Finset.mem_filter.2 ⟨hi0S, hji⟩⟩
  set i1 := (S.filter (fun k => j0 < k)).min' hne with hi1def
  have hi1 : i1 ∈ S ∧ j0 < i1 := Finset.mem_filter.1 (Finset.min'_mem _ _)
  have hi1min : ∀ k ∈ S, j0 < k → i1 ≤ k := fun k hk h =>
    Finset.min'_le _ k (Finset.mem_filter.2 ⟨hk, h⟩)
  have hne2 : (T.filter (fun k => k < i1)).Nonempty := ⟨j0, Finset.mem_filter.2 ⟨hj0T, hi1.2⟩⟩
  set j1 := (T.filter (fun k => k < i1)).max' hne2 with hj1def
  have hj1 : j1 ∈ T ∧ j1 < i1 := Finset.mem_filter.1 (Finset.max'_mem _ _)
  have hj1max : ∀ k ∈ T, k < i1 → k ≤ j1 := fun k hk h =>
    Finset.le_max' _ k (Finset.mem_filter.2 ⟨hk, h⟩)
  have hj0j1 : j0 ≤ j1 := hj1max j0 hj0T hi1.2
  have hi1m := (hS i1 hi1.1).1
  have P1 : PL G (x 0) (seg x 0 j1) (x j1) := PL_seg x m hadj (Nat.zero_le _) (by omega)
  have P2 : PL G (x j1) [x j1, x m] (x m) := PL.edge (hT j1 hj1.1).2
  have P3 : PL G (x m) (seg x (i1+1) m).reverse (x (i1+1)) :=
    (PL_seg x m hadj (by omega) le_rfl).reverse
  have F := (P1.append P2).append P3
  have hnd1 : (seg x 0 j1 ++ [x j1, x m].tail).Nodup := by
    refine nodup_append_tail (nodup_seg x m hinj (by omega)) ?_ P2 ?_
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      intro he; have := hinj _ _ (by omega) le_rfl he; omega
    · intro v hv hv2
      obtain ⟨k, hk1, hk2, rfl⟩ := (mem_seg x).1 hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with he | he
      · exact he
      · have := hinj _ _ (by omega) le_rfl he; omega
  have hnd2 : (seg x 0 j1 ++ [x j1, x m].tail ++ (seg x (i1+1) m).reverse.tail).Nodup := by
    refine nodup_append_tail hnd1 (List.nodup_reverse.2 (nodup_seg x m hinj le_rfl)) P3 ?_
    intro v hv hvs
    obtain ⟨k, hk1, hk2, rfl⟩ := (mem_seg x).1 (List.mem_reverse.1 hvs)
    rcases mem_append_tail hv with hv | hv
    · obtain ⟨k', hk1', hk2', he⟩ := (mem_seg x).1 hv
      have := hinj _ _ (by omega) (by omega) he; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with he | he
      · have := hinj _ _ (by omega) (by omega) he; omega
      · exact he
  have hsub : S ∪ T ⊆ Finset.range (j1 + 1) ∪ Finset.Ico i1 m := by
    intro k hk
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    rcases Finset.mem_union.1 hk with hk | hk
    · have := (hS k hk).1
      rcases Nat.lt_or_ge j1 k with h | h
      · have := hi1min k hk (by omega); right; omega
      · left; omega
    · have := (hT k hk).1
      rcases Nat.lt_or_ge k i1 with h | h
      · have := hj1max k hk h; left; omega
      · right; omega
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 hdisj), Finset.card_range,
    Nat.card_Ico] at hc
  have hl1 := length_append_tail (L := seg x 0 j1) P2.length_pos
  have hl2 := length_append_tail (L := seg x 0 j1 ++ [x j1, x m].tail) P3.length_pos
  rw [length_seg] at hl1
  rw [List.length_reverse, length_seg] at hl2
  simp only [List.length_cons, List.length_nil] at hl1
  obtain ⟨y, c, hcyc, hcl⟩ := cycle_of_PL F (hS i1 hi1.1).2.symm hnd2 (by omega)
  exact ⟨y, c, hcyc, by omega⟩

/-- Bondy-type lemma: a path `x 0, ..., x m` in a 2-connected graph, with no crossing pair of
end chords, yields a cycle of length at least `|S| + |T|`. -/
private lemma long_cycle (hinj : ∀ i j, i ≤ m → j ≤ m → x i = x j → i = j)
    (hadj : ∀ i, i < m → G.Adj (x i) (x (i+1)))
    (hconn : ∀ v a b : V, a ≠ v → b ≠ v → ∃ p : G.Walk a b, v ∉ p.support)
    {S T : Finset ℕ} (hS : ∀ k ∈ S, k < m ∧ G.Adj (x 0) (x (k+1)))
    (hT : ∀ k ∈ T, k < m ∧ G.Adj (x k) (x m)) (hdisj : ∀ k ∈ S, k ∉ T)
    (hS1 : 1 ≤ S.card) (hT1 : 1 ≤ T.card) (h3 : 3 ≤ S.card + T.card) :
    ∃ (y : V) (c : G.Walk y y), c.IsCycle ∧ S.card + T.card ≤ c.length := by
  by_cases h : ∃ j ∈ T, ∃ i ∈ S, j < i
  · exact case_two x m hinj hadj hS hT hdisj h h3
  · have hsep : ∀ i ∈ S, ∀ j ∈ T, i < j := by
      intro i hi j hj
      rcases Nat.lt_trichotomy i j with h' | h' | h'
      · exact h'
      · subst h'; exact absurd hj (hdisj i hi)
      · exact absurd ⟨j, hj, i, hi, h'⟩ h
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨u, w, L, hI⟩ := chain_base x m hinj hadj hconn hS hT hsep hSne hTne
    exact chain_iter x m hinj hadj hconn hT h3 hTne _ u w L rfl hI


/-! Longest paths (adapted from philipsaint's proof of Dirac's Hamiltonicity theorem). -/

private def Cyc (G : SimpleGraph V) (c : List V) : Prop :=
  c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b

private lemma rot {c : List V} (hc : Cyc G c) {q : V} (hq : q ∈ c) :
    ∃ c' : List V, c'.Perm c ∧ c'.IsChain G.Adj ∧ c'.head? = some q := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hq
  refine ⟨(q :: B) ++ A, List.perm_append_comm, ?_, by simp⟩
  obtain ⟨hch, hcl⟩ := hc
  rw [List.isChain_append] at hch
  refine List.isChain_append.2 ⟨hch.2.1, hch.1, ?_⟩
  intro x hx y hy
  apply hcl
  · rw [List.getLast?_append]
    have : (q :: B).getLast? = some x := hx
    simp [this]
  · rw [List.head?_append, hy]
    rfl

private lemma getD_zero (l : List V) (hl : l ≠ []) (d : V) : l.getD 0 d = l.head hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl

private lemma getD_last (l : List V) (hl : l ≠ []) (d : V) : l.getD (l.length - 1) d = l.getLast hl := by
  rw [List.getLast_eq_getElem, List.getD_eq_getElem]

private theorem dirac_core [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (d : ℕ) (hd : 2 ≤ d)
    (h3 : 3 ≤ Fintype.card V)
    (hconn : ∀ v a b : V, a ≠ v → b ≠ v → ∃ p : G.Walk a b, v ∉ p.support)
    (hreach : ∀ a b : V, G.Reachable a b) (hdeg : ∀ v, d ≤ G.degree v) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ min (Fintype.card V) (2 * d) ≤ c.length := by
  classical
  set n := Fintype.card V with hn
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let PP : ℕ → Prop := fun k => ∃ l : List V, (l.Nodup ∧ l.IsChain G.Adj) ∧ l.length = k
  have h1 : PP 1 := ⟨[v0], ⟨by simp, List.isChain_singleton _⟩, rfl⟩
  set M := Nat.findGreatest PP n
  obtain ⟨l, ⟨hlnd, hlch⟩, hlM⟩ : PP M := Nat.findGreatest_spec (by omega) h1
  have hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ M :=
    fun l' h1 h2 => Nat.le_findGreatest h1.length_le_card ⟨l', ⟨h1, h2⟩, rfl⟩
  have hM1 : 1 ≤ M := Nat.le_findGreatest (by omega) h1
  have hl_ne : l ≠ [] := by
    rintro rfl
    simp at hlM
    omega
  set q0 := l.head hl_ne
  set z := l.getLast hl_ne
  have hmn : l.length ≤ n := hlnd.length_le_card
  have ext_head : ∀ y, G.Adj q0 y → y ∈ l := by
    intro y hy
    by_contra hyl
    have := hmax (y :: l) (List.nodup_cons.2 ⟨hyl, hlnd⟩)
      (List.IsChain.cons_of_ne_nil hl_ne hlch ((hy).symm))
    simp at this
    omega
  have ext_last : ∀ y, G.Adj z y → y ∈ l := by
    intro y hy
    by_contra hyl
    have hch : (l ++ [y]).IsChain G.Adj := by
      refine List.isChain_append.2 ⟨hlch, List.isChain_singleton _, ?_⟩
      intro x hx y' hy'
      rw [List.getLast?_eq_some_getLast hl_ne] at hx
      simp at hx hy'
      subst hx hy'
      exact hy
    have hnd : (l ++ [y]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hlnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      rintro rfl
      exact hyl ha
    have := hmax _ hnd hch
    simp at this
    omega
  set m := l.length with hm
  have hq0 : l.getD 0 q0 = q0 := getD_zero l hl_ne q0
  have hz : l.getD (m - 1) q0 = z := getD_last l hl_ne q0
  let S := (Finset.range (m - 1)).filter (fun j => G.Adj q0 (l.getD (j + 1) q0))
  let T := (Finset.range (m - 1)).filter (fun j => G.Adj (l.getD j q0) z)
  have hS : G.degree q0 ≤ S.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := S)
      (f := fun j => l.getD (j + 1) q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_head y hy)
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hq0]
    rw [Finset.mem_image]
    refine ⟨k - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
      exact hy
    · rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
  have hT : G.degree z ≤ T.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := T)
      (f := fun j => l.getD j q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_last y hy)
    have hkm : k ≠ m - 1 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hz]
    rw [Finset.mem_image]
    refine ⟨k, ?_, List.getD_eq_getElem _ _ hk⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ hk]
    exact (hy).symm
  have hdq := hdeg q0
  have hdz := hdeg z
  by_cases hcross : ∃ j, j ∈ S ∧ j ∈ T
  · obtain ⟨j, hjS, hjT⟩ := hcross
    rw [Finset.mem_filter, Finset.mem_range] at hjS hjT
    obtain ⟨hjm, hA⟩ := hjS
    obtain ⟨-, hB⟩ := hjT
    set c := l.take (j + 1) ++ (l.drop (j + 1)).reverse with hcdef
    have hperm : c.Perm l := by
      have := (List.Perm.append_left (l.take (j + 1)) (List.reverse_perm (l.drop (j + 1))))
      rw [List.take_append_drop] at this
      exact this
    have hcnd : c.Nodup := hperm.nodup_iff.mpr hlnd
    have hj1 : j < m := by omega
    have hj2 : j + 1 < m := by omega
    have e1 : (l.take (j + 1)).getLast? = some (l.getD j q0) := by
      rw [List.getLast?_take, List.getD_eq_getElem _ _ hj1]
      simp [List.getElem?_eq_getElem hj1]
    have e2 : (l.drop (j + 1)).reverse.head? = some z := by
      rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega),
        List.getLast?_eq_some_getLast hl_ne]
    have e3 : c.getLast? = some (l.getD (j + 1) q0) := by
      rw [hcdef, List.getLast?_append, List.getLast?_reverse, List.head?_drop,
        List.getElem?_eq_getElem hj2, List.getD_eq_getElem _ _ hj2]
      rfl
    have e4 : c.head? = some q0 := by
      rw [hcdef, List.head?_append, List.head?_take]
      simp [List.head?_eq_some_head hl_ne, q0]
    have hchain : c.IsChain G.Adj := by
      refine List.isChain_append.2 ⟨hlch.take _, ?_, ?_⟩
      · rw [List.isChain_reverse]
        exact (hlch.drop _).imp (fun a b h => h.symm)
      · intro x hx y hy
        rw [e1] at hx
        rw [e2] at hy
        simp at hx hy
        subst hx hy
        exact hB
    have hcyc : Cyc G c := by
      refine ⟨hchain, ?_⟩
      intro a ha b hb
      rw [e3] at ha
      rw [e4] at hb
      simp at ha hb
      subst ha hb
      exact (hA).symm
    have hall : ∀ w, w ∈ l := by
      intro w
      by_contra hw
      obtain ⟨p⟩ := hreach q0 w
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x ∈ l} (List.head_mem hl_ne) hw
      have hqc : d.fst ∈ c := hperm.mem_iff.mpr hd1
      obtain ⟨c', hc'p, hc'ch, hc'h⟩ := rot hcyc hqc
      have hnd' : (d.snd :: c').Nodup := by
        refine List.nodup_cons.2 ⟨?_, (hc'p.trans hperm).nodup_iff.mpr hlnd⟩
        intro hmem
        exact hd2 ((hc'p.trans hperm).mem_iff.mp hmem)
      have hch' : (d.snd :: c').IsChain G.Adj := by
        refine List.isChain_cons.2 ⟨?_, hc'ch⟩
        intro y hy
        rw [hc'h] at hy
        simp at hy
        subst hy
        exact (d.adj).symm
      have := hmax _ hnd' hch'
      rw [List.length_cons, (hc'p.trans hperm).length_eq] at this
      omega
    have hmn' : m = n := by
      have h1 : l.toFinset = Finset.univ := by
        ext w
        simp [hall w]
      have h2 := List.toFinset_card_of_nodup hlnd
      rw [h1, Finset.card_univ] at h2
      omega
    have hclen : c.length = n := by rw [hperm.length_eq]; exact hmn'
    obtain ⟨y, w, hw, hwl⟩ := cycle_of_PL (G := G) ⟨hchain, e4, e3⟩ hA.symm hcnd (by omega)
    exact ⟨y, w, hw, by rw [hwl, hclen]; exact min_le_left _ _⟩
  · push Not at hcross
    let x : ℕ → V := fun k => l.getD k q0
    have hinj : ∀ i j, i ≤ m - 1 → j ≤ m - 1 → x i = x j → i = j := by
      intro i j hi hj he
      simp only [x] at he
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
      exact (hlnd.getElem_inj_iff).1 he
    have hadj : ∀ i, i < m - 1 → G.Adj (x i) (x (i+1)) := by
      intro i hi
      simp only [x]
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact List.isChain_iff_getElem.1 hlch i (by omega)
    have hx0 : x 0 = q0 := hq0
    have hxm : x (m - 1) = z := hz
    have hS' : ∀ k ∈ S, k < m - 1 ∧ G.Adj (x 0) (x (k+1)) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨hk.1, by rw [hx0]; exact hk.2⟩
    have hT' : ∀ k ∈ T, k < m - 1 ∧ G.Adj (x k) (x (m - 1)) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨hk.1, by rw [hxm]; exact hk.2⟩
    obtain ⟨y, w, hw, hwl⟩ := long_cycle x (m - 1) hinj hadj hconn hS' hT'
      (fun k hk hkT => hcross k hk hkT) (by omega) (by omega) (by omega)
    exact ⟨y, w, hw, le_trans (min_le_right _ _) (by omega)⟩

section Regular

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {k : ℕ}

omit [DecidableEq V] in
private lemma neighbor_card (hr : G.IsRegularOfDegree k) (v : V) :
    (G.neighborFinset v).card = k := by
  rw [card_neighborFinset_eq_degree, hr v]

/-- A nonempty side separated by one vertex has at least `k` vertices. At equality every
vertex on that side is adjacent to the separating vertex. -/
private lemma side_degree (hr : G.IsRegularOfDegree k) (v : V) (S : Finset V)
    (hv : v ∉ S) (hS : ∀ x ∈ S, ∀ y, G.Adj x y → y = v ∨ y ∈ S) (hSn : S.Nonempty) :
    k ≤ S.card ∧ (S.card = k → ∀ x ∈ S, G.Adj x v) := by
  have bound (x : V) (hx : x ∈ S) :
      G.neighborFinset x ⊆ (insert v S).erase x := by
    intro y hy
    have e := (G.mem_neighborFinset x y).mp hy
    exact Finset.mem_erase.mpr ⟨e.ne.symm, Finset.mem_insert.mpr (hS x hx y e)⟩
  have size (x : V) (hx : x ∈ S) : ((insert v S).erase x).card = S.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hx), Finset.card_insert_of_notMem hv]
    simp
  obtain ⟨a, ha⟩ := hSn
  refine ⟨?_, ?_⟩
  · have := Finset.card_le_card (bound a ha)
    rwa [neighbor_card hr, size a ha] at this
  · intro hs x hx
    have eq := Finset.eq_of_subset_of_card_le (bound x hx) (by rw [size x hx, hs, neighbor_card hr])
    apply (G.mem_neighborFinset x v).mp
    rw [eq, Finset.mem_erase]
    exact ⟨fun h => hv (h.symm ▸ hx), Finset.mem_insert_self _ _⟩

private lemma no_cut_vertex (hr : G.IsRegularOfDegree k) (hc : G.Connected)
    (hn : Fintype.card V ≤ 2 * k + 2) (v a b : V) (ha : a ≠ v) (hb : b ≠ v) :
    ∃ p : G.Walk a b, v ∉ p.support := by
  classical
  by_contra hab
  let A := Finset.univ.filter (fun x => ∃ p : G.Walk a x, v ∉ p.support)
  let B := (insert v A)ᶜ
  have mem_A (x : V) : x ∈ A ↔ ∃ p : G.Walk a x, v ∉ p.support := by simp [A]
  have hAv : v ∉ A := by
    intro h
    obtain ⟨p, hp⟩ := (mem_A _).mp h
    exact hp p.end_mem_support
  have hBv : v ∉ B := by simp [B]
  have haA : a ∈ A := (mem_A _).mpr ⟨Walk.nil, by simpa using ha.symm⟩
  have hbB : b ∈ B := by simpa [B, hb, mem_A] using hab
  have closedA (x : V) (hx : x ∈ A) (y : V) (hxy : G.Adj x y) : y = v ∨ y ∈ A := by
    by_cases hyv : y = v
    · exact Or.inl hyv
    · obtain ⟨p, hp⟩ := (mem_A _).mp hx
      exact Or.inr ((mem_A _).mpr ⟨p.concat hxy, by simp [Walk.support_concat, hp, Ne.symm hyv]⟩)
  have closedB (x : V) (hx : x ∈ B) (y : V) (hxy : G.Adj x y) : y = v ∨ y ∈ B := by
    by_cases hyv : y = v
    · exact Or.inl hyv
    · apply Or.inr
      simp only [B, Finset.mem_compl, Finset.mem_insert, not_or]
      refine ⟨hyv, ?_⟩
      intro hy
      rcases closedA y hy x hxy.symm with rfl | hxA
      · exact hBv hx
      · exact (Finset.mem_compl.mp hx) (Finset.mem_insert_of_mem hxA)
  obtain ⟨hAk, hAeq⟩ := side_degree hr v A hAv closedA ⟨a, haA⟩
  obtain ⟨hBk, hBeq⟩ := side_degree hr v B hBv closedB ⟨b, hbB⟩
  have hs : A.card + B.card + 1 = Fintype.card V := by
    have := Finset.card_add_card_compl (insert v A)
    change (insert v A).card + B.card = Fintype.card V at this
    rw [Finset.card_insert_of_notMem hAv] at this
    omega
  have contradiction (S : Finset V) (hS : S.card = k)
      (hsat : ∀ x ∈ S, G.Adj x v) (hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y = v ∨ y ∈ S)
      (t : V) (ht : t ∉ S) (htv : t ≠ v) : False := by
    have hNv : S = G.neighborFinset v := Finset.eq_of_subset_of_card_le
      (fun x hx => (G.mem_neighborFinset v x).mpr (hsat x hx).symm)
      (by rw [neighbor_card hr, hS])
    obtain ⟨p⟩ := hc v t
    obtain ⟨d, -, hd₁, hd₂⟩ := p.exists_boundary_dart {x | x ∈ insert v S}
      (Finset.mem_insert_self _ _) (by simpa using ⟨htv, ht⟩)
    change d.fst ∈ insert v S at hd₁
    change d.snd ∉ insert v S at hd₂
    apply hd₂
    rcases Finset.mem_insert.mp hd₁ with e | e
    · apply Finset.mem_insert_of_mem
      rw [hNv]
      exact (G.mem_neighborFinset _ _).mpr (e ▸ d.adj)
    · exact Finset.mem_insert.mpr (hclosed _ e _ d.adj)
  by_cases he : A.card = k
  · exact contradiction A he (hAeq he) closedA b
      (fun h => (Finset.mem_compl.mp hbB) (Finset.mem_insert_of_mem h)) hb
  · have he' : B.card = k := by omega
    exact contradiction B he' (hBeq he') closedB a
      (fun h => (Finset.mem_compl.mp h) (Finset.mem_insert_of_mem haA))
      (fun h => hAv (h ▸ haA))

end Regular

section Cycle

variable {m : ℕ} [NeZero m] {x : ZMod m → V}

/-- An indexed cycle with the maximum possible length. -/
private structure LongestCycle (G : SimpleGraph V) (x : ZMod m → V) : Prop where
  three_le : 3 ≤ m
  injective : Function.Injective x
  next_adj : ∀ i, G.Adj (x i) (x (i + 1))
  maximal : ∀ {a : V} (w : G.Walk a a), w.IsCycle → w.length ≤ m

private lemma PL.join {a b c d : V} {L M : List V} (hL : PL G a L b) (hM : PL G c M d)
    (e : G.Adj b c) : PL G a (L ++ M) d := by
  refine ⟨List.isChain_append.mpr ⟨hL.1, hM.1, ?_⟩, ?_, ?_⟩
  · intro y hy z hz
    rw [hL.2.2, Option.mem_def, Option.some.injEq] at hy
    rw [hM.2.1, Option.mem_def, Option.some.injEq] at hz
    simpa [hy, hz] using e
  · simp [List.head?_append, hL.2.1]
  · simp [List.getLast?_append, hM.2.2]

private lemma nodup_join {L M : List V} (hL : L.Nodup) (hM : M.Nodup)
    (hd : ∀ v ∈ L, v ∉ M) : (L ++ M).Nodup := by
  refine List.nodup_append.mpr ⟨hL, hM, ?_⟩
  rintro a ha _ hb rfl
  exact hd a ha hb

omit [NeZero m] in
private lemma cast_sub_add_zero {d : ℕ} (hd : d ≤ m) :
    ((m - d : ℕ) : ZMod m) + (d : ZMod m) = 0 := by
  rw [← Nat.cast_add, Nat.sub_add_cancel hd, ZMod.natCast_self]

omit [NeZero m] in
private lemma rotate_inj (C : LongestCycle G x) (t : ZMod m) :
    ∀ i j : ℕ, i ≤ m - 1 → j ≤ m - 1 → x (t + i) = x (t + j) → i = j := by
  intro i j hi hj e
  have ec : (i : ZMod m) = (j : ZMod m) := add_left_cancel (C.injective e)
  have hm := C.three_le
  have ev := congrArg ZMod.val ec
  rwa [ZMod.val_natCast_of_lt (n := m) (a := i) (by omega),
    ZMod.val_natCast_of_lt (n := m) (a := j) (by omega)] at ev

omit [NeZero m] in
private lemma rotate_adj (C : LongestCycle G x) (t : ZMod m) (i : ℕ) :
    G.Adj (x (t + i)) (x (t + ((i + 1 : ℕ) : ZMod m))) := by
  simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using C.next_adj (t + i)

/-- Replacing the two edges following the contacts by a path through outside vertices gives
a path joining the two successors and visiting the entire cycle. -/
private lemma splice_path (C : LongestCycle G x) {i j : ZMod m} (hij : i ≠ j)
    {a b : V} {L : List V} (hL : PL G a L b) (hLn : L.Nodup)
    (hOut : ∀ v ∈ L, v ∉ Set.range x) (hja : G.Adj (x j) a) (hbi : G.Adj b (x i)) :
    ∃ P : List V, PL G (x (i + 1)) P (x (j + 1)) ∧ P.Nodup ∧
      P.length = m + L.length ∧ (∀ v ∈ P, v ∈ Set.range x ∨ v ∈ L) := by
  have hm := C.three_le
  let t := i + 1
  let q := (j - t).val
  let y (s : ℕ) := x (t + s)
  have eqj : t + (q : ZMod m) = j := by
    simp [q, add_comm t]
  have eqi : t + ((m - 1 : ℕ) : ZMod m) = i := by
    rw [show t + ((m - 1 : ℕ) : ZMod m) = i + (((m - 1 : ℕ) : ZMod m) + 1) by
      dsimp [t]; abel]
    have e : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
      simpa only [Nat.cast_one] using cast_sub_add_zero (m := m) (d := 1) (by omega)
    rw [e, add_zero]
  have hq : q < m - 1 := by
    have := ZMod.val_lt (j - t)
    change q < m at this
    by_contra! h
    have e : q = m - 1 := by omega
    rw [e, eqi] at eqj
    exact hij eqj
  have hy0 : y 0 = x (i + 1) := by simp [y, t]
  have hyq : y q = x j := congrArg x eqj
  have hyl : y (m - 1) = x i := congrArg x eqi
  have hyq' : y (q + 1) = x (j + 1) := by simp [y, ← add_assoc, eqj]
  have hyAdj (s : ℕ) (_ : s < m - 1) := rotate_adj C t s
  have left : PL G (x (i + 1)) (seg y 0 q) (x j) := by
    simpa only [hy0, hyq] using PL_seg y (m - 1) hyAdj (Nat.zero_le q) hq.le
  have right : PL G (x i) (seg y (q + 1) (m - 1)).reverse (x (j + 1)) := by
    simpa only [hyl, hyq'] using (PL_seg y (m - 1) hyAdj (by omega : q + 1 ≤ m - 1) le_rfl).reverse
  have inCycle (p r : ℕ) {v : V} (h : v ∈ seg y p r) : v ∈ Set.range x := by
    obtain ⟨s, -, -, rfl⟩ := (mem_seg _).mp h
    exact ⟨t + s, rfl⟩
  refine ⟨(seg y 0 q ++ L) ++ (seg y (q + 1) (m - 1)).reverse,
    (left.join hL hja).join right hbi, ?_, ?_, ?_⟩
  · apply nodup_join
      (nodup_join (nodup_seg y (m - 1) (rotate_inj C t) hq.le) hLn
        (fun v hv hl => hOut v hl (inCycle _ _ hv)))
      (List.nodup_reverse.mpr (nodup_seg y (m - 1) (rotate_inj C t) le_rfl))
    intro v hv hr
    rw [List.mem_reverse] at hr
    rcases List.mem_append.mp hv with hl | hvl
    · obtain ⟨s, -, hs, es⟩ := (mem_seg _).mp hl
      obtain ⟨r, hr₁, hr₂, er⟩ := (mem_seg _).mp hr
      have := rotate_inj C t s r (by omega) hr₂ (es.trans er.symm)
      omega
    · exact hOut v hvl (inCycle _ _ hr)
  · simp only [List.length_append, List.length_reverse, length_seg]
    omega
  · intro v hv
    simp only [List.mem_append, List.mem_reverse] at hv
    rcases hv with (hl | hLmem) | hr
    · exact Or.inl (inCycle _ _ hl)
    · exact Or.inr hLmem
    · exact Or.inl (inCycle _ _ hr)

omit [NeZero m] in
/-- Two consecutive edges of the cycle can be replaced by a three-edge path through two
outside vertices to produce a longer cycle. -/
private lemma no_gap_two (C : LongestCycle G x) (i : ZMod m)
    {u v : V} (hu : u ∉ Set.range x) (hv : v ∉ Set.range x)
    (hi : G.Adj (x i) u) (huv : G.Adj u v) (hj : G.Adj v (x (i + 2))) : False := by
  have hm := C.three_le
  let t := i + 2
  let y (s : ℕ) := x (t + s)
  have hy0 : y 0 = x (i + 2) := by simp [y, t]
  have hyl : y (m - 2) = x i := by
    unfold y t
    have e : ((m - 2 : ℕ) : ZMod m) + 2 = 0 := by
      simpa only [Nat.cast_ofNat] using cast_sub_add_zero (m := m) (d := 2) (by omega)
    rw [add_assoc, add_comm (2 : ZMod m), e, add_zero]
  have arc : PL G (x (i + 2)) (seg y 0 (m - 2)) (x i) := by
    simpa only [hy0, hyl] using
      PL_seg y (m - 1) (fun s _ => rotate_adj C t s) (Nat.zero_le (m - 2)) (by omega)
  have hnn : (seg y 0 (m - 2) ++ [u, v]).Nodup := by
    refine nodup_join (nodup_seg y (m - 1) (rotate_inj C t) (by omega))
      (by simp [huv.ne]) ?_
    intro z hz hmem
    obtain ⟨s, -, -, rfl⟩ := (mem_seg _).mp hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with e | e
    · exact hu ⟨t + s, e⟩
    · exact hv ⟨t + s, e⟩
  have hlen : (seg y 0 (m - 2) ++ [u, v]).length = m + 1 := by
    simp only [List.length_append, length_seg, List.length_cons, List.length_nil]
    omega
  obtain ⟨_, w, hw, hwl⟩ := cycle_of_PL (arc.join (PL.edge huv) hi) hj hnn (by omega)
  have := C.maximal w hw
  omega

omit [NeZero m] in
private lemma two_ne_zero_mod (hm : 3 ≤ m) : (2 : ZMod m) ≠ 0 := by
  intro h
  have h' := congrArg ZMod.val h
  change ((2 : ℕ) : ZMod m).val = (0 : ZMod m).val at h'
  rw [ZMod.val_natCast_of_lt (by omega : 2 < m), ZMod.val_zero] at h'
  omega

end Cycle

section Attachments

variable {m : ℕ} [NeZero m] {x : ZMod m → V}

private def OutsideConnection (G : SimpleGraph V) (x : ZMod m → V) (i j : ZMod m) : Prop :=
  ∃ (L : List V) (a b : V), PL G a L b ∧ L.Nodup ∧ (∀ v ∈ L, v ∉ Set.range x) ∧
    G.Adj (x i) a ∧ G.Adj b (x j)

omit [NeZero m] in
private lemma outside_single {i j : ZMod m} {u : V} (hu : u ∉ Set.range x)
    (hi : G.Adj (x i) u) (hj : G.Adj (x j) u) : OutsideConnection G x i j :=
  ⟨[u], u, u, PL.single u, by simp, by simpa using hu, hi, hj.symm⟩

omit [NeZero m] in
private lemma outside_edge {i j : ZMod m} {u v : V} (hu : u ∉ Set.range x)
    (hv : v ∉ Set.range x) (hi : G.Adj (x i) u) (hj : G.Adj (x j) v) (e : G.Adj u v) :
    OutsideConnection G x i j := by
  refine ⟨[u,v], u, v, PL.edge e, by simp [e.ne], ?_, hi, hj.symm⟩
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact hu
  · exact hv

/-- The successors of the contacts of a connected set off a longest cycle are independent. -/
private lemma successors_independent (C : LongestCycle G x) {A : Finset (ZMod m)}
    (hconn : ∀ i ∈ A, ∀ j ∈ A, OutsideConnection G x i j)
    {i j : ZMod m} (hi : i ∈ A) (hj : j ∈ A) : ¬ G.Adj (x (i + 1)) (x (j + 1)) := by
  intro e
  have hij : i ≠ j := by
    rintro rfl
    exact G.irrefl e
  obtain ⟨L, a, b, hL, hLn, hout, hja, hbi⟩ := hconn j hj i hi
  obtain ⟨P, hP, hPn, hlen, -⟩ := splice_path C hij hL hLn hout hja hbi
  have := hL.length_pos
  have := C.three_le
  obtain ⟨_, w, hw, hwl⟩ := cycle_of_PL hP e.symm hPn (by omega)
  have := C.maximal w hw
  omega

private lemma next_not_contact (C : LongestCycle G x) {A : Finset (ZMod m)}
    (hconn : ∀ i ∈ A, ∀ j ∈ A, OutsideConnection G x i j)
    {i : ZMod m} (hi : i ∈ A) : i + 1 ∉ A :=
  fun hj => successors_independent C hconn hi hj (C.next_adj (i + 1))

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}

private def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (x : ZMod m → V) (u : V) :
    Finset (ZMod m) :=
  Finset.univ.filter (fun i => G.Adj (x i) u)

omit [Fintype V] [DecidableEq V] in
private lemma mem_contacts {u : V} {i : ZMod m} : i ∈ contacts G x u ↔ G.Adj (x i) u := by
  simp [contacts]

private lemma contacts_card (hr : G.IsRegularOfDegree k) (hinj : Function.Injective x) (u : V)
    {D : Finset V} (hD : ∀ v, v ∈ D ↔ G.Adj u v ∧ v ∉ Set.range x) :
    (contacts G x u).card = k - D.card := by
  have e : (contacts G x u).image x = G.neighborFinset u \ D := by
    ext v
    rw [Finset.mem_image, Finset.mem_sdiff, G.mem_neighborFinset, hD]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(mem_contacts.mp hi).symm, fun h => h.2 ⟨i, rfl⟩⟩
    · rintro ⟨hv, h⟩
      obtain ⟨i, rfl⟩ : v ∈ Set.range x := by
        by_contra h'
        exact h ⟨hv, h'⟩
      exact ⟨i, mem_contacts.mpr hv.symm, rfl⟩
  rw [← Finset.card_image_of_injective _ hinj, e, Finset.card_sdiff_of_subset, neighbor_card hr]
  intro v hv
  exact (G.mem_neighborFinset _ _).mpr ((hD v).mp hv).1

private def successors (A : Finset (ZMod m)) (x : ZMod m → V) : Finset V :=
  A.image (fun i => x (i + 1))

omit [NeZero m] [Fintype V] [DecidableRel G.Adj] in
private lemma successors_card (C : LongestCycle G x) (A : Finset (ZMod m)) :
    (successors A x).card = A.card :=
  Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel (C.injective h))

omit [Fintype V] [DecidableRel G.Adj] in
private lemma insert_successors_independent (C : LongestCycle G x) {A : Finset (ZMod m)}
    (hconn : ∀ i ∈ A, ∀ j ∈ A, OutsideConnection G x i j) {u : V}
    (hu : ∀ i, G.Adj (x i) u → i ∈ A) :
    ∀ a ∈ insert u (successors A x), ∀ b ∈ insert u (successors A x), ¬ G.Adj a b := by
  have hno (i : ZMod m) (hi : i ∈ A) : ¬ G.Adj (x (i + 1)) u :=
    fun e => next_not_contact C hconn hi (hu _ e)
  intro a ha b hb e
  rcases Finset.mem_insert.mp ha with rfl | ha
  · rcases Finset.mem_insert.mp hb with rfl | hb
    · exact G.irrefl e
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      exact hno j hj e.symm
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hno i hi e
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      exact successors_independent C hconn hi hj e

end Attachments

section Balance

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}

/-- An independent set of at least half the vertices at the degree bound forces a balanced
bipartition. -/
private lemma independent_half (hr : G.IsRegularOfDegree k) (hk : 0 < k)
    (hn : Fintype.card V ≤ 2 * k + 2) (S : Finset V) (hs : k + 1 ≤ S.card)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) :
    S.card = k + 1 ∧ Sᶜ.card = k + 1 ∧ ∀ u ∉ S, G.neighborFinset u ⊆ S := by
  classical
  have hLeft (a : V) (ha : a ∈ S) : Sᶜ.bipartiteAbove G.Adj a = G.neighborFinset a := by
    ext b
    rw [Finset.mem_bipartiteAbove, mem_neighborFinset, Finset.mem_compl]
    exact ⟨And.right, fun e => ⟨fun hb => hS a ha b hb e, e⟩⟩
  have hsub (b : V) : S.bipartiteBelow G.Adj b ⊆ G.neighborFinset b := by
    intro a ha
    exact (G.mem_neighborFinset b a).mpr (((Finset.mem_bipartiteBelow G.Adj).mp ha).2).symm
  have hRight (b : V) (_ : b ∈ Sᶜ) : (S.bipartiteBelow G.Adj b).card ≤ k := by
    rw [← neighbor_card hr b]
    exact Finset.card_le_card (hsub b)
  have hsum : S.card * k = ∑ b ∈ Sᶜ, (S.bipartiteBelow G.Adj b).card := by
    rw [← Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    rw [Finset.sum_congr rfl (fun a ha => by rw [hLeft a ha, neighbor_card hr])]
    simp
  have hsum_le : (∑ b ∈ Sᶜ, (S.bipartiteBelow G.Adj b).card) ≤ Sᶜ.card * k := by
    simpa using Finset.sum_le_sum hRight
  have hsle : S.card ≤ Sᶜ.card := by
    apply Nat.le_of_mul_le_mul_left _ hk
    simpa [Nat.mul_comm] using hsum_le.trans' hsum.le
  have htotal := Finset.card_add_card_compl S
  have hSc : S.card = k + 1 := by omega
  have hTc : Sᶜ.card = k + 1 := by omega
  have hsat : ∀ b ∈ Sᶜ, (S.bipartiteBelow G.Adj b).card = k := by
    apply (Finset.sum_eq_sum_iff_of_le hRight).mp
    rw [← hsum, hSc]
    simp [hTc]
  refine ⟨hSc, hTc, ?_⟩
  intro u hu
  have e := Finset.eq_of_subset_of_card_le (hsub u)
    (by rw [hsat u (Finset.mem_compl.mpr hu), neighbor_card hr])
  rw [← e]
  exact Finset.filter_subset _ _

end Balance

section Outside

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k m : ℕ} [NeZero m]
variable {x : ZMod m → V}

private def cycleVertices (x : ZMod m → V) : Finset V := Finset.univ.image x

omit [Fintype V] in
private lemma mem_cycleVertices {v : V} : v ∈ cycleVertices x ↔ v ∈ Set.range x := by
  simp [cycleVertices, Finset.mem_image]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma card_cycleVertices (C : LongestCycle G x) : (cycleVertices x).card = m := by
  rw [cycleVertices, Finset.card_image_of_injective _ C.injective, Finset.card_univ, ZMod.card]

/-- If an outside vertex has all its neighbors on the cycle, the independent set formed
with its neighbors' successors forces bipartiteness. The two outside vertices can then
be inserted at two edges of the cycle. -/
private lemma isolated_outside (C : LongestCycle G x) (hr : G.IsRegularOfDegree k) (hk : 2 ≤ k)
    (hn : Fintype.card V ≤ 2 * k + 2) {u : V} (hu : u ∉ Set.range x)
    (hiso : ∀ v, G.Adj u v → v ∈ Set.range x) : False := by
  classical
  let A := contacts G x u
  let T := successors A x
  let S := insert u T
  have hA : A.card = k := by
    have hD (v : V) : v ∈ (∅ : Finset V) ↔ G.Adj u v ∧ v ∉ Set.range x := by
      exact ⟨fun h => (Finset.notMem_empty _ h).elim, fun h => (h.2 (hiso v h.1)).elim⟩
    simpa [A] using contacts_card hr C.injective u hD
  have hconn (i : ZMod m) (hi : i ∈ A) (j : ZMod m) (hj : j ∈ A) :
      OutsideConnection G x i j :=
    outside_single hu (mem_contacts.mp hi) (mem_contacts.mp hj)
  have hTc : T.card = k := (successors_card C A).trans hA
  have hTrange (v : V) (hv : v ∈ T) : v ∈ Set.range x := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨j + 1, rfl⟩
  have huT : u ∉ T := fun h => hu (hTrange u h)
  have hSc : S.card = k + 1 := by
    change (insert u T).card = k + 1
    rw [Finset.card_insert_of_notMem huT, hTc]
  have hInd := insert_successors_independent C hconn (u := u) (fun _ => mem_contacts.mpr)
  obtain ⟨-, hSc', hs⟩ := independent_half hr (by omega) hn S (by omega) hInd
  have hN : Fintype.card V = 2 * k + 2 := by
    rw [← Finset.card_add_card_compl S, hSc, hSc']
    omega
  have htoggle (i : ZMod m) : x (i + 1) ∈ S ↔ x i ∉ S := by
    constructor
    · intro hnext hi
      exact hInd _ hi _ hnext (C.next_adj i)
    · intro hi
      exact hs _ hi ((G.mem_neighborFinset _ _).mpr (C.next_adj i))
  let I := Finset.univ.filter (fun i => x i ∈ S)
  have hI (i : ZMod m) : i ∈ I ↔ x i ∈ S := by simp [I]
  have himage : I.image x = T := by
    ext v
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Finset.mem_insert.mp ((hI _).mp hi) with e | e
      · exact (hu ⟨i, e⟩).elim
      · exact e
    · intro hv
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨j + 1, (hI _).mpr (Finset.mem_insert_of_mem hv), rfl⟩
  have hIc : I.card = k := by
    rw [← Finset.card_image_of_injective _ C.injective, himage, hTc]
  have hshift : I.image (· + 1) = Iᶜ := by
    ext j
    rw [Finset.mem_image, Finset.mem_compl, hI]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact fun e => (htoggle i).mp e ((hI i).mp hi)
    · intro hj
      refine ⟨j - 1, (hI _).mpr ?_, sub_add_cancel _ _⟩
      by_contra h
      apply hj
      simpa only [sub_add_cancel] using (htoggle (j - 1)).mpr h
  have hIc' : Iᶜ.card = k := by
    rw [← hshift, Finset.card_image_of_injective _ (fun _ _ => add_right_cancel), hIc]
  have hm : m = 2 * k := by
    rw [← ZMod.card m, ← Finset.card_add_card_compl I, hIc, hIc']
    omega
  let E := (cycleVertices x)ᶜ
  have huE : u ∈ E := Finset.mem_compl.mpr (fun h => hu (mem_cycleVertices.mp h))
  have hEc : E.card = 2 := by
    have htotal := Finset.card_add_card_compl (cycleVertices x)
    rw [card_cycleVertices C] at htotal
    change m + E.card = Fintype.card V at htotal
    omega
  have hec : (E.erase u).card = 1 := by rw [Finset.card_erase_of_mem huE, hEc]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hec
  have hvE : v ∈ E.erase u := by rw [hv]; exact Finset.mem_singleton_self v
  obtain ⟨hvu, hvE⟩ := Finset.mem_erase.mp hvE
  have hvout : v ∉ Set.range x := fun h => (Finset.mem_compl.mp hvE) (mem_cycleVertices.mpr h)
  have hvS : v ∉ S := fun h => (Finset.mem_insert.mp h).elim hvu (fun e => hvout (hTrange v e))
  have hNv : G.neighborFinset v = T := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hTc, neighbor_card hr])
    intro a ha
    rcases Finset.mem_insert.mp (hs v hvS ha) with rfl | haS
    · exact (hvout (hiso v ((G.mem_neighborFinset _ _).mp ha).symm)).elim
    · exact haS
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
  obtain ⟨P, hP, hPn, hlen, hmem⟩ := splice_path C hij (PL.single u) (by simp)
    (by simpa using hu) (mem_contacts.mp hj) (mem_contacts.mp hi).symm
  have he (r : ZMod m) (hr : r ∈ A) : G.Adj v (x (r + 1)) := by
    apply (G.mem_neighborFinset _ _).mp
    rw [hNv]
    exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
  have hPn' : (P ++ [v]).Nodup := by
    apply nodup_join hPn (by simp)
    intro w hw h
    have heq : w = v := by simpa using h
    subst w
    rcases hmem v hw with h | h
    · exact hvout h
    · exact hvu (by simpa using h)
  have hl' : (P ++ [v]).length = m + 2 := by simp [hlen]
  have := C.three_le
  obtain ⟨_, w, hw, hwl⟩ := cycle_of_PL (hP.join (PL.single v) (he j hj).symm)
    (he i hi) hPn' (by omega)
  have := C.maximal w hw
  omega

/-- If the two outside vertices are adjacent, their contacts must number at least `k`.
Otherwise they have identical contact sets, with at least two intervening cycle vertices
between consecutive contacts. -/
private lemma adjacent_contact_bound (C : LongestCycle G x) (hr : G.IsRegularOfDegree k)
    (hk : 2 ≤ k) (hm : m = 2 * k) {u v : V}
    (hu : u ∉ Set.range x) (hv : v ∉ Set.range x) (e : G.Adj u v)
    (hAu : (contacts G x u).card = k - 1) (hAv : (contacts G x v).card = k - 1)
    (hconn : ∀ i ∈ contacts G x u ∪ contacts G x v, ∀ j ∈ contacts G x u ∪ contacts G x v,
      OutsideConnection G x i j) :
    k ≤ (contacts G x u ∪ contacts G x v).card := by
  classical
  set A := contacts G x u with hAu_def
  set B := contacts G x v with hAv_def
  by_contra! h
  have heq : A ∪ B = A := (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).symm
  have hBA : B ⊆ A := heq ▸ Finset.subset_union_right
  have hAB : A = B := (Finset.eq_of_subset_of_card_le hBA (by omega)).symm
  have vAdj (i : ZMod m) (hi : i ∈ A) : G.Adj (x i) v := by
    apply mem_contacts.mp
    change i ∈ B
    rwa [← hAB]
  have no_one (i : ZMod m) (hi : i ∈ A) : i + 1 ∉ A := by
    intro hnext
    exact next_not_contact C hconn (Finset.mem_union_left B hi) (Finset.mem_union_left B hnext)
  have no_two (i : ZMod m) (hi : i ∈ A) : i + 2 ∉ A := by
    intro hnext
    exact no_gap_two C i hu hv (mem_contacts.mp hi) e (vAdj _ hnext).symm
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hui (j : ZMod m) : u ≠ x j := fun r => hu ⟨j, r.symm⟩
  have hvi (j : ZMod m) : v ≠ x j := fun r => hv ⟨j, r.symm⟩
  have hneq : x (i + 1) ≠ x (i - 1) := by
    intro h
    have eq := C.injective h
    apply two_ne_zero_mod C.three_le
    linear_combination eq
  let D : Finset V := {u, v, x (i + 1), x (i - 1)}
  have hD₁ : u ∉ ({v, x (i + 1), x (i - 1)} : Finset V) := by simp [e.ne, hui]
  have hD₂ : v ∉ ({x (i + 1), x (i - 1)} : Finset V) := by simp [hvi]
  have hD₃ : x (i + 1) ∉ ({x (i - 1)} : Finset V) := by simp [hneq]
  have hk4 : 4 ≤ k := by
    have hsub : D ⊆ G.neighborFinset (x i) := by
      intro a ha
      apply (G.mem_neighborFinset _ _).mpr
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact mem_contacts.mp hi
      · exact vAdj _ hi
      · exact C.next_adj i
      · simpa only [sub_add_cancel] using (C.next_adj (i - 1)).symm
    have hcard := Finset.card_le_card hsub
    rw [neighbor_card hr] at hcard
    change ({u, v, x (i + 1), x (i - 1)} : Finset V).card ≤ k at hcard
    rwa [Finset.card_insert_of_notMem hD₁, Finset.card_insert_of_notMem hD₂,
      Finset.card_insert_of_notMem hD₃, Finset.card_singleton] at hcard
  let A₁ := A.image (· + 1)
  let A₂ := A.image (· + 2)
  have c₁ : A₁.card = A.card := Finset.card_image_of_injective _ (fun _ _ => add_right_cancel)
  have c₂ : A₂.card = A.card := Finset.card_image_of_injective _ (fun _ _ => add_right_cancel)
  have disj₁ : Disjoint A A₁ := Finset.disjoint_left.mpr (by
    intro j hj h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact no_one i hi hj)
  have disj₂ : Disjoint (A ∪ A₁) A₂ := Finset.disjoint_left.mpr (by
    intro j hj h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    rcases Finset.mem_union.mp hj with hj | hj
    · exact no_two i hi hj
    · obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hj
      have ha' : a = i + 1 := add_right_cancel (he.trans (by ring))
      exact no_one i hi (ha' ▸ ha))
  have hcard := Finset.card_le_univ (A ∪ A₁ ∪ A₂)
  rw [Finset.card_union_of_disjoint disj₂, Finset.card_union_of_disjoint disj₁, c₁, c₂,
    ZMod.card] at hcard
  omega

private lemma adjacent_outside (C : LongestCycle G x) (hr : G.IsRegularOfDegree k) (hk : 2 ≤ k)
    (hn : Fintype.card V ≤ 2 * k + 2) (hm : m = 2 * k) {u v : V}
    (hu : u ∉ Set.range x) (hv : v ∉ Set.range x) (e : G.Adj u v)
    (hout : ∀ w, w ∉ Set.range x → w = u ∨ w = v) : False := by
  classical
  let A := contacts G x u ∪ contacts G x v
  have hAu : (contacts G x u).card = k - 1 := by
    have hD (w : V) : w ∈ ({v} : Finset V) ↔ G.Adj u w ∧ w ∉ Set.range x := by
      rw [Finset.mem_singleton]
      refine ⟨fun h => h ▸ ⟨e, hv⟩, ?_⟩
      intro h
      exact (hout w h.2).resolve_left (Ne.symm h.1.ne)
    simpa using contacts_card hr C.injective u hD
  have hAv : (contacts G x v).card = k - 1 := by
    have hD (w : V) : w ∈ ({u} : Finset V) ↔ G.Adj v w ∧ w ∉ Set.range x := by
      rw [Finset.mem_singleton]
      refine ⟨fun h => h ▸ ⟨e.symm, hu⟩, ?_⟩
      intro h
      exact (hout w h.2).resolve_right (Ne.symm h.1.ne)
    simpa using contacts_card hr C.injective v hD
  have hconn (i : ZMod m) (hi : i ∈ A) (j : ZMod m) (hj : j ∈ A) :
      OutsideConnection G x i j := by
    rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hj with hj | hj
    · exact outside_single hu (mem_contacts.mp hi) (mem_contacts.mp hj)
    · exact outside_edge hu hv (mem_contacts.mp hi) (mem_contacts.mp hj) e
    · exact outside_edge hv hu (mem_contacts.mp hi) (mem_contacts.mp hj) e.symm
    · exact outside_single hv (mem_contacts.mp hi) (mem_contacts.mp hj)
  have ha := adjacent_contact_bound C hr hk hm hu hv e hAu hAv hconn
  let T := successors A x
  let S := insert u T
  have hTrange (w : V) (hw : w ∈ T) : w ∈ Set.range x := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨i + 1, rfl⟩
  have hSc : k + 1 ≤ S.card := by
    change k + 1 ≤ (insert u T).card
    rw [Finset.card_insert_of_notMem (fun h => hu (hTrange u h)), successors_card C]
    exact Nat.succ_le_succ ha
  have hInd := insert_successors_independent C hconn (u := u)
    (fun _ h => Finset.mem_union_left _ (mem_contacts.mpr h))
  obtain ⟨-, -, hs⟩ := independent_half hr (by omega) hn S hSc hInd
  have hvS : v ∉ S := fun h =>
    (Finset.mem_insert.mp h).elim e.ne.symm (fun h => hv (hTrange v h))
  have hNv : G.neighborFinset v ⊆ {u} := by
    intro w hw
    rcases Finset.mem_insert.mp (hs v hvS hw) with rfl | h
    · exact Finset.mem_singleton_self _
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      have he := ((G.mem_neighborFinset _ _).mp hw).symm
      exact (next_not_contact C hconn hi (Finset.mem_union_right _ (mem_contacts.mpr he))).elim
  have hCard := Finset.card_le_card hNv
  rw [neighbor_card hr, Finset.card_singleton] at hCard
  omega

end Outside

section Main

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma cycle_length_le {a : V} {w : G.Walk a a} (hw : w.IsCycle) :
    w.length ≤ Fintype.card V := by
  have h := hw.support_nodup.length_le_card
  simpa only [List.length_tail, Walk.length_support, Nat.add_sub_cancel] using h

private theorem regular_hamiltonian {k : ℕ} (hk : 2 ≤ k) (hn : Fintype.card V ≤ 2 * k + 2)
    (hr : G.IsRegularOfDegree k) (hc : G.Connected) :
    G.IsHamiltonian := by
  classical
  have h3 : 3 ≤ Fintype.card V := by
    obtain ⟨u⟩ := hc.nonempty
    have hbound := Finset.card_le_univ (insert u (G.neighborFinset u))
    have hu : u ∉ G.neighborFinset u := fun h => G.irrefl ((G.mem_neighborFinset _ _).mp h)
    rw [Finset.card_insert_of_notMem hu, neighbor_card hr] at hbound
    omega
  obtain ⟨a, w, hw, hlong⟩ := dirac_core k hk h3 (no_cut_vertex hr hc hn) hc
    (fun v => (hr v).ge)
  let Q : ℕ → Prop := fun j => ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = j
  let m₀ := Nat.findGreatest Q (Fintype.card V)
  have hQ : Q m₀ := Nat.findGreatest_spec (cycle_length_le hw) ⟨a, w, hw, rfl⟩
  obtain ⟨b, p, hp, hpl⟩ := hQ
  have hmax {u : V} (c : G.Walk u u) (hcyc : c.IsCycle) : c.length ≤ p.length := by
    rw [hpl]
    exact Nat.le_findGreatest (cycle_length_le hcyc) ⟨u, c, hcyc, rfl⟩
  have hlen := cycle_length_le hp
  by_cases hfull : p.length = Fintype.card V
  · intro _
    exact ⟨b, p, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hp, hfull⟩⟩
  exfalso
  have hm : 2 * k ≤ p.length := by
    have := hmax w hw
    omega
  let m := p.length
  have : NeZero m := ⟨by have := hp.three_le_length; omega⟩
  let x (i : ZMod m) := p.getVert i.val
  have hC : LongestCycle G x := by
    refine ⟨hp.three_le_length, ?_, ?_, hmax⟩
    · intro i j e
      apply ZMod.val_injective m
      have hi := ZMod.val_lt i
      have hj := ZMod.val_lt j
      exact hp.getVert_injOn' (by simp only [Set.mem_ofPred]; omega)
        (by simp only [Set.mem_ofPred]; omega) e
    · intro i
      have hi := ZMod.val_lt i
      have ha := p.adj_getVert_succ hi
      change G.Adj (p.getVert i.val) (p.getVert (i + 1).val)
      have e : i + 1 = ((i.val + 1 : ℕ) : ZMod m) := by simp
      rw [e, ZMod.val_natCast]
      by_cases hl : i.val + 1 < m
      · rwa [Nat.mod_eq_of_lt hl]
      · have he : i.val + 1 = m := by omega
        rw [he, Nat.mod_self, Walk.getVert_zero]
        simpa only [show i.val + 1 = p.length from he, Walk.getVert_length] using ha
  let E := (cycleVertices x)ᶜ
  have hEc : 0 < E.card ∧ E.card ≤ 2 := by
    have htotal := Finset.card_add_card_compl (cycleVertices x)
    rw [card_cycleVertices hC] at htotal
    change m + E.card = Fintype.card V at htotal
    omega
  have hE (u : V) : u ∈ E ↔ u ∉ Set.range x := by
    rw [Finset.mem_compl, mem_cycleVertices]
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hEc.1
  by_cases h : ∃ v ∈ E, G.Adj u v
  · obtain ⟨v, hv, e⟩ := h
    have hsub : ({u, v} : Finset V) ⊆ E := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hu
      · rwa [Finset.mem_singleton.mp hw]
    have hpair : ({u, v} : Finset V).card = 2 := by simp [e.ne]
    have heq : ({u, v} : Finset V) = E :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmc : m = 2 * k := by
      have htotal := Finset.card_add_card_compl (cycleVertices x)
      rw [card_cycleVertices hC, ← show E = (cycleVertices x)ᶜ from rfl, ← heq, hpair] at htotal
      omega
    refine adjacent_outside hC hr hk hn hmc ((hE _).mp hu) ((hE _).mp hv) e ?_
    intro z hz
    have hz' := (hE z).mpr hz
    simpa only [← heq, Finset.mem_insert, Finset.mem_singleton] using hz'
  · refine isolated_outside hC hr hk hn ((hE _).mp hu) ?_
    intro v hv
    by_contra ho
    exact h ⟨v, (hE _).mpr ho, hv⟩

end Main

end OMA.FactorizationH1

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R3.H1 := by
  intro n k hk hn G _ hr hc
  exact FactorizationH1.regular_hamiltonian hk (by simpa using hn) hr hc
