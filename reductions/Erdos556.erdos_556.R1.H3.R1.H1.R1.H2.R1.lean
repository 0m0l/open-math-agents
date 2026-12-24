import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H1.R1.H2.R1`

Eliminates Case `r = 0` (`C_{>= 2m}`-free bipartite graphs on `(4m - 1, 4m - 2)` with no empty
`K_{2m, 2m}`, all `m >= 5`) via centroid decomposition of the block-cut structure and pure
closed-form algebra, reducing to:
* `H1`: Bipartite Erdős-Gallai bound `g_EG` (Jackson 1985, Theorem 9).
* `H2`: 2-connected bipartite `(h, h)`-disintegration bound for `m + 1 <= min a b`.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical



private def gEG (m a b : ℕ) : ℕ :=
  if min a b ≤ m - 1 then a * b
  else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
  else (m - 1) * (a + b - (2 * m - 3))

private def hComp (m a b : ℕ) : ℕ :=
  max (gEG m a b) (max (if 0 < b then gEG m (a + 1) b else 0) (if 0 < a then gEG m a (b + 1) else 0))

private noncomputable def bipEdgesSub {A B : ℕ} (G : SimpleGraph (Fin A ⊕ Fin B))
    (SA : Finset (Fin A)) (SY : Finset (Fin B)) : ℕ :=
  (Finset.univ.filter fun p : Fin A × Fin B =>
    p.1 ∈ SA ∧ p.2 ∈ SY ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card

/-! ### Part 1: `exists_split_or_twoConn` and Centroid Decomposition -/

private def IsTwoConn {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ v : V, (G.induce {u : V | u ≠ v}).Connected

private lemma exists_split_or_twoConn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    (∃ A B : Finset V, A ∪ B = Finset.univ ∧ A ∩ B = ∅ ∧
      1 ≤ A.card ∧ A.card < Fintype.card V ∧ 1 ≤ B.card ∧ B.card < Fintype.card V ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) ∨
    (∃ (A B : Finset V) (c : V), A ∪ B = Finset.univ ∧ A ∩ B = {c} ∧
      2 ≤ A.card ∧ A.card < Fintype.card V ∧ 2 ≤ B.card ∧ B.card < Fintype.card V ∧
      ∀ x ∈ A, ∀ y ∈ B, x ≠ c → y ≠ c → ¬ G.Adj x y) ∨
    (Fintype.card V = 2 ∧ ∀ u v : V, u ≠ v → G.Adj u v) ∨
    IsTwoConn G := by
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hconn : G.Connected
  · by_cases hn2 : Fintype.card V = 2
    · right; right; left
      refine ⟨hn2, ?_⟩
      intro u v huv
      obtain ⟨p⟩ := hconn.preconnected u v
      let q := p.toPath
      have hnd := q.2.support_nodup
      have hlen : q.1.support.length ≤ 2 := by
        have := List.Nodup.length_le_card hnd; omega
      have hpos : 0 < q.1.length := by
        by_contra h0
        have h0' : q.1.length = 0 := by omega
        exact huv (Walk.eq_of_length_eq_zero h0')
      have hlen1 : q.1.length = 1 := by have := q.1.length_support; omega
      exact Walk.adj_of_length_eq_one hlen1
    · by_cases h2conn : ∀ v : V, (G.induce {u : V | u ≠ v}).Connected
      · right; right; right; exact ⟨by omega, h2conn⟩
      · push Not at h2conn
        obtain ⟨c, hc⟩ := h2conn
        have hne_c : Nonempty {u : V // u ≠ c} := by
          have : 1 < (Finset.univ : Finset V).card := by simp; omega
          obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp this
          by_cases hac : a = c
          · exact ⟨⟨b, fun h => hab (hac.trans h.symm)⟩⟩
          · exact ⟨⟨a, hac⟩⟩
        have : Nonempty ↑{u : V | u ≠ c} := hne_c
        have hnotpre : ¬ (G.induce {u : V | u ≠ c}).Preconnected := fun hp => hc (SimpleGraph.Connected.mk hp)
        unfold SimpleGraph.Preconnected at hnotpre
        push Not at hnotpre
        obtain ⟨x0, y0, hxy0⟩ := hnotpre
        let Gc := G.induce {u : V | u ≠ c}
        let C : Finset V := Finset.univ.filter (fun u => ∃ hu : u ≠ c, Gc.Reachable x0 ⟨u, hu⟩)
        let A : Finset V := insert c C
        let B : Finset V := Finset.univ \ C
        have hcnotC : c ∉ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨h, _⟩; exact h rfl
        have hx0C : x0.val ∈ C :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x0.2, Reachable.refl x0⟩
        have hy0notC : y0.val ∉ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨hy, hr⟩; exact hxy0 hr
        have hAB_union : A ∪ B = Finset.univ := by
          ext u; simp only [A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff,
            Finset.mem_univ, true_and]; tauto
        have hAB_inter : A ∩ B = {c} := by
          ext u; simp only [A, B, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | huC, hunotC⟩
            · rfl
            · exact absurd huC hunotC
          · rintro rfl; exact ⟨Or.inl rfl, hcnotC⟩
        have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x0.val, hx0C⟩
        have hAcard : A.card = C.card + 1 := Finset.card_insert_of_notMem hcnotC
        have hBcard : B.card = Fintype.card V - C.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have hA_lt : A.card < Fintype.card V := by
          have : y0.val ∈ Finset.univ \ A := by
            rw [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨Finset.mem_univ _, fun h => h.elim y0.2 hy0notC⟩
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ A, fun h => by rw [h] at this; exact (Finset.mem_sdiff.mp this).2 (Finset.mem_univ _)⟩)
          simpa using hlt
        have hB_ge2 : 2 ≤ B.card := by
          have hsub : ({c, y0.val} : Finset V) ⊆ B := by
            intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcnotC⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy0notC⟩
          have hc2 := Finset.card_le_card hsub
          rw [Finset.card_pair y0.2.symm] at hc2
          exact hc2
        right; left
        refine ⟨A, B, c, hAB_union, hAB_inter, by omega, hA_lt, hB_ge2, by omega, ?_⟩
        intro x hx y hy hxc hyc hadj
        have hxC : x ∈ C := by
          simp only [A, Finset.mem_insert] at hx; exact hx.resolve_left hxc
        have hynotC : y ∉ C := (Finset.mem_sdiff.mp hy).2
        obtain ⟨_, hreach⟩ := (Finset.mem_filter.mp hxC).2
        have hadj' : Gc.Adj ⟨x, hxc⟩ ⟨y, hyc⟩ := hadj
        exact hynotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc, hreach.trans hadj'.reachable⟩)
  · have hnotpre : ¬ G.Preconnected := fun hp => hconn (SimpleGraph.Connected.mk hp)
    unfold SimpleGraph.Preconnected at hnotpre
    push Not at hnotpre
    obtain ⟨x0, y0, hxy0⟩ := hnotpre
    let A : Finset V := Finset.univ.filter (fun u => G.Reachable x0 u)
    let B : Finset V := Finset.univ \ A
    have hx0A : x0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl x0⟩
    have hy0B : y0 ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h => hxy0 (Finset.mem_filter.mp h).2⟩
    have hAB_u : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    have hAB_i : A ∩ B = ∅ := Finset.inter_sdiff_self A Finset.univ
    have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x0, hx0A⟩
    have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨y0, hy0B⟩
    have hsum : A.card + B.card = Fintype.card V := by
      have := Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hAB_i)
      rw [hAB_u, Finset.card_univ] at this; omega
    left
    refine ⟨A, B, hAB_u, hAB_i, hApos, by omega, hBpos, by omega, ?_⟩
    intro x hx y hy hadj
    have hrx : G.Reachable x0 x := (Finset.mem_filter.mp hx).2
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx.trans hadj.reachable⟩)

private def listUnion {V : Type*} [DecidableEq V] : List (Finset V) → Finset V
  | [] => ∅
  | c :: cs => c ∪ listUnion cs

private lemma mem_listUnion {V : Type*} [DecidableEq V] {x : V} {L : List (Finset V)} :
    x ∈ listUnion L ↔ ∃ c ∈ L, x ∈ c := by
  induction L with
  | nil => simp [listUnion]
  | cons c cs ih => simp [listUnion, ih]

private lemma listUnion_append {V : Type*} [DecidableEq V] (L1 L2 : List (Finset V)) :
    listUnion (L1 ++ L2) = listUnion L1 ∪ listUnion L2 := by
  induction L1 with
  | nil => simp [listUnion]
  | cons c cs ih => simp [listUnion, ih, Finset.union_assoc]

private lemma card_listUnion_of_pairwise {V : Type*} [DecidableEq V]
    {L : List (Finset V)} (hpw : L.Pairwise Disjoint) :
    (listUnion L).card = (L.map Finset.card).sum := by
  induction L with
  | nil => simp [listUnion]
  | cons c cs ih =>
    rw [List.pairwise_cons] at hpw
    have hdisj : Disjoint c (listUnion cs) := by
      rw [Finset.disjoint_left]
      intro x hxc hxcs
      obtain ⟨c', hc', hxc'⟩ := mem_listUnion.mp hxcs
      exact Finset.disjoint_left.mp (hpw.1 c' hc') hxc hxc'
    simp only [listUnion, List.map_cons, List.sum_cons]
    rw [Finset.card_union_of_disjoint hdisj, ih hpw.2]

private lemma card_filter_listUnion_of_pairwise {V : Type*} [DecidableEq V]
    (p : V → Prop) [DecidablePred p]
    {L : List (Finset V)} (hpw : L.Pairwise Disjoint) :
    ((listUnion L).filter p).card = (L.map fun c => (c.filter p).card).sum := by
  induction L with
  | nil => simp [listUnion]
  | cons c cs ih =>
    rw [List.pairwise_cons] at hpw
    have hdisj : Disjoint (c.filter p) ((listUnion cs).filter p) := by
      rw [Finset.disjoint_left]
      intro x hxc hxcs
      obtain ⟨c', hc', hxc'⟩ := mem_listUnion.mp (Finset.mem_filter.mp hxcs).1
      exact Finset.disjoint_left.mp (hpw.1 c' hc') (Finset.mem_filter.mp hxc).1 hxc'
    simp only [listUnion, List.map_cons, List.sum_cons]
    rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih hpw.2]

private structure ValidDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → Prop) [DecidablePred w] (W : ℕ)
    (S : Finset V) (L : List (Finset V)) : Prop where
  nonempty : ∀ c ∈ L, c.Nonempty
  disj_S : ∀ c ∈ L, Disjoint c S
  pw : L.Pairwise Disjoint
  cover : S ∪ listUnion L = Finset.univ
  weight_le : ∀ c ∈ L, (c.filter w).card ≤ W
  no_cross : ∀ i j : Fin L.length, i ≠ j → ∀ u ∈ L[i], ∀ v ∈ L[j], ¬ G.Adj u v
  att_le_one : ∀ c ∈ L, ∃ v : V, ∀ u ∈ c, ∀ s ∈ S, G.Adj u s → s = v

private lemma no_cross_of_mem_disj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : V → Prop} [DecidablePred w] {W : ℕ} {S : Finset V} {L : List (Finset V)}
    (hd : ValidDecomp G w W S L) {c1 c2 : Finset V} (hc1 : c1 ∈ L) (hc2 : c2 ∈ L) (hne : c1 ≠ c2)
    {u v : V} (hu : u ∈ c1) (hv : v ∈ c2) : ¬ G.Adj u v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc2
  have hij : (⟨i, hi⟩ : Fin L.length) ≠ ⟨j, hj⟩ := fun h => hne (by cases h; rfl)
  exact hd.no_cross ⟨i, hi⟩ ⟨j, hj⟩ hij u hu v hv

private lemma pairwise_of_filter {α : Type*} {R : α → α → Prop} {L : List α} (p : α → Bool)
    (h : L.Pairwise R) : (L.filter p).Pairwise R := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at h
    by_cases hp : p a = true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.pairwise_cons]
      exact ⟨fun b hb => h.1 b (List.mem_filter.mp hb).1, ih h.2⟩
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      exact ih h.2

private lemma pairwise_append_of_split {V : Type*} [DecidableEq V]
    {L : List (Finset V)} (hpw : L.Pairwise Disjoint) (p : Finset V → Bool) :
    ((L.filter p) ++ (L.filter (fun c => !p c))).Pairwise Disjoint := by
  rw [List.pairwise_append]
  refine ⟨pairwise_of_filter p hpw, pairwise_of_filter _ hpw, ?_⟩
  intro c1 hc1 c2 hc2
  have h1 := List.mem_filter.mp hc1
  have h2 := List.mem_filter.mp hc2
  have hne : c1 ≠ c2 := fun heq => by subst heq; simp [h1.2] at h2
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1.1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2.1
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt
  · exact absurd (by subst heq; rfl) hne
  · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hgt).symm

private lemma no_cross_of_sublist_nodup {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : V → Prop} [DecidablePred w] {W : ℕ} {S : Finset V} {L : List (Finset V)}
    (hd : ValidDecomp G w W S L) {L' : List (Finset V)}
    (hsub : ∀ c ∈ L', c ∈ L) (hpw' : L'.Pairwise Disjoint) :
    ∀ i j : Fin L'.length, i ≠ j → ∀ u ∈ L'[i], ∀ v ∈ L'[j], ¬ G.Adj u v := by
  intro i j hij u hu v hv
  have hdisj : Disjoint L'[i] L'[j] := by
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact List.pairwise_iff_getElem.mp hpw' i.val j.val i.isLt j.isLt hlt
    · exact absurd (Fin.ext heq) hij
    · exact (List.pairwise_iff_getElem.mp hpw' j.val i.val j.isLt i.isLt hgt).symm
  have hne : L'[i] ≠ L'[j] := by
    intro heq
    have : u ∈ L'[j] := heq ▸ hu
    exact Finset.disjoint_left.mp hdisj hu this
  exact no_cross_of_mem_disj hd (hsub _ (List.getElem_mem _)) (hsub _ (List.getElem_mem _)) hne hu hv

private lemma centroid_decomp_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → Prop) [DecidablePred w] (W : ℕ)
    (htot : (Finset.univ.filter w).card ≤ 2 * W + 1) :
    ∀ k : ℕ, ∀ (S : Finset V) (L : List (Finset V)),
      S.card ≤ k → ValidDecomp G w W S L →
      ∃ (S' : Finset V) (L' : List (Finset V)),
        ValidDecomp G w W S' L' ∧
        (S'.card ≤ 1 ∨
          (S'.card = 2 ∧ ∀ u ∈ S', ∀ v ∈ S', u ≠ v → G.Adj u v) ∨
          IsTwoConn (G.induce (S' : Set V))) := by
  intro k
  induction k with
  | zero =>
    intro S L hk hd
    exact ⟨S, L, hd, Or.inl (by omega)⟩
  | succ k ih =>
    intro S L hk hd
    by_cases hS1 : S.card ≤ 1
    · exact ⟨S, L, hd, Or.inl hS1⟩
    have hS2 : 2 ≤ Fintype.card (S : Set V) := by simp; omega
    rcases exists_split_or_twoConn (G.induce (S : Set V)) hS2 with
      ⟨A0, B0, hABu, hABi, hA0ge, hA0lt, hB0ge, hB0lt, hnoAB⟩ |
      ⟨A0, B0, c0, hABu, hABi, hA0ge, hA0lt, hB0ge, hB0lt, hnoAB⟩ |
      ⟨hcard2, hK2⟩ | h2c
    · -- Case 1: `G.induce S` is disconnected (`S = S1 ⊔ S2`)
      let S1 : Finset V := A0.image Subtype.val
      let S2 : Finset V := B0.image Subtype.val
      have hS1_sub : S1 ⊆ S := by intro x hx; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact a.2
      have hS2_sub : S2 ⊆ S := by intro x hx; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx; exact b.2
      have hS1_card : S1.card = A0.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hS2_card : S2.card = B0.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hS12_u : S1 ∪ S2 = S := by
        ext x; constructor
        · intro hx; rcases Finset.mem_union.mp hx with h | h
          · exact hS1_sub h
          · exact hS2_sub h
        · intro hx
          have : (⟨x, hx⟩ : (S : Set V)) ∈ A0 ∪ B0 := by rw [hABu]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp this with h | h
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨⟨x, hx⟩, h, rfl⟩))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨x, hx⟩, h, rfl⟩))
      have hS12_d : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hx2
        have : a = b := Subtype.ext hab.symm
        subst this
        have : a ∈ A0 ∩ B0 := Finset.mem_inter.mpr ⟨ha, hb⟩
        rw [hABi] at this; exact Finset.notMem_empty a this
      have hnoS12 : ∀ x ∈ S1, ∀ y ∈ S2, ¬ G.Adj x y := by
        intro x hx y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact hnoAB a ha b hb
      let p1 : Finset V → Bool := fun c => decide (∃ u ∈ c, ∃ s ∈ S1, G.Adj u s)
      let L1 := L.filter p1
      let L2 := L.filter (fun c => !p1 c)
      let U1 : Finset V := S1 ∪ listUnion L1
      let U2 : Finset V := S2 ∪ listUnion L2
      have hL1_noS2 : ∀ c ∈ L1, ∀ u ∈ c, ∀ s ∈ S2, ¬ G.Adj u s := by
        intro c hc u hu s hs hadj
        have h1 := List.mem_filter.mp hc
        obtain ⟨v, hv⟩ := hd.att_le_one c h1.1
        obtain ⟨u', hu', s', hs', hadj'⟩ := of_decide_eq_true h1.2
        have h1' : s' = v := hv u' hu' s' (hS1_sub hs') hadj'
        have h2' : s = v := hv u hu s (hS2_sub hs) hadj
        exact Finset.disjoint_left.mp hS12_d hs' (h1'.trans h2'.symm ▸ hs)
      have hL2_noS1 : ∀ c ∈ L2, ∀ u ∈ c, ∀ s ∈ S1, ¬ G.Adj u s := by
        intro c hc u hu s hs hadj
        have h2 := List.mem_filter.mp hc
        have hnot : ¬ (∃ u ∈ c, ∃ s ∈ S1, G.Adj u s) := by
          intro hex; have : p1 c = true := decide_eq_true hex; simp [this] at h2
        exact hnot ⟨u, hu, s, hs, hadj⟩
      have hU12_d : Disjoint U1 U2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_union.mp hx1 with hxS1 | hxL1
        · rcases Finset.mem_union.mp hx2 with hxS2 | hxL2
          · exact Finset.disjoint_left.mp hS12_d hxS1 hxS2
          · obtain ⟨c, hc, hxc⟩ := mem_listUnion.mp hxL2
            exact Finset.disjoint_left.mp (hd.disj_S c (List.mem_filter.mp hc).1) hxc (hS1_sub hxS1)
        · obtain ⟨c1, hc1, hxc1⟩ := mem_listUnion.mp hxL1
          rcases Finset.mem_union.mp hx2 with hxS2 | hxL2
          · exact Finset.disjoint_left.mp (hd.disj_S c1 (List.mem_filter.mp hc1).1) hxc1 (hS2_sub hxS2)
          · obtain ⟨c2, hc2, hxc2⟩ := mem_listUnion.mp hxL2
            have hpw' := pairwise_append_of_split hd.pw p1
            have hdisj := (List.pairwise_append.mp hpw').2.2 c1 hc1 c2 hc2
            exact Finset.disjoint_left.mp hdisj hxc1 hxc2
      have hU12_u : U1 ∪ U2 = Finset.univ := by
        ext x; constructor
        · intro _; exact Finset.mem_univ _
        · intro _
          have hx : x ∈ S ∪ listUnion L := by rw [hd.cover]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp hx with hxS | hxL
          · rw [← hS12_u] at hxS; rcases Finset.mem_union.mp hxS with h | h
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl h)))
          · obtain ⟨c, hc, hxc⟩ := mem_listUnion.mp hxL
            by_cases hp : p1 c = true
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
                (mem_listUnion.mpr ⟨c, List.mem_filter.mpr ⟨hc, hp⟩, hxc⟩))))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
                (mem_listUnion.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hp]⟩, hxc⟩))))
      have hnoU12 : ∀ u ∈ U1, ∀ v ∈ U2, ¬ G.Adj u v := by
        intro u hu v hv
        rcases Finset.mem_union.mp hu with huS1 | huL1
        · rcases Finset.mem_union.mp hv with hvS2 | hvL2
          · exact hnoS12 u huS1 v hvS2
          · obtain ⟨c2, hc2, hvc2⟩ := mem_listUnion.mp hvL2
            exact fun h => hL2_noS1 c2 hc2 v hvc2 u huS1 h.symm
        · obtain ⟨c1, hc1, huc1⟩ := mem_listUnion.mp huL1
          rcases Finset.mem_union.mp hv with hvS2 | hvL2
          · exact hL1_noS2 c1 hc1 u huc1 v hvS2
          · obtain ⟨c2, hc2, hvc2⟩ := mem_listUnion.mp hvL2
            have h1 := List.mem_filter.mp hc1
            have h2 := List.mem_filter.mp hc2
            have hne : c1 ≠ c2 := fun heq => by subst heq; simp [h1.2] at h2
            exact no_cross_of_mem_disj hd h1.1 h2.1 hne huc1 hvc2
      have hU1_ne : U1.Nonempty := (Finset.card_pos.mp (by omega)).mono Finset.subset_union_left
      have hU2_ne : U2.Nonempty := (Finset.card_pos.mp (by omega)).mono Finset.subset_union_left
      have hw_sum : (U1.filter w).card + (U2.filter w).card ≤ 2 * W + 1 := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hU12_d),
            ← Finset.filter_union, hU12_u]; exact htot
      have hScard_eq : Fintype.card (S : Set V) = S.card := by simp
      have hS1_lt : S1.card ≤ k := by rw [hS1_card]; omega
      have hS2_lt : S2.card ≤ k := by rw [hS2_card]; omega
      by_cases hw1 : (U1.filter w).card ≤ W
      · by_cases hw2 : (U2.filter w).card ≤ W
        · refine ih ∅ [U1, U2] (by simp) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> assumption
          · intro c _; exact Finset.disjoint_empty_right c
          · simp [hU12_d]
          · simp [listUnion, hU12_u]
          · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> assumption
          · intro i j hij u hu v hv
            have hi := i.isLt; have hj := j.isLt; simp only [List.length_cons, List.length_nil] at hi hj
            have hc : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) := by
              have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
            rcases hc with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
            · have hu' : u ∈ U1 := by simpa [hi0] using hu
              have hv' : v ∈ U2 := by simpa [hj1] using hv
              exact hnoU12 u hu' v hv'
            · have hu' : u ∈ U2 := by simpa [hi1] using hu
              have hv' : v ∈ U1 := by simpa [hj0] using hv
              exact fun h => hnoU12 v hv' u hu' h.symm
          · intro c _; obtain ⟨v0, _⟩ := hU1_ne; exact ⟨v0, fun _ _ s hs _ => absurd hs (Finset.notMem_empty s)⟩
        · have hw2' : (U1.filter w).card ≤ W := hw1
          -- `U1` has weight `<= W`, shrink `S` to `S2` with `U1 :: L2`!
          have hpw_new : (U1 :: L2).Pairwise Disjoint := by
            rw [List.pairwise_cons]
            refine ⟨fun c hc => ?_, pairwise_of_filter _ hd.pw⟩
            exact hU12_d.mono_right (fun x hx => Finset.mem_union_right _ (mem_listUnion.mpr ⟨c, hc, hx⟩))
          refine ih S2 (U1 :: L2) hS2_lt ⟨?_, ?_, hpw_new, ?_, ?_, ?_, ?_⟩
          · intro c hc; rcases List.mem_cons.mp hc with rfl | hc2
            · exact hU1_ne
            · exact hd.nonempty c (List.mem_filter.mp hc2).1
          · intro c hc; rcases List.mem_cons.mp hc with rfl | hc2
            · exact hU12_d.mono_right Finset.subset_union_left
            · exact (hd.disj_S c (List.mem_filter.mp hc2).1).mono_right hS2_sub
          · ext x; simp only [listUnion, Finset.mem_union, Finset.mem_univ, iff_true]
            have : x ∈ U1 ∪ U2 := by rw [hU12_u]; exact Finset.mem_univ _
            rcases Finset.mem_union.mp this with h1 | h2
            · exact Or.inr (Or.inl h1)
            · rcases Finset.mem_union.mp h2 with hS2' | hL2'
              · exact Or.inl hS2'
              · exact Or.inr (Or.inr hL2')
          · intro c hc; rcases List.mem_cons.mp hc with rfl | hc2
            · exact hw2'
            · exact hd.weight_le c (List.mem_filter.mp hc2).1
          · intro i j hij u hu v hv
            by_cases hi0 : i.val = 0
            · have hjpos : 0 < j.val := by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
              have hu' : u ∈ U1 := by simpa [hi0] using hu
              have hv' : v ∈ U2 := Finset.mem_union_right _ (mem_listUnion.mpr
                ⟨(U1 :: L2)[j], by
                  obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 1 := ⟨j.val - 1, by omega⟩
                  have hj'lt : j' < L2.length := by have := j.isLt; simp only [List.length_cons] at this; omega
                  simp [hj'], hv⟩)
              exact hnoU12 u hu' v hv'
            · by_cases hj0 : j.val = 0
              · have hv' : v ∈ U1 := by simpa [hj0] using hv
                have hu' : u ∈ U2 := Finset.mem_union_right _ (mem_listUnion.mpr
                  ⟨(U1 :: L2)[i], by
                    obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, by omega⟩
                    have hi'lt : i' < L2.length := by have := i.isLt; simp only [List.length_cons] at this; omega
                    simp [hi'], hu⟩)
                exact fun h => hnoU12 v hv' u hu' h.symm
              · obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, by omega⟩
                obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 1 := ⟨j.val - 1, by omega⟩
                have hi'lt : i' < L2.length := by have := i.isLt; simp only [List.length_cons] at this; omega
                have hj'lt : j' < L2.length := by have := j.isLt; simp only [List.length_cons] at this; omega
                have hu' : u ∈ L2[i'] := by simpa [hi'] using hu
                have hv' : v ∈ L2[j'] := by simpa [hj'] using hv
                exact no_cross_of_sublist_nodup hd (fun c hc => (List.mem_filter.mp hc).1)
                  (pairwise_of_filter _ hd.pw) ⟨i', hi'lt⟩ ⟨j', hj'lt⟩
                  (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) u hu' v hv'
          · intro c hc; rcases List.mem_cons.mp hc with rfl | hc2
            · obtain ⟨v0, _⟩ := hU1_ne
              exact ⟨v0, fun u hu s hs hadj => absurd hadj (hnoU12 u hu s (Finset.mem_union_left _ hs))⟩
            · obtain ⟨v, hv⟩ := hd.att_le_one c (List.mem_filter.mp hc2).1
              exact ⟨v, fun u hu s hs hadj => hv u hu s (hS2_sub hs) hadj⟩
      · have hw2 : (U2.filter w).card ≤ W := by omega
        -- `U2` has weight `<= W`, shrink `S` to `S1` with `U2 :: L1`!
        have hpw_new : (U2 :: L1).Pairwise Disjoint := by
          rw [List.pairwise_cons]
          refine ⟨fun c hc => ?_, pairwise_of_filter _ hd.pw⟩
          exact hU12_d.symm.mono_right (fun x hx => Finset.mem_union_right _ (mem_listUnion.mpr ⟨c, hc, hx⟩))
        refine ih S1 (U2 :: L1) hS1_lt ⟨?_, ?_, hpw_new, ?_, ?_, ?_, ?_⟩
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hc1
          · exact hU2_ne
          · exact hd.nonempty c (List.mem_filter.mp hc1).1
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hc1
          · exact hU12_d.symm.mono_right Finset.subset_union_left
          · exact (hd.disj_S c (List.mem_filter.mp hc1).1).mono_right hS1_sub
        · ext x; simp only [listUnion, Finset.mem_union, Finset.mem_univ, iff_true]
          have : x ∈ U1 ∪ U2 := by rw [hU12_u]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp this with h1 | h2
          · rcases Finset.mem_union.mp h1 with hS1' | hL1'
            · exact Or.inl hS1'
            · exact Or.inr (Or.inr hL1')
          · exact Or.inr (Or.inl h2)
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hc1
          · exact hw2
          · exact hd.weight_le c (List.mem_filter.mp hc1).1
        · intro i j hij u hu v hv
          by_cases hi0 : i.val = 0
          · have hu' : u ∈ U2 := by simpa [hi0] using hu
            have hjpos : 0 < j.val := by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
            have hv' : v ∈ U1 := Finset.mem_union_right _ (mem_listUnion.mpr
              ⟨(U2 :: L1)[j], by
                obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 1 := ⟨j.val - 1, by omega⟩
                have hj'lt : j' < L1.length := by have := j.isLt; simp only [List.length_cons] at this; omega
                simp [hj'], hv⟩)
            exact fun h => hnoU12 v hv' u hu' h.symm
          · by_cases hj0 : j.val = 0
            · have hv' : v ∈ U2 := by simpa [hj0] using hv
              have hu' : u ∈ U1 := Finset.mem_union_right _ (mem_listUnion.mpr
                ⟨(U2 :: L1)[i], by
                  obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, by omega⟩
                  have hi'lt : i' < L1.length := by have := i.isLt; simp only [List.length_cons] at this; omega
                  simp [hi'], hu⟩)
              exact hnoU12 u hu' v hv'
            · obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, by omega⟩
              obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 1 := ⟨j.val - 1, by omega⟩
              have hi'lt : i' < L1.length := by have := i.isLt; simp only [List.length_cons] at this; omega
              have hj'lt : j' < L1.length := by have := j.isLt; simp only [List.length_cons] at this; omega
              have hu' : u ∈ L1[i'] := by simpa [hi'] using hu
              have hv' : v ∈ L1[j'] := by simpa [hj'] using hv
              exact no_cross_of_sublist_nodup hd (fun c hc => (List.mem_filter.mp hc).1)
                (pairwise_of_filter _ hd.pw) ⟨i', hi'lt⟩ ⟨j', hj'lt⟩
                (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) u hu' v hv'
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hc1
          · obtain ⟨v0, _⟩ := hU2_ne
            exact ⟨v0, fun u hu s hs hadj => absurd hadj.symm (hnoU12 s (Finset.mem_union_left _ hs) u hu)⟩
          · obtain ⟨v, hv⟩ := hd.att_le_one c (List.mem_filter.mp hc1).1
            exact ⟨v, fun u hu s hs hadj => hv u hu s (hS1_sub hs) hadj⟩
    · -- Case 2: `G.induce S` has cut-vertex `x = c0.val` (`S = A1 ∪ B1`, `A1 ∩ B1 = {x}`)
      let x : V := c0.val
      let A1 : Finset V := A0.image Subtype.val
      let B1 : Finset V := B0.image Subtype.val
      let S1 : Finset V := A1.erase x
      let S2 : Finset V := B1.erase x
      have hxS : x ∈ S := c0.2
      have hxA0 : c0 ∈ A0 := (Finset.mem_inter.mp (by rw [hABi]; exact Finset.mem_singleton_self c0)).1
      have hxB0 : c0 ∈ B0 := (Finset.mem_inter.mp (by rw [hABi]; exact Finset.mem_singleton_self c0)).2
      have hxA1 : x ∈ A1 := Finset.mem_image.mpr ⟨c0, hxA0, rfl⟩
      have hxB1 : x ∈ B1 := Finset.mem_image.mpr ⟨c0, hxB0, rfl⟩
      have hA1_sub : A1 ⊆ S := by intro z hz; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz; exact a.2
      have hB1_sub : B1 ⊆ S := by intro z hz; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz; exact b.2
      have hS1_sub : S1 ⊆ S := (Finset.erase_subset _ _).trans hA1_sub
      have hS2_sub : S2 ⊆ S := (Finset.erase_subset _ _).trans hB1_sub
      have hA1_card : A1.card = A0.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hB1_card : B1.card = B0.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hS1_ne : S1.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxA1, hA1_card]; omega)
      have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxB1, hB1_card]; omega)
      have hS12_d : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have hzx : z ≠ x := (Finset.mem_erase.mp hz1).1
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hz1).2
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hz2).2
        have : a = b := Subtype.ext hab.symm; subst this
        have : a ∈ A0 ∩ B0 := Finset.mem_inter.mpr ⟨ha, hb⟩
        rw [hABi, Finset.mem_singleton] at this
        exact hzx (congrArg Subtype.val this)
      have hS_part : ∀ z ∈ S, z = x ∨ z ∈ S1 ∨ z ∈ S2 := by
        intro z hz
        by_cases hzx : z = x
        · exact Or.inl hzx
        · have : (⟨z, hz⟩ : (S : Set V)) ∈ A0 ∪ B0 := by rw [hABu]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp this with h | h
          · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hzx, Finset.mem_image.mpr ⟨⟨z, hz⟩, h, rfl⟩⟩))
          · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hzx, Finset.mem_image.mpr ⟨⟨z, hz⟩, h, rfl⟩⟩))
      have hnoS12 : ∀ u ∈ S1, ∀ v ∈ S2, ¬ G.Adj u v := by
        intro u hu v hv
        have hux : u ≠ x := (Finset.mem_erase.mp hu).1
        have hvx : v ≠ x := (Finset.mem_erase.mp hv).1
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hu).2
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hv).2
        exact hnoAB a ha b hb (fun h => hux (congrArg Subtype.val h)) (fun h => hvx (congrArg Subtype.val h))
      let p1 : Finset V → Bool := fun c => decide (∃ u ∈ c, ∃ s ∈ S1, G.Adj u s)
      let p2 : Finset V → Bool := fun c => decide (∃ u ∈ c, ∃ s ∈ S2, G.Adj u s)
      let L1 := L.filter p1
      let L2 := L.filter p2
      let Lx := L.filter (fun c => !p1 c && !p2 c)
      have hp12_disj : ∀ c ∈ L, ¬ (p1 c = true ∧ p2 c = true) := by
        intro c hc ⟨h1, h2⟩
        obtain ⟨v, hv⟩ := hd.att_le_one c hc
        obtain ⟨u1, hu1, s1, hs1, hadj1⟩ := of_decide_eq_true h1
        obtain ⟨u2, hu2, s2, hs2, hadj2⟩ := of_decide_eq_true h2
        have e1 : s1 = v := hv u1 hu1 s1 (hS1_sub hs1) hadj1
        have e2 : s2 = v := hv u2 hu2 s2 (hS2_sub hs2) hadj2
        exact Finset.disjoint_left.mp hS12_d hs1 (e1.trans e2.symm ▸ hs2)
      have hL1_onlyS1 : ∀ c ∈ L1, ∀ u ∈ c, ∀ s ∈ S, G.Adj u s → s ∈ S1 := by
        intro c hc u hu s hs hadj
        have h1 := List.mem_filter.mp hc
        obtain ⟨v, hv⟩ := hd.att_le_one c h1.1
        obtain ⟨u', hu', s', hs', hadj'⟩ := of_decide_eq_true h1.2
        have : s = s' := (hv u hu s hs hadj).trans (hv u' hu' s' (hS1_sub hs') hadj').symm
        rw [this]; exact hs'
      have hL2_onlyS2 : ∀ c ∈ L2, ∀ u ∈ c, ∀ s ∈ S, G.Adj u s → s ∈ S2 := by
        intro c hc u hu s hs hadj
        have h2 := List.mem_filter.mp hc
        obtain ⟨v, hv⟩ := hd.att_le_one c h2.1
        obtain ⟨u', hu', s', hs', hadj'⟩ := of_decide_eq_true h2.2
        have : s = s' := (hv u hu s hs hadj).trans (hv u' hu' s' (hS2_sub hs') hadj').symm
        rw [this]; exact hs'
      have hLx_onlyx : ∀ c ∈ Lx, ∀ u ∈ c, ∀ s ∈ S, G.Adj u s → s = x := by
        intro c hc u hu s hs hadj
        have hx' := List.mem_filter.mp hc
        have hnp1 : p1 c = false := by cases h : p1 c <;> simp [h] at hx' ⊢
        have hnp2 : p2 c = false := by cases h : p2 c <;> simp [h] at hx' ⊢
        rcases hS_part s hs with rfl | hs1 | hs2
        · rfl
        · exfalso; have : p1 c = true := decide_eq_true ⟨u, hu, s, hs1, hadj⟩; rw [hnp1] at this; cases this
        · exfalso; have : p2 c = true := decide_eq_true ⟨u, hu, s, hs2, hadj⟩; rw [hnp2] at this; cases this
      let U1 : Finset V := S1 ∪ listUnion L1
      let U2 : Finset V := S2 ∪ listUnion L2
      have hU1_ne : U1.Nonempty := hS1_ne.mono Finset.subset_union_left
      have hU2_ne : U2.Nonempty := hS2_ne.mono Finset.subset_union_left
      have hU1_disj_x : x ∉ U1 := by
        intro hxU1; rcases Finset.mem_union.mp hxU1 with hx1 | hxL1
        · exact (Finset.mem_erase.mp hx1).1 rfl
        · obtain ⟨c, hc, hxc⟩ := mem_listUnion.mp hxL1
          exact Finset.disjoint_left.mp (hd.disj_S c (List.mem_filter.mp hc).1) hxc hxS
      have hU2_disj_x : x ∉ U2 := by
        intro hxU2; rcases Finset.mem_union.mp hxU2 with hx2 | hxL2
        · exact (Finset.mem_erase.mp hx2).1 rfl
        · obtain ⟨c, hc, hxc⟩ := mem_listUnion.mp hxL2
          exact Finset.disjoint_left.mp (hd.disj_S c (List.mem_filter.mp hc).1) hxc hxS
      have hU12_d : Disjoint U1 U2 := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        rcases Finset.mem_union.mp hz1 with hzS1 | hzL1
        · rcases Finset.mem_union.mp hz2 with hzS2 | hzL2
          · exact Finset.disjoint_left.mp hS12_d hzS1 hzS2
          · obtain ⟨c, hc, hzc⟩ := mem_listUnion.mp hzL2
            exact Finset.disjoint_left.mp (hd.disj_S c (List.mem_filter.mp hc).1) hzc (hS1_sub hzS1)
        · obtain ⟨c1, hc1, hzc1⟩ := mem_listUnion.mp hzL1
          rcases Finset.mem_union.mp hz2 with hzS2 | hzL2
          · exact Finset.disjoint_left.mp (hd.disj_S c1 (List.mem_filter.mp hc1).1) hzc1 (hS2_sub hzS2)
          · obtain ⟨c2, hc2, hzc2⟩ := mem_listUnion.mp hzL2
            have h1 := List.mem_filter.mp hc1
            have h2 := List.mem_filter.mp hc2
            have hne : c1 ≠ c2 := fun heq => by subst heq; exact hp12_disj c1 h1.1 ⟨h1.2, h2.2⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1.1
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2.1
            have hdij : Disjoint L[i] L[j] := by
              rcases lt_trichotomy i j with hlt | heq | hgt
              · exact List.pairwise_iff_getElem.mp hd.pw i j hi hj hlt
              · exact absurd (by subst heq; rfl) hne
              · exact (List.pairwise_iff_getElem.mp hd.pw j i hj hi hgt).symm
            exact Finset.disjoint_left.mp hdij hzc1 hzc2
      have hU1_disj_Lx : ∀ c ∈ Lx, Disjoint U1 c := by
        intro c hc; rw [Finset.disjoint_left]; intro z hzU hzc
        have hcx := List.mem_filter.mp hc
        rcases Finset.mem_union.mp hzU with hzS1 | hzL1
        · exact Finset.disjoint_left.mp (hd.disj_S c hcx.1) hzc (hS1_sub hzS1)
        · obtain ⟨c1, hc1, hzc1⟩ := mem_listUnion.mp hzL1
          have h1 := List.mem_filter.mp hc1
          have hne : c1 ≠ c := fun heq => by subst heq; simp [h1.2] at hcx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1.1
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcx.1
          have hdij : Disjoint L[i] L[j] := by
            rcases lt_trichotomy i j with hlt | heq | hgt
            · exact List.pairwise_iff_getElem.mp hd.pw i j hi hj hlt
            · exact absurd (by subst heq; rfl) hne
            · exact (List.pairwise_iff_getElem.mp hd.pw j i hj hi hgt).symm
          exact Finset.disjoint_left.mp hdij hzc1 hzc
      have hU2_disj_Lx : ∀ c ∈ Lx, Disjoint U2 c := by
        intro c hc; rw [Finset.disjoint_left]; intro z hzU hzc
        have hcx := List.mem_filter.mp hc
        rcases Finset.mem_union.mp hzU with hzS2 | hzL2
        · exact Finset.disjoint_left.mp (hd.disj_S c hcx.1) hzc (hS2_sub hzS2)
        · obtain ⟨c2, hc2, hzc2⟩ := mem_listUnion.mp hzL2
          have h2 := List.mem_filter.mp hc2
          have hne : c2 ≠ c := fun heq => by subst heq; simp [h2.2] at hcx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h2.1
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcx.1
          have hdij : Disjoint L[i] L[j] := by
            rcases lt_trichotomy i j with hlt | heq | hgt
            · exact List.pairwise_iff_getElem.mp hd.pw i j hi hj hlt
            · exact absurd (by subst heq; rfl) hne
            · exact (List.pairwise_iff_getElem.mp hd.pw j i hj hi hgt).symm
          exact Finset.disjoint_left.mp hdij hzc2 hzc
      -- Edges from `U1` to `U2` or `Lx` are impossible, and edges from `U1` to `B1` hit only `x`!
      have hnoU12 : ∀ u ∈ U1, ∀ v ∈ U2, ¬ G.Adj u v := by
        intro u hu v hv hadj
        rcases Finset.mem_union.mp hu with huS1 | huL1
        · rcases Finset.mem_union.mp hv with hvS2 | hvL2
          · exact hnoS12 u huS1 v hvS2 hadj
          · obtain ⟨c2, hc2, hvc2⟩ := mem_listUnion.mp hvL2
            exact Finset.disjoint_left.mp hS12_d huS1 (hL2_onlyS2 c2 hc2 v hvc2 u (hS1_sub huS1) hadj.symm)
        · obtain ⟨c1, hc1, huc1⟩ := mem_listUnion.mp huL1
          rcases Finset.mem_union.mp hv with hvS2 | hvL2
          · exact Finset.disjoint_left.mp hS12_d (hL1_onlyS1 c1 hc1 u huc1 v (hS2_sub hvS2) hadj) hvS2
          · obtain ⟨c2, hc2, hvc2⟩ := mem_listUnion.mp hvL2
            have h1 := List.mem_filter.mp hc1
            have h2 := List.mem_filter.mp hc2
            have hne : c1 ≠ c2 := fun heq => by subst heq; exact hp12_disj c1 h1.1 ⟨h1.2, h2.2⟩
            exact no_cross_of_mem_disj hd h1.1 h2.1 hne huc1 hvc2 hadj
      have hnoU1_Lx : ∀ u ∈ U1, ∀ c ∈ Lx, ∀ v ∈ c, ¬ G.Adj u v := by
        intro u hu c hc v hv hadj
        rcases Finset.mem_union.mp hu with huS1 | huL1
        · have heq := hLx_onlyx c hc v hv u (hS1_sub huS1) hadj.symm
          exact (Finset.mem_erase.mp huS1).1 heq
        · obtain ⟨c1, hc1, huc1⟩ := mem_listUnion.mp huL1
          have h1 := List.mem_filter.mp hc1
          have hcx := List.mem_filter.mp hc
          have hne : c1 ≠ c := fun heq => by subst heq; simp [h1.2] at hcx
          exact no_cross_of_mem_disj hd h1.1 hcx.1 hne huc1 hv hadj
      have hnoU2_Lx : ∀ u ∈ U2, ∀ c ∈ Lx, ∀ v ∈ c, ¬ G.Adj u v := by
        intro u hu c hc v hv hadj
        rcases Finset.mem_union.mp hu with huS2 | huL2
        · have heq := hLx_onlyx c hc v hv u (hS2_sub huS2) hadj.symm
          exact (Finset.mem_erase.mp huS2).1 heq
        · obtain ⟨c2, hc2, huc2⟩ := mem_listUnion.mp huL2
          have h2 := List.mem_filter.mp hc2
          have hcx := List.mem_filter.mp hc
          have hne : c2 ≠ c := fun heq => by subst heq; simp [h2.2] at hcx
          exact no_cross_of_mem_disj hd h2.1 hcx.1 hne huc2 hv hadj
      have hw_sum : (U1.filter w).card + (U2.filter w).card ≤ 2 * W + 1 := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hU12_d), ← Finset.filter_union]
        exact (Finset.card_le_card (Finset.filter_subset_filter w (Finset.subset_univ _))).trans htot
      have hScard_eq : Fintype.card (S : Set V) = S.card := by simp
      have hA1_lt : A1.card ≤ k := by rw [hA1_card]; omega
      have hB1_lt : B1.card ≤ k := by rw [hB1_card]; omega
      have hcover_all : ∀ z : V, z = x ∨ z ∈ U1 ∨ z ∈ U2 ∨ z ∈ listUnion Lx := by
        intro z
        have hz : z ∈ S ∪ listUnion L := by rw [hd.cover]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hz with hzS | hzL
        · rcases hS_part z hzS with rfl | h1 | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Finset.mem_union_left _ h1))
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ h2)))
        · obtain ⟨c, hc, hzc⟩ := mem_listUnion.mp hzL
          by_cases hp1 : p1 c = true
          · exact Or.inr (Or.inl (Finset.mem_union_right _ (mem_listUnion.mpr ⟨c, List.mem_filter.mpr ⟨hc, hp1⟩, hzc⟩)))
          · by_cases hp2 : p2 c = true
            · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ (mem_listUnion.mpr ⟨c, List.mem_filter.mpr ⟨hc, hp2⟩, hzc⟩))))
            · exact Or.inr (Or.inr (Or.inr (mem_listUnion.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hp1, hp2]⟩, hzc⟩)))
      have hpw_L1x : (L1 ++ Lx).Pairwise Disjoint := by
        rw [List.pairwise_append]
        refine ⟨pairwise_of_filter _ hd.pw, pairwise_of_filter _ hd.pw, ?_⟩
        intro c1 hc1 c2 hc2
        have h1 := List.mem_filter.mp hc1; have h2 := List.mem_filter.mp hc2
        have hne : c1 ≠ c2 := fun heq => by subst heq; simp [h1.2] at h2
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1.1
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2.1
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact List.pairwise_iff_getElem.mp hd.pw i j hi hj hlt
        · exact absurd (by subst heq; rfl) hne
        · exact (List.pairwise_iff_getElem.mp hd.pw j i hj hi hgt).symm
      have hpw_L2x : (L2 ++ Lx).Pairwise Disjoint := by
        rw [List.pairwise_append]
        refine ⟨pairwise_of_filter _ hd.pw, pairwise_of_filter _ hd.pw, ?_⟩
        intro c1 hc1 c2 hc2
        have h1 := List.mem_filter.mp hc1; have h2 := List.mem_filter.mp hc2
        have hne : c1 ≠ c2 := fun heq => by subst heq; simp [h1.2] at h2
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1.1
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2.1
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact List.pairwise_iff_getElem.mp hd.pw i j hi hj hlt
        · exact absurd (by subst heq; rfl) hne
        · exact (List.pairwise_iff_getElem.mp hd.pw j i hj hi hgt).symm
      by_cases hw1 : (U1.filter w).card ≤ W
      · by_cases hw2 : (U2.filter w).card ≤ W
        · -- Both `U1, U2` have weight `<= W`: shrink `S` to `{x}`!
          have hpw_x : (U1 :: U2 :: Lx).Pairwise Disjoint := by
            rw [List.pairwise_cons, List.pairwise_cons]
            refine ⟨?_, hU2_disj_Lx, pairwise_of_filter _ hd.pw⟩
            intro c hc; rcases List.mem_cons.mp hc with rfl | hcx
            · exact hU12_d
            · exact hU1_disj_Lx c hcx
          refine ih {x} (U1 :: U2 :: Lx) (by simp; omega) ⟨?_, ?_, hpw_x, ?_, ?_, ?_, ?_⟩
          · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
            · exact hU1_ne
            · rcases List.mem_cons.mp hc' with rfl | hcx
              · exact hU2_ne
              · exact hd.nonempty c (List.mem_filter.mp hcx).1
          · intro c hc; rw [Finset.disjoint_singleton_right]
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact hU1_disj_x
            · rcases List.mem_cons.mp hc' with rfl | hcx
              · exact hU2_disj_x
              · exact fun hx' => Finset.disjoint_left.mp (hd.disj_S c (List.mem_filter.mp hcx).1) hx' hxS
          · ext z; simp only [listUnion, Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true]
            rcases hcover_all z with rfl | h1 | h2 | hx'
            · exact Or.inl rfl
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Or.inl h2))
            · exact Or.inr (Or.inr (Or.inr hx'))
          · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
            · exact hw1
            · rcases List.mem_cons.mp hc' with rfl | hcx
              · exact hw2
              · exact hd.weight_le c (List.mem_filter.mp hcx).1
          · intro i j hij u hu v hv
            by_cases hi0 : i.val = 0
            · have hu' : u ∈ U1 := by simpa [hi0] using hu
              by_cases hj1 : j.val = 1
              · exact hnoU12 u hu' v (by simpa [hj1] using hv)
              · have hjge2 : 2 ≤ j.val := by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
                obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 2 := ⟨j.val - 2, by omega⟩
                have hj'lt : j' < Lx.length := by have := j.isLt; simp only [List.length_cons] at this; omega
                exact hnoU1_Lx u hu' Lx[j'] (List.getElem_mem hj'lt) v (by simpa [hj'] using hv)
            · by_cases hi1 : i.val = 1
              · have hu' : u ∈ U2 := by simpa [hi1] using hu
                by_cases hj0 : j.val = 0
                · exact fun h => hnoU12 v (by simpa [hj0] using hv) u hu' h.symm
                · have hjge2 : 2 ≤ j.val := by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
                  obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 2 := ⟨j.val - 2, by omega⟩
                  have hj'lt : j' < Lx.length := by have := j.isLt; simp only [List.length_cons] at this; omega
                  exact hnoU2_Lx u hu' Lx[j'] (List.getElem_mem hj'lt) v (by simpa [hj'] using hv)
              · obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 2 := ⟨i.val - 2, by omega⟩
                have hi'lt : i' < Lx.length := by have := i.isLt; simp only [List.length_cons] at this; omega
                have hu' : u ∈ Lx[i'] := by simpa [hi'] using hu
                by_cases hj0 : j.val = 0
                · exact fun h => hnoU1_Lx v (by simpa [hj0] using hv) Lx[i'] (List.getElem_mem hi'lt) u hu' h.symm
                · by_cases hj1 : j.val = 1
                  · exact fun h => hnoU2_Lx v (by simpa [hj1] using hv) Lx[i'] (List.getElem_mem hi'lt) u hu' h.symm
                  · obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 2 := ⟨j.val - 2, by omega⟩
                    have hj'lt : j' < Lx.length := by have := j.isLt; simp only [List.length_cons] at this; omega
                    exact no_cross_of_sublist_nodup hd (fun c hc => (List.mem_filter.mp hc).1)
                      (pairwise_of_filter _ hd.pw) ⟨i', hi'lt⟩ ⟨j', hj'lt⟩
                      (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) u hu' v (by simpa [hj'] using hv)
          · intro c _; exact ⟨x, fun _ _ s hs _ => Finset.mem_singleton.mp hs⟩
        · -- `U1` has weight `<= W`, shrink `S` to `B1` with `U1 :: (L2 ++ Lx)`!
          have hpw_new : (U1 :: (L2 ++ Lx)).Pairwise Disjoint := by
            rw [List.pairwise_cons]
            refine ⟨fun c hc => ?_, hpw_L2x⟩
            rcases List.mem_append.mp hc with hc2 | hcx
            · exact hU12_d.mono_right (fun z hz => Finset.mem_union_right _ (mem_listUnion.mpr ⟨c, hc2, hz⟩))
            · exact hU1_disj_Lx c hcx
          refine ih B1 (U1 :: (L2 ++ Lx)) hB1_lt ⟨?_, ?_, hpw_new, ?_, ?_, ?_, ?_⟩
          · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
            · exact hU1_ne
            · rcases List.mem_append.mp hc' with hc2 | hcx
              · exact hd.nonempty c (List.mem_filter.mp hc2).1
              · exact hd.nonempty c (List.mem_filter.mp hcx).1
          · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
            · rw [Finset.disjoint_left]; intro z hzU hzB
              by_cases hzx : z = x
              · subst hzx; exact hU1_disj_x hzU
              · exact Finset.disjoint_left.mp hU12_d hzU (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzx, hzB⟩))
            · rcases List.mem_append.mp hc' with hc2 | hcx
              · exact (hd.disj_S c (List.mem_filter.mp hc2).1).mono_right hB1_sub
              · exact (hd.disj_S c (List.mem_filter.mp hcx).1).mono_right hB1_sub
          · ext z; simp only [listUnion, listUnion_append, Finset.mem_union, Finset.mem_univ, iff_true]
            rcases hcover_all z with rfl | h1 | h2 | hx'
            · exact Or.inl hxB1
            · exact Or.inr (Or.inl h1)
            · rcases Finset.mem_union.mp h2 with hS2' | hL2'
              · exact Or.inl (Finset.mem_erase.mp hS2').2
              · exact Or.inr (Or.inr (Or.inl hL2'))
            · exact Or.inr (Or.inr (Or.inr hx'))
          · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
            · exact hw1
            · rcases List.mem_append.mp hc' with hc2 | hcx
              · exact hd.weight_le c (List.mem_filter.mp hc2).1
              · exact hd.weight_le c (List.mem_filter.mp hcx).1
          · intro i j hij u hu v hv
            by_cases hi0 : i.val = 0
            · have hu' : u ∈ U1 := by simpa [hi0] using hu
              have hjpos : 0 < j.val := by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
              obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 1 := ⟨j.val - 1, by omega⟩
              have hj'lt : j' < (L2 ++ Lx).length := by have := j.isLt; simp only [List.length_cons] at this; omega
              have hmem : (L2 ++ Lx)[j'] ∈ L2 ++ Lx := List.getElem_mem hj'lt
              have hv' : v ∈ (L2 ++ Lx)[j'] := by simpa [hj'] using hv
              rcases List.mem_append.mp hmem with hc2 | hcx
              · exact hnoU12 u hu' v (Finset.mem_union_right _ (mem_listUnion.mpr ⟨_, hc2, hv'⟩))
              · exact hnoU1_Lx u hu' _ hcx v hv'
            · by_cases hj0 : j.val = 0
              · have hv' : v ∈ U1 := by simpa [hj0] using hv
                obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, by omega⟩
                have hi'lt : i' < (L2 ++ Lx).length := by have := i.isLt; simp only [List.length_cons] at this; omega
                have hmem : (L2 ++ Lx)[i'] ∈ L2 ++ Lx := List.getElem_mem hi'lt
                have hu' : u ∈ (L2 ++ Lx)[i'] := by simpa [hi'] using hu
                rcases List.mem_append.mp hmem with hc2 | hcx
                · exact fun h => hnoU12 v hv' u (Finset.mem_union_right _ (mem_listUnion.mpr ⟨_, hc2, hu'⟩)) h.symm
                · exact fun h => hnoU1_Lx v hv' _ hcx u hu' h.symm
              · obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, by omega⟩
                obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 1 := ⟨j.val - 1, by omega⟩
                have hi'lt : i' < (L2 ++ Lx).length := by have := i.isLt; simp only [List.length_cons] at this; omega
                have hj'lt : j' < (L2 ++ Lx).length := by have := j.isLt; simp only [List.length_cons] at this; omega
                exact no_cross_of_sublist_nodup hd
                  (fun c hc => by rcases List.mem_append.mp hc with h | h <;> exact (List.mem_filter.mp h).1)
                  hpw_L2x ⟨i', hi'lt⟩ ⟨j', hj'lt⟩
                  (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                  u (by simpa [hi'] using hu) v (by simpa [hj'] using hv)
          · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
            · refine ⟨x, fun u hu s hs hadj => ?_⟩
              by_contra hsx
              exact hnoU12 u hu s (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hsx, hs⟩)) hadj
            · have hcL : c ∈ L := by rcases List.mem_append.mp hc' with h | h <;> exact (List.mem_filter.mp h).1
              obtain ⟨v, hv⟩ := hd.att_le_one c hcL
              exact ⟨v, fun u hu s hs hadj => hv u hu s (hB1_sub hs) hadj⟩
      · -- `U2` has weight `<= W`: shrink `S` to `A1` with `U2 :: (L1 ++ Lx)`!
        have hw2 : (U2.filter w).card ≤ W := by omega
        have hpw_new : (U2 :: (L1 ++ Lx)).Pairwise Disjoint := by
          rw [List.pairwise_cons]
          refine ⟨fun c hc => ?_, hpw_L1x⟩
          rcases List.mem_append.mp hc with hc1 | hcx
          · exact hU12_d.symm.mono_right (fun z hz => Finset.mem_union_right _ (mem_listUnion.mpr ⟨c, hc1, hz⟩))
          · exact hU2_disj_Lx c hcx
        refine ih A1 (U2 :: (L1 ++ Lx)) hA1_lt ⟨?_, ?_, hpw_new, ?_, ?_, ?_, ?_⟩
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
          · exact hU2_ne
          · rcases List.mem_append.mp hc' with hc1 | hcx
            · exact hd.nonempty c (List.mem_filter.mp hc1).1
            · exact hd.nonempty c (List.mem_filter.mp hcx).1
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
          · rw [Finset.disjoint_left]; intro z hzU hzA
            by_cases hzx : z = x
            · subst hzx; exact hU2_disj_x hzU
            · exact Finset.disjoint_left.mp hU12_d.symm hzU (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzx, hzA⟩))
          · rcases List.mem_append.mp hc' with hc1 | hcx
            · exact (hd.disj_S c (List.mem_filter.mp hc1).1).mono_right hA1_sub
            · exact (hd.disj_S c (List.mem_filter.mp hcx).1).mono_right hA1_sub
        · ext z; simp only [listUnion, listUnion_append, Finset.mem_union, Finset.mem_univ, iff_true]
          rcases hcover_all z with rfl | h1 | h2 | hx'
          · exact Or.inl hxA1
          · rcases Finset.mem_union.mp h1 with hS1' | hL1'
            · exact Or.inl (Finset.mem_erase.mp hS1').2
            · exact Or.inr (Or.inr (Or.inl hL1'))
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inr hx'))
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
          · exact hw2
          · rcases List.mem_append.mp hc' with hc1 | hcx
            · exact hd.weight_le c (List.mem_filter.mp hc1).1
            · exact hd.weight_le c (List.mem_filter.mp hcx).1
        · intro i j hij u hu v hv
          by_cases hi0 : i.val = 0
          · have hu' : u ∈ U2 := by simpa [hi0] using hu
            have hjpos : 0 < j.val := by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
            obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 1 := ⟨j.val - 1, by omega⟩
            have hj'lt : j' < (L1 ++ Lx).length := by have := j.isLt; simp only [List.length_cons] at this; omega
            have hmem : (L1 ++ Lx)[j'] ∈ L1 ++ Lx := List.getElem_mem hj'lt
            have hv' : v ∈ (L1 ++ Lx)[j'] := by simpa [hj'] using hv
            rcases List.mem_append.mp hmem with hc1 | hcx
            · exact fun h => hnoU12 v (Finset.mem_union_right _ (mem_listUnion.mpr ⟨_, hc1, hv'⟩)) u hu' h.symm
            · exact hnoU2_Lx u hu' _ hcx v hv'
          · by_cases hj0 : j.val = 0
            · have hv' : v ∈ U2 := by simpa [hj0] using hv
              obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, by omega⟩
              have hi'lt : i' < (L1 ++ Lx).length := by have := i.isLt; simp only [List.length_cons] at this; omega
              have hmem : (L1 ++ Lx)[i'] ∈ L1 ++ Lx := List.getElem_mem hi'lt
              have hu' : u ∈ (L1 ++ Lx)[i'] := by simpa [hi'] using hu
              rcases List.mem_append.mp hmem with hc1 | hcx
              · exact hnoU12 u (Finset.mem_union_right _ (mem_listUnion.mpr ⟨_, hc1, hu'⟩)) v hv'
              · exact fun h => hnoU2_Lx v hv' _ hcx u hu' h.symm
            · obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, by omega⟩
              obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 1 := ⟨j.val - 1, by omega⟩
              have hi'lt : i' < (L1 ++ Lx).length := by have := i.isLt; simp only [List.length_cons] at this; omega
              have hj'lt : j' < (L1 ++ Lx).length := by have := j.isLt; simp only [List.length_cons] at this; omega
              exact no_cross_of_sublist_nodup hd
                (fun c hc => by rcases List.mem_append.mp hc with h | h <;> exact (List.mem_filter.mp h).1)
                hpw_L1x ⟨i', hi'lt⟩ ⟨j', hj'lt⟩
                (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                u (by simpa [hi'] using hu) v (by simpa [hj'] using hv)
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
          · refine ⟨x, fun u hu s hs hadj => ?_⟩
            by_contra hsx
            exact hnoU12 s (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hsx, hs⟩)) u hu hadj.symm
          · have hcL : c ∈ L := by rcases List.mem_append.mp hc' with h | h <;> exact (List.mem_filter.mp h).1
            obtain ⟨v, hv⟩ := hd.att_le_one c hcL
            exact ⟨v, fun u hu s hs hadj => hv u hu s (hA1_sub hs) hadj⟩
    · -- Case 3: `|S| = 2`, complete `K_2`
      refine ⟨S, L, hd, Or.inr (Or.inl ⟨by simpa using hcard2, fun u hu v hv huv =>
        hK2 ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h))⟩)⟩
    · -- Case 4: `G.induce S` is 2-connected!
      exact ⟨S, L, hd, Or.inr (Or.inr h2c)⟩

/-! ### Part 2: Reindexing Induced Bipartite Subgraphs to `Fin a ⊕ Fin b` -/

private lemma restrict_bip_gEG {A B m : ℕ} (hm : 5 ≤ m) (hH1 : ∀ m a b : ℕ, 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3)))
    (G : SimpleGraph (Fin A ⊕ Fin B))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hno : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G))
    (SA : Finset (Fin A)) (SY : Finset (Fin B)) :
    bipEdgesSub G SA SY ≤ gEG m SA.card SY.card := by
  let eA : Fin SA.card ≃ {x : Fin A // x ∈ SA} := SA.equivFin.symm
  let eY : Fin SY.card ≃ {y : Fin B // y ∈ SY} := SY.equivFin.symm
  let emb : Fin SA.card ⊕ Fin SY.card ↪ Fin A ⊕ Fin B :=
    ⟨Sum.map (fun i => (eA i).1) (fun j => (eY j).1), by
      intro u v huv; cases u <;> cases v <;> simp at huv
      · exact congrArg Sum.inl huv
      · exact congrArg Sum.inr huv⟩
  let G' : SimpleGraph (Fin SA.card ⊕ Fin SY.card) := G.comap emb
  have hbip' : ∀ u v, G'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v hadj
    have h := hbip (emb u) (emb v) hadj
    cases u <;> cases v <;> exact h
  have hcopy : G' ⊑ G := ⟨⟨⟨emb, fun h => h⟩, emb.injective⟩⟩
  have hno' : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G') := fun k hk hc => hno k hk (hc.trans hcopy)
  have hcard : bipEdgesSub G SA SY =
      (Finset.univ.filter fun p : Fin SA.card × Fin SY.card =>
        G'.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    unfold bipEdgesSub
    symm
    refine Finset.card_bij (fun p _ => ((eA p.1).1, (eY p.2).1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(eA p.1).2, (eY p.2).2, hp⟩
    · intro p1 _ p2 _ heq
      exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst heq)))
        (eY.injective (Subtype.ext (congrArg Prod.snd heq)))
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(eA.symm ⟨q.1, hq.1⟩, eY.symm ⟨q.2, hq.2.1⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show G.Adj (Sum.inl (eA (eA.symm ⟨q.1, hq.1⟩)).1) (Sum.inr (eY (eY.symm ⟨q.2, hq.2.1⟩)).1)
        simp [hq.2.2]
      · ext <;> simp
  rw [hcard]
  exact hH1 m SA.card SY.card hm G' hbip' hno'

private lemma restrict_bip_twoConn {A B m : ℕ} (hm : 5 ≤ m) (hH2 : ∀ m a b : ℕ, 5 ≤ m → m + 1 ≤ min a b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (3 ≤ Fintype.card (Fin a ⊕ Fin b) ∧
        ∀ v : Fin a ⊕ Fin b, (G.induce {u : Fin a ⊕ Fin b | u ≠ v}).Connected) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        max ((m - 1) * max a b + min a b - (m - 1))
          (((m + 1) / 2) * (a + b - (m + 1) / 2)))
    (G : SimpleGraph (Fin A ⊕ Fin B))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hno : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G))
    (S : Finset (Fin A ⊕ Fin B))
    (SA : Finset (Fin A)) (SY : Finset (Fin B))
    (hSA : ∀ x, x ∈ SA ↔ Sum.inl x ∈ S) (hSY : ∀ y, y ∈ SY ↔ Sum.inr y ∈ S)
    (hmin : m + 1 ≤ min SA.card SY.card)
    (h2c : IsTwoConn (G.induce (S : Set (Fin A ⊕ Fin B)))) :
    bipEdgesSub G SA SY ≤
      max ((m - 1) * max SA.card SY.card + min SA.card SY.card - (m - 1))
        (((m + 1) / 2) * (SA.card + SY.card - (m + 1) / 2)) := by
  let eA : Fin SA.card ≃ {x : Fin A // x ∈ SA} := SA.equivFin.symm
  let eY : Fin SY.card ≃ {y : Fin B // y ∈ SY} := SY.equivFin.symm
  let eS : Fin SA.card ⊕ Fin SY.card ≃ (S : Set (Fin A ⊕ Fin B)) :=
    { toFun := fun u => match u with
        | Sum.inl i => ⟨Sum.inl (eA i).1, (hSA _).mp (eA i).2⟩
        | Sum.inr j => ⟨Sum.inr (eY j).1, (hSY _).mp (eY j).2⟩
      invFun := fun v => match hv : v.val with
        | Sum.inl x => Sum.inl (eA.symm ⟨x, (hSA x).mpr (hv ▸ v.2)⟩)
        | Sum.inr y => Sum.inr (eY.symm ⟨y, (hSY y).mpr (hv ▸ v.2)⟩)
      left_inv := fun u => by cases u <;> simp
      right_inv := fun ⟨v0, hv0⟩ => by cases v0 <;> apply Subtype.ext <;> simp }
  let emb : Fin SA.card ⊕ Fin SY.card ↪ Fin A ⊕ Fin B :=
    ⟨fun u => (eS u).val, fun u v h => eS.injective (Subtype.ext h)⟩
  let G' : SimpleGraph (Fin SA.card ⊕ Fin SY.card) := G.comap emb
  have hbip' : ∀ u v, G'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v hadj
    have h := hbip (emb u) (emb v) hadj
    cases u <;> cases v <;> exact h
  have hcopy : G' ⊑ G := ⟨⟨⟨emb, fun h => h⟩, emb.injective⟩⟩
  have hno' : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G') := fun k hk hc => hno k hk (hc.trans hcopy)
  have h2c' : 3 ≤ Fintype.card (Fin SA.card ⊕ Fin SY.card) ∧
      ∀ v : Fin SA.card ⊕ Fin SY.card, (G'.induce {u | u ≠ v}).Connected := by
    refine ⟨by rw [Fintype.card_congr eS]; exact h2c.1, ?_⟩
    intro v
    have hconn := h2c.2 (eS v)
    let iso : (G'.induce {u | u ≠ v}) ≃g ((G.induce (S : Set (Fin A ⊕ Fin B))).induce {w | w ≠ eS v}) :=
      { toFun := fun u => ⟨eS u.val, fun h => u.2 (eS.injective h)⟩
        invFun := fun w => ⟨eS.symm w.val, fun h => w.2 (by simpa using congrArg eS h)⟩
        left_inv := fun u => Subtype.ext (eS.symm_apply_apply _)
        right_inv := fun w => Subtype.ext (eS.apply_symm_apply _)
        map_rel_iff' := by intro u1 u2; rfl }
    exact iso.symm.connected_iff.mp hconn
  have hcard : bipEdgesSub G SA SY =
      (Finset.univ.filter fun p : Fin SA.card × Fin SY.card =>
        G'.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    unfold bipEdgesSub
    symm
    refine Finset.card_bij (fun p _ => ((eA p.1).1, (eY p.2).1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(eA p.1).2, (eY p.2).2, hp⟩
    · intro p1 _ p2 _ heq
      exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst heq)))
        (eY.injective (Subtype.ext (congrArg Prod.snd heq)))
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(eA.symm ⟨q.1, hq.1⟩, eY.symm ⟨q.2, hq.2.1⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show G.Adj (Sum.inl (eA (eA.symm ⟨q.1, hq.1⟩)).1) (Sum.inr (eY (eY.symm ⟨q.2, hq.2.1⟩)).1)
        simp [hq.2.2]
      · ext <;> simp
  rw [hcard]
  exact hH2 m SA.card SY.card hm hmin G' hbip' h2c' hno'

/-! ### Part 3: Component Bounds and Pure Closed-Form Algebra (`m >= 5`) -/

private lemma gEG_comm (m a b : ℕ) : gEG m a b = gEG m b a := by
  unfold gEG; rw [min_comm, max_comm, mul_comm, add_comm a b]

private lemma hComp_comm (m a b : ℕ) : hComp m a b = hComp m b a := by
  unfold hComp
  rw [gEG_comm m a b, gEG_comm m (a + 1) b, gEG_comm m a (b + 1)]
  exact congrArg (max _) (max_comm _ _)

private lemma hComp_lin_gt (m a b : ℕ) (hm : 5 ≤ m) (ha : a ≤ 2 * m - 1) (hba : b < a) :
    hComp m a b ≤ (m - 1) * a + b := by
  unfold hComp gEG
  have h1 : (if min a b ≤ m - 1 then a * b
      else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
      else (m - 1) * (a + b - (2 * m - 3))) ≤ (m - 1) * a + b := by
    rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
    split_ifs with h1a h1b
    · zify [show 1 ≤ m by omega] at h1a ⊢; nlinarith only [h1a]
    · omega
    · omega
  have h2 : (if 0 < b then (if min (a + 1) b ≤ m - 1 then (a + 1) * b
      else if min (a + 1) b ≤ 2 * m - 2 then (m - 1) * max (a + 1) b + min (a + 1) b - (m - 1)
      else (m - 1) * (a + 1 + b - (2 * m - 3))) else 0) ≤ (m - 1) * a + b := by
    split_ifs with hb h2a h2b
    · rw [Nat.min_eq_right (by omega)] at h2a
      zify [show 1 ≤ m by omega] at h2a ⊢; nlinarith only [h2a]
    · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
      have hsub : m - 1 ≤ (m - 1) * (a + 1) + b := by nlinarith
      zify [hsub, show 1 ≤ m by omega] at hm hba ⊢; linarith only [hm, hba]
    · rw [Nat.min_eq_right (by omega)] at h2b; omega
    · omega
  have h3 : (if 0 < a then (if min a (b + 1) ≤ m - 1 then a * (b + 1)
      else if min a (b + 1) ≤ 2 * m - 2 then (m - 1) * max a (b + 1) + min a (b + 1) - (m - 1)
      else (m - 1) * (a + (b + 1) - (2 * m - 3))) else 0) ≤ (m - 1) * a + b := by
    split_ifs with ha0 h3a h3b
    · rw [Nat.min_eq_right (by omega)] at h3a
      zify [show 1 ≤ m by omega] at h3a ⊢; nlinarith only [h3a]
    · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
      omega
    · rw [Nat.min_eq_right (by omega)] at h3b
      have hae : a = 2 * m - 1 := by omega
      have hbe : b = 2 * m - 2 := by omega
      subst hae; subst hbe
      have hsub : 2 * m - 3 ≤ 2 * m - 1 + (2 * m - 2 + 1) := by omega
      zify [hsub, show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 2 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm ⊢
      nlinarith only [hm]
    · omega
  omega

private lemma hComp_lin_eq (m a b : ℕ) (hm : 5 ≤ m) (ha : a ≤ 2 * m - 1) (hba : b ≤ a) :
    hComp m a b ≤ (m - 1) * a + b + (if a = 2 * m - 1 ∧ b = 2 * m - 1 then m - 2 else 0) := by
  by_cases hlt : b < a
  · have := hComp_lin_gt m a b hm ha hlt
    have hnot : ¬ (a = 2 * m - 1 ∧ b = 2 * m - 1) := by omega
    simp only [hnot, ↓reduceIte, add_zero]; exact this
  · have hbe : b = a := by omega
    subst b
    unfold hComp gEG
    have h1 : (if min a a ≤ m - 1 then a * a
        else if min a a ≤ 2 * m - 2 then (m - 1) * max a a + min a a - (m - 1)
        else (m - 1) * (a + a - (2 * m - 3))) ≤
        (m - 1) * a + a + (if a = 2 * m - 1 ∧ a = 2 * m - 1 then m - 2 else 0) := by
      simp only [min_self, max_self]
      split_ifs with h1a h1b h1c h1d h1e
      · zify [show 1 ≤ m by omega] at h1a ⊢; nlinarith only [h1a]
      · zify [show 1 ≤ m by omega] at h1a ⊢; nlinarith only [h1a]
      · omega
      · omega
      · have hae : a = 2 * m - 1 := by omega
        subst hae
        have hsub : 2 * m - 3 ≤ 2 * m - 1 + (2 * m - 1) := by omega
        zify [hsub, show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm ⊢
        nlinarith only [hm]
      · omega
    have h2 : (if 0 < a then (if min (a + 1) a ≤ m - 1 then (a + 1) * a
        else if min (a + 1) a ≤ 2 * m - 2 then (m - 1) * max (a + 1) a + min (a + 1) a - (m - 1)
        else (m - 1) * (a + 1 + a - (2 * m - 3))) else 0) ≤
        (m - 1) * a + a + (if a = 2 * m - 1 ∧ a = 2 * m - 1 then m - 2 else 0) := by
      rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
      split_ifs with ha0 h2a h2b h2c h2d h2e
      · zify [show 1 ≤ m by omega] at h2a ⊢; nlinarith only [h2a]
      · zify [show 1 ≤ m by omega] at h2a ⊢; nlinarith only [h2a]
      · have hsub : m - 1 ≤ (m - 1) * (a + 1) + a := by nlinarith
        zify [hsub, show 1 ≤ m by omega, show 2 ≤ m by omega] at hm ⊢; linarith only [hm]
      · have hsub : m - 1 ≤ (m - 1) * (a + 1) + a := by nlinarith
        zify [hsub, show 1 ≤ m by omega] at hm ⊢; linarith only [hm]
      · have hae : a = 2 * m - 1 := by omega
        subst hae
        have hsub : 2 * m - 3 ≤ 2 * m - 1 + 1 + (2 * m - 1) := by omega
        zify [hsub, show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm ⊢
        nlinarith only [hm]
      · omega
      · omega
      · omega
    have h3 : (if 0 < a then (if min a (a + 1) ≤ m - 1 then a * (a + 1)
        else if min a (a + 1) ≤ 2 * m - 2 then (m - 1) * max a (a + 1) + min a (a + 1) - (m - 1)
        else (m - 1) * (a + (a + 1) - (2 * m - 3))) else 0) ≤
        (m - 1) * a + a + (if a = 2 * m - 1 ∧ a = 2 * m - 1 then m - 2 else 0) := by
      have : (if 0 < a then gEG m a (a + 1) else 0) = (if 0 < a then gEG m (a + 1) a else 0) := by
        split_ifs <;> [exact gEG_comm m a (a + 1); rfl]
      exact this ▸ h2
    omega

private lemma hComp_col_cap (m cap a b : ℕ) (hm : 5 ≤ m) (ha : a ≤ cap) (hba : b ≤ a) :
    hComp m a b ≤ cap * b + a := by
  have hg_le : ∀ x y : ℕ, gEG m x y ≤ x * y := by
    intro x y; unfold gEG
    split_ifs with h1 h2
    · exact le_rfl
    · have : (m - 1) * max x y + min x y - (m - 1) ≤ max x y * min x y := by
        have hsub : m - 1 ≤ (m - 1) * max x y + min x y := by omega
        zify [hsub, show 1 ≤ m by omega] at h1 ⊢
        have : (0 : ℤ) ≤ (max (x : ℤ) y - 1) * (min (x : ℤ) y - (m - 1)) :=
          mul_nonneg (by omega) (by omega)
        linarith only [this]
      rwa [max_mul_min] at this
    · have hmn : 2 * m - 1 ≤ min x y := by omega
      have hmx : 2 * m - 1 ≤ max x y := by omega
      have hsub : 2 * m - 3 ≤ x + y := by omega
      have : (m - 1) * (x + y - (2 * m - 3)) ≤ max x y * min x y := by
        have hxy : x + y = max x y + min x y := (max_add_min x y).symm
        rw [hxy]
        zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega,
              show 2 * m - 3 ≤ max x y + min x y by omega] at hm hmn hmx ⊢
        have h1' : (0 : ℤ) ≤ (max (x : ℤ) y - (m - 1)) * (min (x : ℤ) y - (m - 1)) :=
          mul_nonneg (by linarith only [hm, hmx]) (by linarith only [hm, hmn])
        have h2' : (0 : ℤ) ≤ ((m : ℤ) - 1) * ((m : ℤ) - 2) :=
          mul_nonneg (by linarith only [hm]) (by linarith only [hm])
        linarith only [h1', h2']
      rwa [max_mul_min] at this
  unfold hComp
  have h1 : gEG m a b ≤ cap * b + a := (hg_le a b).trans (by nlinarith only [ha])
  have h2 : (if 0 < b then gEG m (a + 1) b else 0) ≤ cap * b + a := by
    split_ifs with hb
    · exact (hg_le (a + 1) b).trans (by nlinarith only [ha, hba])
    · omega
  have h3 : (if 0 < a then gEG m a (b + 1) else 0) ≤ cap * b + a := by
    split_ifs with ha0
    · exact (hg_le a (b + 1)).trans (by nlinarith only [ha])
    · omega
  omega

private lemma hComp_small_b (m a b : ℕ) (hm : 5 ≤ m) (hb : b ≤ m - 2) (hba : b ≤ a) :
    hComp m a b ≤ a * (b + 1) := by
  have hg_le : ∀ x y : ℕ, min x y ≤ m - 1 → gEG m x y = x * y := by
    intro x y h; unfold gEG; simp [h]
  unfold hComp
  have h1 : gEG m a b ≤ a * (b + 1) := by
    rw [hg_le a b (by omega)]; nlinarith only
  have h2 : (if 0 < b then gEG m (a + 1) b else 0) ≤ a * (b + 1) := by
    split_ifs with hb0
    · rw [hg_le (a + 1) b (by omega)]; nlinarith only [hba]
    · omega
  have h3 : (if 0 < a then gEG m a (b + 1) else 0) ≤ a * (b + 1) := by
    split_ifs with ha0
    · rw [hg_le a (b + 1) (by omega)]
    · omega
  exact max_le h1 (max_le h2 h3)

/-- Pure algebraic proof that `e(I) <= 2*m^2` (and symmetrically `e(J) <= 2*m^2`) when `r >= 2`. -/
private lemma side_r2_bound (m a1 b1 Xr Yr : ℕ) (hm : 5 ≤ m)
    (ha1 : a1 ≤ 2 * m - 1) (hb1 : b1 ≤ a1)
    (hXtot : a1 + Xr ≤ 4 * m - 1) (hYtot : b1 + Yr ≤ 2 * m - 3)
    (hcap0 : Xr > 0 → 1 ≤ min a1 (2 * m - 1 - a1))
    (he1 : ℕ) (he1_lin : he1 ≤ (m - 1) * a1 + b1)
    (he1_sm : b1 ≤ m - 2 → he1 ≤ a1 * (b1 + 1))
    (he1_col : he1 ≤ a1 * b1 + a1) :
    he1 + min ((m - 1) * Xr + Yr) (min a1 (2 * m - 1 - a1) * Yr + Xr) ≤ 2 * m * m := by
  by_cases ha_lo : a1 ≤ m - 1
  · have hcap : min a1 (2 * m - 1 - a1) = a1 := Nat.min_eq_left (by omega)
    rw [hcap]
    have hle : he1 + (a1 * Yr + Xr) ≤ (m - 1) * (b1 + Yr) + (a1 + Xr) := by
      zify [show 1 ≤ m by omega] at ha_lo he1_col ⊢
      have h1 : (0 : ℤ) ≤ ((m : ℤ) - 1 - a1) * ((b1 : ℤ) + Yr) :=
        mul_nonneg (by linarith only [ha_lo]) (by positivity)
      linarith only [he1_col, h1]
    have h2 : (m - 1) * (b1 + Yr) + (a1 + Xr) ≤ 2 * m * m := by
      zify [show 1 ≤ m by omega, show 1 ≤ 4 * m by omega, show 3 ≤ 2 * m by omega] at hm hXtot hYtot ⊢
      have h1 : (0 : ℤ) ≤ ((m : ℤ) - 1) * (2 * m - 3 - (b1 + Yr)) :=
        mul_nonneg (by linarith only [hm]) (by linarith only [hYtot])
      linarith only [hm, hXtot, h1]
    exact (Nat.add_le_add_left (Nat.min_le_right _ _) _).trans (hle.trans h2)
  · have hcap : min a1 (2 * m - 1 - a1) = 2 * m - 1 - a1 := Nat.min_eq_right (by omega)
    rw [hcap]
    by_cases hXr0 : Xr = 0
    · subst hXr0
      have hmin0 : min ((m - 1) * 0 + Yr) ((2 * m - 1 - a1) * Yr + 0) ≤ Yr := by
        exact (Nat.min_le_left _ _).trans (by simp)
      have : he1 + Yr ≤ 2 * m * m := by
        zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hm ha1 hYtot he1_lin ⊢
        have h1 : (0 : ℤ) ≤ ((m : ℤ) - 1) * (2 * m - 1 - a1) :=
          mul_nonneg (by linarith only [hm]) (by linarith only [ha1])
        linarith only [hm, hYtot, he1_lin, h1]
      omega
    · have ha1_le2 : a1 ≤ 2 * m - 2 := by have := hcap0 (by omega); omega
      by_cases hb_lo : b1 ≤ m - 2
      · have hsm := he1_sm hb_lo
        have hsub : he1 + ((2 * m - 1 - a1) * Yr + Xr) ≤ 2 * m * m := by
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 2 * m by omega, show 2 ≤ 2 * m by omega,
                show 3 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show a1 ≤ 2 * m - 1 by omega] at hm ha_lo ha1_le2 hb_lo hXtot hYtot hsm ⊢
          have h1 : (0 : ℤ) ≤ (2 * (a1 : ℤ) - (2 * m - 1)) * ((m : ℤ) - 2 - b1) :=
            mul_nonneg (by linarith only [ha_lo]) (by linarith only [hb_lo])
          have h2 : (0 : ℤ) ≤ (2 * (m : ℤ) - 1 - a1) * (2 * m - 3 - (b1 + Yr)) :=
            mul_nonneg (by linarith only [ha1_le2]) (by linarith only [hYtot])
          linarith only [hm, ha_lo, hXtot, hsm, h1, h2]
        exact (Nat.add_le_add_left (Nat.min_le_right _ _) _).trans hsub
      · have hYr_le : Yr ≤ m - 2 := by omega
        have hsub : he1 + ((2 * m - 1 - a1) * Yr + Xr) ≤ 2 * m * m := by
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 2 * m by omega, show 2 ≤ 2 * m by omega,
                show 3 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show a1 ≤ 2 * m - 1 by omega] at hm ha_lo ha1_le2 hYr_le hXtot hYtot he1_lin ⊢
          have h1 : (0 : ℤ) ≤ (2 * (m : ℤ) - 2 - a1) * ((m : ℤ) - 2 - Yr) :=
            mul_nonneg (by linarith only [ha1_le2]) (by linarith only [hYr_le])
          linarith only [hm, ha1_le2, hXtot, hYtot, he1_lin, h1]
        exact (Nat.add_le_add_left (Nat.min_le_right _ _) _).trans hsub

private lemma mul_le_lin_sub (m a b eB : ℕ) (hm : 1 ≤ m) (ha1 : a ≤ m - 1) (hb1 : 1 ≤ b) (hBe : eB ≤ a * b) :
    eB + (m - 1) ≤ (m - 1) * b + a := by
  zify [hm] at ha1 hb1 hBe ⊢
  have h : (0 : ℤ) ≤ ((m : ℤ) - 1 - a) * ((b : ℤ) - 1) :=
    mul_nonneg (by linarith only [ha1]) (by linarith only [hb1])
  linarith only [hBe, h]

private lemma h2_alg_h_branch
    (m a b XI YI XJ YJ eB eI eJ extra h : ℕ)
    (hm : 5 ≤ m) (hA : a + XI + XJ = 4 * m - 1) (hY : b + YI + YJ = 4 * m - 2)
    (hYI : YI ≤ XI) (hXJ : XJ ≤ YJ)
    (ha_ge : 2 * m - 1 ≤ a) (hb_ge : 2 * m - 1 ≤ b)
    (h2l : m ≤ 2 * h) (h2u : 2 * h ≤ m + 1)
    (heB : eB ≤ h * (a + b - h))
    (hI1 : eI ≤ (m - 1) * XI + YI) (hI2 : eI ≤ (2 * m - 1) * YI + XI)
    (hJ1 : eJ ≤ (m - 1) * YJ + XJ + extra) (hJ2 : eJ ≤ (2 * m - 1) * XJ + YJ)
    (hex : extra ≤ m - 2) :
    3 * (eB + eI + eJ) < (4 * m - 1) * (4 * m - 2) := by
  have h3I : 3 * eI ≤ 2 * m * (XI + YI) := by
    zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega] at hI1 hI2 hYI ⊢
    linarith only [hI1, hI2, hYI]
  have h3J : 3 * eJ ≤ 2 * m * (XJ + YJ) + 2 * extra := by
    zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega] at hJ1 hJ2 hXJ ⊢
    linarith only [hJ1, hJ2, hXJ]
  have hS : 4 * m - 2 ≤ a + b := by omega
  have hsum : XI + XJ + YI + YJ + (a + b) = 8 * m - 3 := by omega
  have hle : h ≤ a + b := by omega
  have h4 : 4 * (3 * (eB + eI + eJ)) < 4 * ((4 * m - 1) * (4 * m - 2)) := by
    zify [hle, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega, show 2 ≤ m by omega,
          show 3 ≤ 8 * m by omega] at hm h2l h2u heB h3I h3J hS hsum hex ⊢
    have h1 : (0 : ℤ) ≤ (8 * (m : ℤ) - 12 * h) * ((a + b : ℤ) - (4 * m - 2)) :=
      mul_nonneg (by linarith only [hm, h2u]) (by linarith only [hS])
    have h2 : (0 : ℤ) ≤ ((m : ℤ) + 1 - 2 * h) * (7 * (m : ℤ) - 5 - 2 * h) :=
      mul_nonneg (by linarith only [h2u]) (by linarith only [hm, h2u])
    have h3 : (0 : ℤ) ≤ ((m : ℤ) - 5) * (11 * (m : ℤ) - 2) :=
      mul_nonneg (by linarith only [hm]) (by linarith only [hm])
    have h4a : 2 * (m : ℤ) * ((XI : ℤ) + YI + (XJ + YJ)) = 2 * m * (8 * m - 3 - (a + b)) := by
      have : (XI : ℤ) + YI + (XJ + YJ) = 8 * m - 3 - (a + b) := by linarith only [hsum]
      rw [this]
    linarith only [heB, h3I, h3J, hex, h1, h2, h3, h4a]
  omega

private lemma h2_alg_caseA
    (m a b XI YI XJ YJ eB eI eJ : ℕ)
    (hm : 5 ≤ m) (hA : a + XI + XJ = 4 * m - 1) (hY : b + YI + YJ = 4 * m - 2)
    (hYI : YI ≤ XI) (hXJ : XJ ≤ YJ)
    (hnoIJ : XI ≤ 2 * m - 1 ∨ YJ ≤ 2 * m - 1)
    (hBe : eB ≤ if min a b ≤ m - 1 then a * b else (m - 1) * max a b + min a b - (m - 1))
    (hI1 : eI ≤ (m - 1) * XI + YI) (hI2 : eI ≤ (2 * m - 1) * YI + XI) (hI3 : eI ≤ 2 * m * m)
    (hJ1 : eJ ≤ (m - 1) * YJ + XJ) (hJ2 : eJ ≤ (2 * m - 1) * XJ + YJ) (hJ3 : eJ ≤ 2 * m * m) :
    3 * (eB + eI + eJ) < (4 * m - 1) * (4 * m - 2) := by
  by_cases hab : a ≤ b
  · rw [Nat.min_eq_left hab, Nat.max_eq_right hab] at hBe
    have hBe1 : eB + (m - 1) ≤ (m - 1) * b + a ∨ (a = 0 ∧ b = 0 ∧ eB = 0) := by
      by_cases ha1 : a ≤ m - 1
      · simp only [ha1, ↓reduceIte] at hBe
        by_cases hb0 : b = 0
        · right; exact ⟨by omega, hb0, by rw [hb0, mul_zero] at hBe; omega⟩
        · left; exact mul_le_lin_sub m a b eB (by omega) ha1 (by omega) hBe
      · simp only [ha1, ↓reduceIte] at hBe; left; omega
    by_cases hYI_m : m ≤ YI
    · rcases hBe1 with hBe1 | ⟨rfl, rfl, h0⟩
      · zify [show 1 ≤ m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hYI hYI_m hBe1 hI3 hJ1 ⊢
        have hm1 : (0 : ℤ) ≤ ((m : ℤ) - 1) * ((YI : ℤ) - m) := mul_nonneg (by linarith only [hm]) (by linarith only [hYI_m])
        have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 2) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
        have hby : ((m : ℤ) - 1) * (b + YJ) = (m - 1) * (4 * m - 2 - YI) := by congr 1; linarith only [hY]
        linarith only [hm, hA, hYI, hYI_m, hBe1, hI3, hJ1, hm1, hq, hby]
      · rcases hnoIJ with hXI_lo | hYJ_lo
        · zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hXJ hYI_m hXI_lo h0 hI1 hJ1 ⊢
          have h1 : (0 : ℤ) ≤ ((m : ℤ) - 1) * (2 * m - 1 - XI) := mul_nonneg (by linarith only [hm]) (by linarith only [hXI_lo])
          have h2 : (0 : ℤ) ≤ ((m : ℤ) - 1) * ((YI : ℤ) - m) := mul_nonneg (by linarith only [hm]) (by linarith only [hYI_m])
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 5) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          have hyj : (m : ℤ) * YJ = m * (4 * m - 2 - YI) := by congr 1; linarith only [hY]
          linarith only [hm, hXJ, h0, hI1, hJ1, h1, h2, hq, hyj]
        · zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hXJ hYJ_lo h0 hI3 hJ1 ⊢
          have h1 : (0 : ℤ) ≤ (m : ℤ) * (2 * m - 1 - YJ) := mul_nonneg (by linarith only [hm]) (by linarith only [hYJ_lo])
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * (4 * (m : ℤ) + 11) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          linarith only [hm, hXJ, h0, hI3, hJ1, h1, hq]
    · rcases hBe1 with hBe1 | ⟨rfl, rfl, h0⟩
      · zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hYI_m hBe1 hI2 hJ1 ⊢
        have h1 : (0 : ℤ) ≤ (m : ℤ) * (m - 1 - YI) := mul_nonneg (by linarith only [hm]) (by linarith only [hYI_m])
        have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 5) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
        have hby : ((m : ℤ) - 1) * (b + YJ) = (m - 1) * (4 * m - 2 - YI) := by congr 1; linarith only [hY]
        linarith only [hm, hA, hBe1, hI2, hJ1, h1, hq, hby]
      · zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hYI_m h0 hI2 hJ1 ⊢
        have h1 : (0 : ℤ) ≤ (m : ℤ) * (m - 1 - YI) := mul_nonneg (by linarith only [hm]) (by linarith only [hYI_m])
        have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 2) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
        have hby : ((m : ℤ) - 1) * YJ = (m - 1) * (4 * m - 2 - YI) := by congr 1; linarith only [hY]
        linarith only [hm, hA, h0, hI2, hJ1, h1, hq, hby]
  · have hba : b < a := by omega
    rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)] at hBe
    have hBe1 : eB + (m - 1) ≤ (m - 1) * a + b := by
      by_cases hb1 : b ≤ m - 1
      · simp only [hb1, ↓reduceIte] at hBe
        exact mul_le_lin_sub m b a eB (by omega) hb1 (by omega) (by rw [mul_comm]; exact hBe)
      · simp only [hb1, ↓reduceIte] at hBe; omega
    by_cases hXJ_m : m ≤ XJ
    · by_cases hYJ_hi : 2 * m - 1 ≤ YJ
      · zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hXJ_m hYJ_hi hBe1 hI1 hJ3 ⊢
        have h1 : (0 : ℤ) ≤ ((m : ℤ) - 1) * ((XJ : ℤ) - m) := mul_nonneg (by linarith only [hm]) (by linarith only [hXJ_m])
        have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 2) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
        have hax : ((m : ℤ) - 1) * (a + XI) = (m - 1) * (4 * m - 1 - XJ) := by congr 1; linarith only [hA]
        linarith only [hm, hY, hYJ_hi, hBe1, hI1, hJ3, h1, hq, hax]
      · by_cases hXJ_eq : XJ = m
        · zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hXJ_eq hYJ_hi hBe1 hI1 hJ1 ⊢
          have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (2 * m - 2 - YJ) := mul_nonneg (by linarith only [hm]) (by linarith only [hYJ_hi])
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 11) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          have hax : ((m : ℤ) - 1) * (a + XI) = (m - 1) * (3 * m - 1) := by congr 1; linarith only [hA, hXJ_eq]
          linarith only [hm, hY, hXJ_eq, hBe1, hI1, hJ1, h1, hq, hax]
        · have hXJ1 : m + 1 ≤ XJ := by omega
          zify [show 1 ≤ m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hXJ hXJ1 hBe1 hI1 hJ3 ⊢
          have h1 : (0 : ℤ) ≤ ((m : ℤ) - 1) * ((XJ : ℤ) - (m + 1)) := mul_nonneg (by linarith only [hm]) (by linarith only [hXJ1])
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 2) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          have hax : ((m : ℤ) - 1) * (a + XI) = (m - 1) * (4 * m - 1 - XJ) := by congr 1; linarith only [hA]
          linarith only [hm, hY, hXJ, hXJ1, hBe1, hI1, hJ3, h1, hq, hax]
    · zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hXJ_m hBe1 hI1 hJ2 ⊢
      have h1 : (0 : ℤ) ≤ (m : ℤ) * (m - 1 - XJ) := mul_nonneg (by linarith only [hm]) (by linarith only [hXJ_m])
      have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 2) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
      have hax : ((m : ℤ) - 1) * (a + XI) = (m - 1) * (4 * m - 1 - XJ) := by congr 1; linarith only [hA]
      linarith only [hm, hY, hBe1, hI1, hJ2, h1, hq, hax]

private lemma h2_alg_caseB
    (m a b XI YI XJ YJ eB eI eJ extra : ℕ)
    (hm : 5 ≤ m) (hA : a + XI + XJ = 4 * m - 1) (hY : b + YI + YJ = 4 * m - 2)
    (hnoIJ : XI ≤ 2 * m - 1 ∨ YJ ≤ 2 * m - 1)
    (hB_case : b + YJ ≤ 2 * m + 1)
    (hBe : eB ≤ if min a b ≤ m - 1 then a * b else (m - 1) * max a b + min a b - (m - 1))
    (hI1 : eI ≤ (m - 1) * XI + YI)
    (hJ1 : eJ ≤ (m - 1) * YJ + XJ + extra) (hJ2 : eJ ≤ (2 * m - 1) * XJ + YJ)
    (hex : extra ≤ if 2 * m - 1 ≤ XJ ∧ 2 * m - 1 ≤ YJ then m - 2 else 0) :
    3 * (eB + eI + eJ) < (4 * m - 1) * (4 * m - 2) := by
  have hex_le : extra ≤ m - 2 := by split_ifs at hex <;> omega
  have hex0_of : ¬ (2 * m - 1 ≤ XJ ∧ 2 * m - 1 ≤ YJ) → extra = 0 := by
    intro h; simp only [h, ↓reduceIte] at hex; omega
  by_cases hab : b ≤ a
  · rw [Nat.min_eq_right hab, Nat.max_eq_left hab] at hBe
    have hBe1 : eB + (m - 1) ≤ (m - 1) * a + b ∨ (a = 0 ∧ b = 0 ∧ eB = 0) := by
      by_cases hb1 : b ≤ m - 1
      · simp only [hb1, ↓reduceIte] at hBe
        by_cases ha0 : a = 0
        · right; exact ⟨ha0, by omega, by rw [ha0, zero_mul] at hBe; omega⟩
        · left; exact mul_le_lin_sub m b a eB (by omega) hb1 (by omega) (by rw [mul_comm]; exact hBe)
      · simp only [hb1, ↓reduceIte] at hBe; left; omega
    by_cases hXJ_m : m ≤ XJ
    · rcases hBe1 with hBe1 | ⟨rfl, rfl, h0⟩
      · zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hB_case hXJ_m hBe1 hI1 hJ1 hex_le ⊢
        have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * ((XJ : ℤ) - m) := mul_nonneg (by linarith only [hm]) (by linarith only [hXJ_m])
        have h2 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (2 * m + 1 - YJ) := mul_nonneg (by linarith only [hm]) (by linarith only [hB_case])
        have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) - 1) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
        have hax : ((m : ℤ) - 1) * (a + XI) = (m - 1) * (4 * m - 1 - XJ) := by congr 1; linarith only [hA]
        linarith only [hm, hY, hBe1, hI1, hJ1, hex_le, h1, h2, hq, hax]
      · by_cases hXJ_hi : 2 * m - 1 ≤ XJ
        · zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hB_case hXJ_hi h0 hI1 hJ1 hex_le ⊢
          have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * ((XJ : ℤ) - (2 * m - 1)) := mul_nonneg (by linarith only [hm]) (by linarith only [hXJ_hi])
          have h2 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (2 * m + 1 - YJ) := mul_nonneg (by linarith only [hm]) (by linarith only [hB_case])
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * (4 * (m : ℤ) + 2) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          have hax : ((m : ℤ) - 1) * XI = (m - 1) * (4 * m - 1 - XJ) := by congr 1; linarith only [hA]
          linarith only [hm, hY, h0, hI1, hJ1, hex_le, h1, h2, hq, hax]
        · have hex0 : extra = 0 := hex0_of (by omega)
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hB_case hXJ_m h0 hI1 hJ1 hex0 ⊢
          have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * ((XJ : ℤ) - m) := mul_nonneg (by linarith only [hm]) (by linarith only [hXJ_m])
          have h2 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (2 * m + 1 - YJ) := mul_nonneg (by linarith only [hm]) (by linarith only [hB_case])
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) - 1) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          have hax : ((m : ℤ) - 1) * XI = (m - 1) * (4 * m - 1 - XJ) := by congr 1; linarith only [hA]
          linarith only [hm, hY, h0, hI1, hJ1, hex0, h1, h2, hq, hax]
    · rcases hBe1 with hBe1 | ⟨rfl, rfl, h0⟩
      · zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hXJ_m hBe1 hI1 hJ2 ⊢
        have h1 : (0 : ℤ) ≤ (m : ℤ) * (m - 1 - XJ) := mul_nonneg (by linarith only [hm]) (by linarith only [hXJ_m])
        have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 2) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
        have hax : ((m : ℤ) - 1) * (a + XI) = (m - 1) * (4 * m - 1 - XJ) := by congr 1; linarith only [hA]
        linarith only [hm, hY, hBe1, hI1, hJ2, h1, hq, hax]
      · by_cases hXJ_eq : XJ = m - 1
        · have hYJ_lo : YJ ≤ 2 * m - 1 := by rcases hnoIJ with h | h <;> omega
          have hex0 : extra = 0 := hex0_of (by omega)
          zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hXJ_eq hYJ_lo h0 hI1 hJ1 hex0 ⊢
          have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (2 * m - 1 - YJ) := mul_nonneg (by linarith only [hm]) (by linarith only [hYJ_lo])
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 2) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          have hax : ((m : ℤ) - 1) * XI = (m - 1) * (3 * m) := by congr 1; linarith only [hA, hXJ_eq]
          linarith only [hm, hY, hXJ_eq, h0, hI1, hJ1, hex0, h1, hq, hax]
        · have hXJ_lo : XJ ≤ m - 2 := by omega
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hXJ_lo h0 hI1 hJ2 ⊢
          have h1 : (0 : ℤ) ≤ (m : ℤ) * (m - 2 - XJ) := mul_nonneg (by linarith only [hm]) (by linarith only [hXJ_lo])
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 2) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          have hax : ((m : ℤ) - 1) * XI = (m - 1) * (4 * m - 1 - XJ) := by congr 1; linarith only [hA]
          linarith only [hm, hY, h0, hI1, hJ2, h1, hq, hax]
  · rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)] at hBe
    by_cases ha1 : a ≤ m - 1
    · simp only [ha1, ↓reduceIte] at hBe
      by_cases hb_hi : m - 1 ≤ b
      · have hprod : a * b + (m - 1) * (m - 1) ≤ (m - 1) * a + (m - 1) * b := by
          zify [show 1 ≤ m by omega] at ha1 hb_hi ⊢
          have : (0 : ℤ) ≤ ((m : ℤ) - 1 - a) * (b - (m - 1)) :=
            mul_nonneg (by linarith only [ha1]) (by linarith only [hb_hi])
          linarith only [this]
        by_cases hXJ_hi : 2 * m - 1 ≤ XJ
        · zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hB_case hBe hprod hXJ_hi hI1 hJ1 hex_le ⊢
          have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (2 * m + 1 - (b + YJ)) := mul_nonneg (by linarith only [hm]) (by linarith only [hB_case])
          have h2 : (0 : ℤ) ≤ ((m : ℤ) - 2) * ((XJ : ℤ) - (2 * m - 1)) := mul_nonneg (by linarith only [hm]) (by linarith only [hXJ_hi])
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * (7 * (m : ℤ) - 1) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          have hax : ((m : ℤ) - 1) * (a + XI) = (m - 1) * (4 * m - 1 - XJ) := by congr 1; linarith only [hA]
          linarith only [hm, hY, hBe, hprod, hI1, hJ1, hex_le, h1, h2, hq, hax]
        · have hex0 : extra = 0 := hex0_of (by omega)
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hB_case hBe hprod hI1 hJ1 hex0 ⊢
          have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (2 * m + 1 - (b + YJ)) := mul_nonneg (by linarith only [hm]) (by linarith only [hB_case])
          have h2 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (XJ : ℤ) := mul_nonneg (by linarith only [hm]) (Int.natCast_nonneg XJ)
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) - 1) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          have hax : ((m : ℤ) - 1) * (a + XI) = (m - 1) * (4 * m - 1 - XJ) := by congr 1; linarith only [hA]
          linarith only [hm, hY, hBe, hprod, hI1, hJ1, hex0, h1, h2, hq, hax]
      · have hb_ge1 : 1 ≤ b := by omega
        have hprod : a * b ≤ (m - 1) * a := by
          zify [show 1 ≤ m by omega] at hb_hi ⊢
          have : (0 : ℤ) ≤ (a : ℤ) * ((m : ℤ) - 1 - b) := mul_nonneg (Int.natCast_nonneg a) (by linarith only [hb_hi])
          linarith only [this]
        by_cases hXJ_m : m ≤ XJ
        · zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hB_case hb_ge1 hBe hprod hXJ_m hI1 hJ1 hex_le ⊢
          have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * ((XJ : ℤ) - m) := mul_nonneg (by linarith only [hm]) (by linarith only [hXJ_m])
          have h2 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (2 * m + 1 - (b + YJ)) := mul_nonneg (by linarith only [hm]) (by linarith only [hB_case])
          have h3 : (0 : ℤ) ≤ ((m : ℤ) - 1) * ((b : ℤ) - 1) := mul_nonneg (by linarith only [hm]) (by linarith only [hb_ge1])
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) - 1) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          have hax : ((m : ℤ) - 1) * (a + XI) = (m - 1) * (4 * m - 1 - XJ) := by congr 1; linarith only [hA]
          linarith only [hm, hY, hBe, hprod, hI1, hJ1, hex_le, h1, h2, h3, hq, hax]
        · zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hb_ge1 hBe hprod hXJ_m hI1 hJ2 ⊢
          have h1 : (0 : ℤ) ≤ (m : ℤ) * (m - 1 - XJ) := mul_nonneg (by linarith only [hm]) (by linarith only [hXJ_m])
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) - 1) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          have hax : ((m : ℤ) - 1) * (a + XI) = (m - 1) * (4 * m - 1 - XJ) := by congr 1; linarith only [hA]
          linarith only [hm, hY, hb_ge1, hBe, hprod, hI1, hJ2, h1, hq, hax]
    · simp only [ha1, ↓reduceIte] at hBe
      have hex0 : extra = 0 := hex0_of (by omega)
      have hsub : m - 1 ≤ (m - 1) * b + a := by omega
      zify [hsub, show 1 ≤ m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hB_case ha1 hab hBe hI1 hJ1 hex0 ⊢
      have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (2 * m + 1 - (b + YJ)) := mul_nonneg (by linarith only [hm]) (by linarith only [hB_case])
      have h2 : (0 : ℤ) ≤ ((m : ℤ) - 2) * ((a : ℤ) - m) := mul_nonneg (by linarith only [hm]) (by linarith only [ha1])
      have h3 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (XJ : ℤ) := mul_nonneg (by linarith only [hm]) (Int.natCast_nonneg XJ)
      have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 2) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
      have hxi : ((m : ℤ) - 2) * XI = (m - 2) * (4 * m - 1 - a - XJ) := by congr 1; linarith only [hA]
      linarith only [hm, hA, hY, hBe, hI1, hJ1, hex0, h1, h2, h3, hq, hxi]

private lemma h2_alg_caseC
    (m a b XI YI XJ YJ eB eI eJ extra : ℕ)
    (hm : 5 ≤ m) (hA : a + XI + XJ = 4 * m - 1) (hY : b + YI + YJ = 4 * m - 2)
    (hnoIJ : XI ≤ 2 * m - 1 ∨ YJ ≤ 2 * m - 1)
    (hC_case : a + XI ≤ 2 * m + 1)
    (hBe : eB ≤ if min a b ≤ m - 1 then a * b else (m - 1) * max a b + min a b - (m - 1))
    (hI1 : eI ≤ (m - 1) * XI + YI) (hI2 : eI ≤ (2 * m - 1) * YI + XI)
    (hJ1 : eJ ≤ (m - 1) * YJ + XJ + extra)
    (hex : extra ≤ if 2 * m - 1 ≤ XJ ∧ 2 * m - 1 ≤ YJ then m - 2 else 0) :
    3 * (eB + eI + eJ) < (4 * m - 1) * (4 * m - 2) := by
  have hex_le : extra ≤ m - 2 := by split_ifs at hex <;> omega
  by_cases hab : a ≤ b
  · rw [Nat.min_eq_left hab, Nat.max_eq_right hab] at hBe
    have hBe1 : eB + (m - 1) ≤ (m - 1) * b + a ∨ (a = 0 ∧ b = 0 ∧ eB = 0) := by
      by_cases ha1 : a ≤ m - 1
      · simp only [ha1, ↓reduceIte] at hBe
        by_cases hb0 : b = 0
        · right; exact ⟨by omega, hb0, by rw [hb0, mul_zero] at hBe; omega⟩
        · left; exact mul_le_lin_sub m a b eB (by omega) ha1 (by omega) hBe
      · simp only [ha1, ↓reduceIte] at hBe; left; omega
    by_cases hYI_m : m ≤ YI
    · rcases hBe1 with hBe1 | ⟨rfl, rfl, h0⟩
      · zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hC_case hYI_m hBe1 hI1 hJ1 hex_le ⊢
        have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * ((YI : ℤ) - m) := mul_nonneg (by linarith only [hm]) (by linarith only [hYI_m])
        have h2 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (2 * m + 1 - XI) := mul_nonneg (by linarith only [hm]) (by linarith only [hC_case])
        have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) - 1) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
        have hby : ((m : ℤ) - 1) * (b + YJ) = (m - 1) * (4 * m - 2 - YI) := by congr 1; linarith only [hY]
        linarith only [hm, hA, hBe1, hI1, hJ1, hex_le, h1, h2, hq, hby]
      · zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hC_case hYI_m h0 hI1 hJ1 hex_le ⊢
        have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * ((YI : ℤ) - m) := mul_nonneg (by linarith only [hm]) (by linarith only [hYI_m])
        have h2 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (2 * m + 1 - XI) := mul_nonneg (by linarith only [hm]) (by linarith only [hC_case])
        have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) - 1) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
        have hby : ((m : ℤ) - 1) * YJ = (m - 1) * (4 * m - 2 - YI) := by congr 1; linarith only [hY]
        linarith only [hm, hA, h0, hI1, hJ1, hex_le, h1, h2, hq, hby]
    · rcases hBe1 with hBe1 | ⟨rfl, rfl, h0⟩
      · zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hC_case hYI_m hBe1 hI2 hJ1 hex_le ⊢
        have h1 : (0 : ℤ) ≤ (m : ℤ) * (m - 1 - YI) := mul_nonneg (by linarith only [hm]) (by linarith only [hYI_m])
        have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 2) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
        have hby : ((m : ℤ) - 1) * (b + YJ) = (m - 1) * (4 * m - 2 - YI) := by congr 1; linarith only [hY]
        linarith only [hm, hA, hBe1, hI2, hJ1, hex_le, h1, hq, hby]
      · by_cases hYI_eq : YI = m - 1
        · have hXI_lo : XI ≤ 2 * m - 1 := by rcases hnoIJ with h | h <;> omega
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hYI_eq hXI_lo h0 hI1 hJ1 hex_le ⊢
          have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (2 * m - 1 - XI) := mul_nonneg (by linarith only [hm]) (by linarith only [hXI_lo])
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 2) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          have hby : ((m : ℤ) - 1) * YJ = (m - 1) * (3 * m - 1) := by congr 1; linarith only [hY, hYI_eq]
          linarith only [hm, hA, hYI_eq, h0, hI1, hJ1, hex_le, h1, hq, hby]
        · have hYI_lo : YI ≤ m - 2 := by omega
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hYI_lo h0 hI2 hJ1 hex_le ⊢
          have h1 : (0 : ℤ) ≤ (m : ℤ) * (m - 2 - YI) := mul_nonneg (by linarith only [hm]) (by linarith only [hYI_lo])
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 2) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          have hby : ((m : ℤ) - 1) * YJ = (m - 1) * (4 * m - 2 - YI) := by congr 1; linarith only [hY]
          linarith only [hm, hA, h0, hI2, hJ1, hex_le, h1, hq, hby]
  · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)] at hBe
    by_cases hb1 : b ≤ m - 1
    · simp only [hb1, ↓reduceIte] at hBe
      by_cases ha_hi : m - 1 ≤ a
      · have hprod : a * b + (m - 1) * (m - 1) ≤ (m - 1) * a + (m - 1) * b := by
          zify [show 1 ≤ m by omega] at hb1 ha_hi ⊢
          have : (0 : ℤ) ≤ ((m : ℤ) - 1 - b) * (a - (m - 1)) :=
            mul_nonneg (by linarith only [hb1]) (by linarith only [ha_hi])
          linarith only [this]
        zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hC_case hBe hprod hI1 hJ1 hex_le ⊢
        have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (2 * m + 1 - (a + XI)) := mul_nonneg (by linarith only [hm]) (by linarith only [hC_case])
        have h2 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (YI : ℤ) := mul_nonneg (by linarith only [hm]) (Int.natCast_nonneg YI)
        have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) - 1) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
        have hby : ((m : ℤ) - 1) * (b + YJ) = (m - 1) * (4 * m - 2 - YI) := by congr 1; linarith only [hY]
        linarith only [hm, hA, hBe, hprod, hI1, hJ1, hex_le, h1, h2, hq, hby]
      · have ha_ge1 : 1 ≤ a := by omega
        have hprod : a * b ≤ (m - 1) * b := by
          zify [show 1 ≤ m by omega] at ha_hi ⊢
          have : (0 : ℤ) ≤ (b : ℤ) * ((m : ℤ) - 1 - a) := mul_nonneg (Int.natCast_nonneg b) (by linarith only [ha_hi])
          linarith only [this]
        by_cases hYI_m : m ≤ YI
        · zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hC_case ha_ge1 hBe hprod hYI_m hI1 hJ1 hex_le ⊢
          have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * ((YI : ℤ) - m) := mul_nonneg (by linarith only [hm]) (by linarith only [hYI_m])
          have h2 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (2 * m + 1 - (a + XI)) := mul_nonneg (by linarith only [hm]) (by linarith only [hC_case])
          have h3 : (0 : ℤ) ≤ ((m : ℤ) - 1) * ((a : ℤ) - 1) := mul_nonneg (by linarith only [hm]) (by linarith only [ha_ge1])
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) - 1) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          have hby : ((m : ℤ) - 1) * (b + YJ) = (m - 1) * (4 * m - 2 - YI) := by congr 1; linarith only [hY]
          linarith only [hm, hA, hBe, hprod, hI1, hJ1, hex_le, h1, h2, h3, hq, hby]
        · zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 2 * m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY ha_ge1 hBe hprod hYI_m hI2 hJ1 hex_le ⊢
          have h1 : (0 : ℤ) ≤ (m : ℤ) * (m - 1 - YI) := mul_nonneg (by linarith only [hm]) (by linarith only [hYI_m])
          have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) - 1) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
          have hby : ((m : ℤ) - 1) * (b + YJ) = (m - 1) * (4 * m - 2 - YI) := by congr 1; linarith only [hY]
          linarith only [hm, hA, ha_ge1, hBe, hprod, hI2, hJ1, hex_le, h1, hq, hby]
    · simp only [hb1, ↓reduceIte] at hBe
      have hsub : m - 1 ≤ (m - 1) * a + b := by omega
      zify [hsub, show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hA hY hC_case hb1 hab hBe hI1 hJ1 hex_le ⊢
      have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (2 * m + 1 - (a + XI)) := mul_nonneg (by linarith only [hm]) (by linarith only [hC_case])
      have h2 : (0 : ℤ) ≤ ((m : ℤ) - 2) * ((b : ℤ) - m) := mul_nonneg (by linarith only [hm]) (by linarith only [hb1])
      have h3 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (YI : ℤ) := mul_nonneg (by linarith only [hm]) (Int.natCast_nonneg YI)
      have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 2) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
      have hyj : ((m : ℤ) - 2) * YJ = (m - 2) * (4 * m - 2 - b - YI) := by congr 1; linarith only [hY]
      linarith only [hm, hA, hY, hBe, hI1, hJ1, hex_le, h1, h2, h3, hq, hyj]

private lemma h2_subcase1B_alg
    (m a b XI YI XJ YJ eB eI eJ extra : ℕ)
    (hm : 5 ≤ m) (hA : a + XI + XJ = 4 * m - 1) (hY : b + YI + YJ = 4 * m - 2)
    (hYI : YI ≤ XI) (hXJ : XJ ≤ YJ)
    (hnoIJ : XI ≤ 2 * m - 1 ∨ YJ ≤ 2 * m - 1)
    (hB : eB ≤ if min a b ≤ m - 1 then a * b
               else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
               else max ((m - 1) * max a b + min a b - (m - 1)) (((m + 1) / 2) * (a + b - (m + 1) / 2)))
    (hI1 : eI ≤ (m - 1) * XI + YI) (hI2 : eI ≤ (2 * m - 1) * YI + XI)
    (hI3 : 2 * m + 2 ≤ b + YJ → eI ≤ 2 * m * m)
    (hJ1 : eJ ≤ (m - 1) * YJ + XJ + extra) (hJ2 : eJ ≤ (2 * m - 1) * XJ + YJ)
    (hJ3 : 2 * m + 2 ≤ a + XI → eJ ≤ 2 * m * m)
    (hex : extra ≤ if 2 * m - 1 ≤ XJ ∧ 2 * m - 1 ≤ YJ then m - 2 else 0) :
    3 * (eB + eI + eJ) < (4 * m - 1) * (4 * m - 2) := by
  by_cases hh : ¬ (min a b ≤ 2 * m - 2) ∧
      (m - 1) * max a b + min a b - (m - 1) < ((m + 1) / 2) * (a + b - (m + 1) / 2)
  · have h1 : ¬ (min a b ≤ m - 1) := by omega
    simp only [h1, hh.1, ↓reduceIte] at hB
    exact h2_alg_h_branch m a b XI YI XJ YJ eB eI eJ extra ((m + 1) / 2)
      hm hA hY hYI hXJ (by omega) (by omega) (by omega) (by omega) (by omega) hI1 hI2 hJ1 hJ2
      (by split_ifs at hex <;> omega)
  · have hBe : eB ≤ if min a b ≤ m - 1 then a * b else (m - 1) * max a b + min a b - (m - 1) := by
      by_cases h1 : min a b ≤ m - 1
      · simp only [h1, ↓reduceIte] at hB ⊢; exact hB
      · by_cases h2 : min a b ≤ 2 * m - 2
        · simp only [h1, h2, ↓reduceIte] at hB ⊢; exact hB
        · simp only [h1, h2, ↓reduceIte] at hB ⊢
          have : ¬ ((m - 1) * max a b + min a b - (m - 1) < ((m + 1) / 2) * (a + b - (m + 1) / 2)) :=
            fun hlt => hh ⟨h2, hlt⟩
          omega
    by_cases hA_case : 2 * m + 2 ≤ b + YJ ∧ 2 * m + 2 ≤ a + XI
    · have hex0 : extra = 0 := by
        have h : ¬ (2 * m - 1 ≤ XJ ∧ 2 * m - 1 ≤ YJ) := by omega
        simp only [h, ↓reduceIte] at hex; omega
      rw [hex0, add_zero] at hJ1
      exact h2_alg_caseA m a b XI YI XJ YJ eB eI eJ hm hA hY hYI hXJ hnoIJ hBe hI1 hI2 (hI3 hA_case.1) hJ1 hJ2 (hJ3 hA_case.2)
    · by_cases hB_case : b + YJ ≤ 2 * m + 1
      · exact h2_alg_caseB m a b XI YI XJ YJ eB eI eJ extra hm hA hY hnoIJ hB_case hBe hI1 hJ1 hJ2 hex
      · exact h2_alg_caseC m a b XI YI XJ YJ eB eI eJ extra hm hA hY hnoIJ (by omega) hBe hI1 hI2 hJ1 hex

/-! ### Part 4: Main Reduction Theorem (`H1 → H2 → Case r = 0 for all m >= 5`) -/

private lemma list_sum_le_sum {α : Type*} (L : List α) (f g : α → ℕ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private lemma list_sum_add {α : Type*} (L : List α) (f g : α → ℕ) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private lemma list_sum_mul_left {α : Type*} (c : ℕ) (L : List α) (f : α → ℕ) :
    (L.map fun x => c * f x).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private lemma list_extract_max {α : Type*} (L : List α) (f : α → ℕ) (hne : L ≠ []) :
    ∃ x ∈ L, ∃ L' : List α,
      (∀ y ∈ L', f y ≤ f x) ∧
      (∀ g : α → ℕ, (L.map g).sum = g x + (L'.map g).sum) ∧
      (∀ P : α → Prop, (∀ z ∈ L, P z) → P x ∧ ∀ y ∈ L', P y) ∧
      (∀ y ∈ L', ∃ i j : Fin L.length, i ≠ j ∧ L[i] = x ∧ L[j] = y) := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    by_cases ht : t = []
    · subst ht
      exact ⟨a, List.mem_cons_self, [], by simp, fun _ => by simp,
        fun _ h => ⟨h a (List.mem_cons_self), by simp⟩, by simp⟩
    · obtain ⟨x, hx, L', hmax, hsum, hP, hidx⟩ := ih ht
      by_cases hax : f x ≤ f a
      · refine ⟨a, List.mem_cons_self, t, ?_, fun _ => by simp,
          fun _ h => ⟨h a (List.mem_cons_self), fun y hy => h y (List.mem_cons_of_mem _ hy)⟩, ?_⟩
        · intro y hy
          have h1 : f y ≤ f x := by
            by_cases hyx : y = x
            · subst hyx; exact le_rfl
            · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
              -- either y = x or y ∈ L'
              have hsum_ind : (t.map fun z => if f x < f z then 1 else 0).sum = 0 := by
                rw [hsum]; simp only [lt_irrefl, ↓reduceIte, zero_add]
                have h0 : ∀ z ∈ L', (if f x < f z then 1 else 0) = 0 := fun z hz => by
                  have := hmax z hz; simp [show ¬ (f x < f z) by omega]
                have := list_sum_le_sum L' (fun z => if f x < f z then 1 else 0) (fun _ => 0)
                  (fun z hz => by rw [h0 z hz])
                simp at this; omega
              by_contra hgt
              have hpos : 1 ≤ (t.map fun z => if f x < f z then (1 : ℕ) else 0).sum := by
                have hmem_m : (if f x < f t[i] then (1 : ℕ) else 0) ∈ t.map (fun z => if f x < f z then (1 : ℕ) else 0) :=
                  List.mem_map.mpr ⟨t[i], List.getElem_mem hi, rfl⟩
                have := List.le_sum_of_mem hmem_m
                simp [show f x < f t[i] by omega] at this; exact this
              omega
          omega
        · intro y hy
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
          exact ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨j + 1, Nat.succ_lt_succ hj⟩,
            fun h => by have := congrArg Fin.val h; simp at this, rfl, rfl⟩
      · refine ⟨x, List.mem_cons_of_mem _ hx, a :: L', ?_,
          fun g => by simp only [List.map_cons, List.sum_cons, hsum g]; omega,
          fun _ h => ⟨(hP _ (fun z hz => h z (List.mem_cons_of_mem _ hz))).1, fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact h y List.mem_cons_self
            · exact (hP _ (fun z hz => h z (List.mem_cons_of_mem _ hz))).2 y hy'⟩, ?_⟩
        · intro y hy; rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · exact hmax y hy'
        · intro y hy; rcases List.mem_cons.mp hy with rfl | hy'
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
            exact ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, ⟨0, Nat.zero_lt_succ _⟩,
              fun h => by have := congrArg Fin.val h; simp at this, rfl, rfl⟩
          · obtain ⟨i, j, hij, hi, hj⟩ := hidx y hy'
            exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩,
              fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)), hi, hj⟩

private lemma h2_subcase1A (m : ℕ) (hm : 5 ≤ m)
    (hH1 : ∀ m a b : ℕ, 5 ≤ m →
      ∀ G : SimpleGraph (Fin a ⊕ Fin b),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
        (Finset.univ.filter fun p : Fin a × Fin b =>
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
          if min a b ≤ m - 1 then a * b
          else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
          else (m - 1) * (a + b - (2 * m - 3)))
    (G : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hnoEmpty : ¬ ∃ (S : Finset (Fin (4 * m - 1))) (T : Finset (Fin (4 * m - 2))),
      S.card = 2 * m ∧ T.card = 2 * m ∧ ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj (Sum.inl x) (Sum.inr y))
    (hnoCyc : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G))
    (S : Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (L : List (Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))))
    (hd : ValidDecomp G (fun v => v.isLeft) (2 * m - 1) S L)
    (c1 : Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))) (hc1L : c1 ∈ L)
    (hc1Y : 2 * m ≤ (Finset.univ.filter fun y : Fin (4 * m - 2) => Sum.inr y ∈ c1).card) :
    3 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      G.Adj (Sum.inl p.1) (Sum.inr p.2)).card < (4 * m - 1) * (4 * m - 2) := by
  let A := 4 * m - 1
  let Y := 4 * m - 2
  let V := Fin A ⊕ Fin Y
  have hnoK : ∀ (SA : Finset (Fin A)) (SY : Finset (Fin Y)),
      2 * m ≤ SA.card → 2 * m ≤ SY.card →
      (∀ x ∈ SA, ∀ y ∈ SY, ¬ G.Adj (Sum.inl x) (Sum.inr y)) → False := by
    intro SA SY hSA hSY hzero
    obtain ⟨SA', hSA'_sub, hSA'_card⟩ := Finset.exists_subset_card_eq hSA
    obtain ⟨SY', hSY'_sub, hSY'_card⟩ := Finset.exists_subset_card_eq hSY
    exact hnoEmpty ⟨SA', SY', hSA'_card, hSY'_card, fun x hx y hy => hzero x (hSA'_sub hx) y (hSY'_sub hy)⟩
  let getA : Finset V → Finset (Fin A) := fun c => Finset.univ.filter (fun x => Sum.inl x ∈ c)
  let getY : Finset V → Finset (Fin Y) := fun c => Finset.univ.filter (fun y => Sum.inr y ∈ c)
  have hgetA_card : ∀ c : Finset V, (getA c).card = (c.filter (fun v => v.isLeft)).card := by
    intro c
    refine Finset.card_bij (fun x _ => Sum.inl x)
      (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
      (fun _ _ _ _ h => Sum.inl.inj h) ?_
    intro v hv; obtain ⟨hvc, hvl⟩ := Finset.mem_filter.mp hv
    cases v with
    | inl x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩, rfl⟩
    | inr y => simp at hvl
  obtain ⟨v1, hv1⟩ := hd.att_le_one c1 hc1L
  have hc1A_le : (getA c1).card ≤ 2 * m - 1 := by rw [hgetA_card]; exact hd.weight_le c1 hc1L
  -- `c1` has NO edges to `V \ (c1 ∪ {v1})`!
  have hno_out : ∀ x : Fin A, x ∉ getA c1 → Sum.inl x ≠ v1 → ∀ y ∈ getY c1, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
    intro x hx hxv y hy hadj
    have hxnc : Sum.inl x ∉ c1 := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hyc : Sum.inr y ∈ c1 := (Finset.mem_filter.mp hy).2
    have hx_cov : Sum.inl x ∈ S ∪ listUnion L := by rw [hd.cover]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hx_cov with hxS | hxL
    · exact hxv (hv1 (Sum.inr y) hyc (Sum.inl x) hxS hadj.symm)
    · obtain ⟨c2, hc2L, hxc2⟩ := mem_listUnion.mp hxL
      have hne : c2 ≠ c1 := fun heq => hxnc (heq ▸ hxc2)
      exact no_cross_of_mem_disj hd hc2L hc1L hne hxc2 hyc hadj
  -- Hence `v1` must be `Sum.inl x1` with `x1 ∉ getA c1` and `(getA c1).card = 2*m - 1`!
  have hv1_inl : ∃ x1 : Fin A, v1 = Sum.inl x1 ∧ x1 ∉ getA c1 ∧ (getA c1).card = 2 * m - 1 := by
    cases hv1eq : v1 with
    | inr y1 =>
      exfalso
      refine hnoK (getA c1)ᶜ (getY c1) ?_ hc1Y ?_
      · rw [Finset.card_compl, Fintype.card_fin]; omega
      · intro x hx y hy; exact hno_out x (Finset.mem_compl.mp hx) (by rw [hv1eq]; simp) y hy
    | inl x1 =>
      have hx1_not : x1 ∉ getA c1 := by
        by_contra hx1in
        refine hnoK (getA c1)ᶜ (getY c1) ?_ hc1Y ?_
        · rw [Finset.card_compl, Fintype.card_fin]; omega
        · intro x hx y hy
          have hne : x ≠ x1 := fun h => (Finset.mem_compl.mp hx) (h ▸ hx1in)
          exact hno_out x (Finset.mem_compl.mp hx) (by rw [hv1eq]; exact fun h => hne (Sum.inl.inj h)) y hy
      have hc1A_ge : 2 * m - 1 ≤ (getA c1).card := by
        by_contra hlt
        refine hnoK ((getA c1)ᶜ.erase x1) (getY c1) ?_ hc1Y ?_
        · have hx1c : x1 ∈ (getA c1)ᶜ := Finset.mem_compl.mpr hx1_not
          rw [Finset.card_erase_of_mem hx1c, Finset.card_compl, Fintype.card_fin]; omega
        · intro x hx y hy
          exact hno_out x (Finset.mem_compl.mp (Finset.mem_erase.mp hx).2)
            (by rw [hv1eq]; exact fun h => (Finset.mem_erase.mp hx).1 (Sum.inl.inj h)) y hy
      exact ⟨x1, rfl, hx1_not, by omega⟩
  obtain ⟨x1, hv1eq, hx1_not, hc1A_eq⟩ := hv1_inl
  let A1 := insert x1 (getA c1)
  let Y1 := getY c1
  let A2 := (getA c1)ᶜ
  let Y2 := Y1ᶜ
  have hE_split : (Finset.univ.filter fun p : Fin A × Fin Y => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
      bipEdgesSub G A1 Y1 + bipEdgesSub G A2 Y2 := by
    have hsub : (Finset.univ.filter fun p : Fin A × Fin Y => G.Adj (Sum.inl p.1) (Sum.inr p.2)) ⊆
        (Finset.univ.filter fun p : Fin A × Fin Y => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)) ∪
        (Finset.univ.filter fun p : Fin A × Fin Y => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
      intro p hp; have hadj := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_union]
      by_cases hy : p.2 ∈ Y1
      · left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hy, hadj⟩
        by_cases hx : p.1 ∈ getA c1
        · exact Finset.mem_insert_of_mem hx
        · by_cases hx1 : p.1 = x1
          · exact Finset.mem_insert.mpr (Or.inl hx1)
          · exfalso; exact hno_out p.1 hx (by rw [hv1eq]; exact fun h => hx1 (Sum.inl.inj h)) p.2 hy hadj
      · right; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_compl.mpr hy, hadj⟩
        by_contra hxA2
        have hxc1 : Sum.inl p.1 ∈ c1 := (Finset.mem_filter.mp (Finset.notMem_compl.mp hxA2)).2
        have hync1 : Sum.inr p.2 ∉ c1 := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hy_cov : Sum.inr p.2 ∈ S ∪ listUnion L := by rw [hd.cover]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hy_cov with hyS | hyL
        · have := hv1 (Sum.inl p.1) hxc1 (Sum.inr p.2) hyS hadj; rw [hv1eq] at this; cases this
        · obtain ⟨c2, hc2L, hyc2⟩ := mem_listUnion.mp hyL
          have hne : c1 ≠ c2 := fun heq => hync1 (heq ▸ hyc2)
          exact no_cross_of_mem_disj hd hc1L hc2L hne hxc1 hyc2 hadj
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hA1c : A1.card = 2 * m := by rw [Finset.card_insert_of_notMem hx1_not, hc1A_eq]; omega
  have hA2c : A2.card = 2 * m := by rw [Finset.card_compl, Fintype.card_fin, hc1A_eq]; omega
  have hY1ge : 2 * m ≤ Y1.card := hc1Y
  have hY1le : Y1.card ≤ 4 * m - 2 := by simpa [Y] using Finset.card_le_univ Y1
  have hY2c : Y2.card = 4 * m - 2 - Y1.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hg1 := restrict_bip_gEG hm hH1 G hbip hnoCyc A1 Y1
  have hg2 := restrict_bip_gEG hm hH1 G hbip hnoCyc A2 Y2
  rw [hA1c] at hg1; rw [hA2c, hY2c] at hg2
  unfold gEG at hg1 hg2
  have hm1_1 : ¬ (min (2 * m) Y1.card ≤ m - 1) := by omega
  have hm1_2 : ¬ (min (2 * m) Y1.card ≤ 2 * m - 2) := by omega
  simp only [hm1_1, hm1_2, ↓reduceIte] at hg1
  by_cases hY2_lo : Y2.card ≤ m - 1
  · have hcond : min (2 * m) (4 * m - 2 - Y1.card) ≤ m - 1 := by omega
    simp only [hcond, ↓reduceIte] at hg2
    zify [show 1 ≤ m by omega, show 2 ≤ 4 * m by omega, show 1 ≤ 4 * m by omega,
          show 3 ≤ 2 * m by omega, show Y1.card ≤ 4 * m - 2 by omega,
          show 2 * m - 3 ≤ 2 * m + Y1.card by omega] at hm hc1Y hY1le hY2_lo hY2c hE_split hg1 hg2 ⊢
    have h1 : (0 : ℤ) ≤ ((m : ℤ) + 1) * ((Y1.card : ℤ) - (3 * m - 1)) :=
      mul_nonneg (by linarith only [hm]) (by linarith only [hY2_lo, hY2c])
    have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 2) :=
      mul_nonneg (by linarith only [hm]) (by linarith only [hm])
    linarith only [hm, hE_split, hg1, hg2, h1, hq]
  · have hcond1 : ¬ (min (2 * m) (4 * m - 2 - Y1.card) ≤ m - 1) := by omega
    have hcond2 : min (2 * m) (4 * m - 2 - Y1.card) ≤ 2 * m - 2 := by omega
    simp only [hcond1, hcond2, ↓reduceIte] at hg2
    rw [Nat.max_eq_left (by omega), Nat.min_eq_right (by omega)] at hg2
    zify [show 1 ≤ m by omega, show 2 ≤ 4 * m by omega, show 1 ≤ 4 * m by omega,
          show 3 ≤ 2 * m by omega, show Y1.card ≤ 4 * m - 2 by omega,
          show 2 * m - 3 ≤ 2 * m + Y1.card by omega,
          show m - 1 ≤ (m - 1) * (2 * m) + (4 * m - 2 - Y1.card) by nlinarith] at hm hc1Y hY1le hY2_lo hY2c hE_split hg1 hg2 ⊢
    have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * (3 * m - 2 - (Y1.card : ℤ)) :=
      mul_nonneg (by linarith only [hm]) (by linarith only [hY2_lo, hY2c])
    have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * ((m : ℤ) + 5) :=
      mul_nonneg (by linarith only [hm]) (by linarith only [hm])
    linarith only [hm, hE_split, hg1, hg2, h1, hq]

/-- H1: Bipartite Erdős-Gallai bound `g_EG` (Jackson 1985, Theorem 9). -/
def H1 : Prop :=
  ∀ m a b : ℕ, 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))

/-- H2: 2-connected `C_{>= 2m}`-free bipartite bound for `m + 1 <= min a b`. -/
def H2 : Prop :=
  ∀ m a b : ℕ, 5 ≤ m → m + 1 ≤ min a b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (3 ≤ Fintype.card (Fin a ⊕ Fin b) ∧
        ∀ v : Fin a ⊕ Fin b, (G.induce {u : Fin a ⊕ Fin b | u ≠ v}).Connected) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        max ((m - 1) * max a b + min a b - (m - 1))
          (((m + 1) / 2) * (a + b - (m + 1) / 2))

private lemma list_sum_filter_split {α : Type*} (L : List α) (p : α → Bool) (f : α → ℕ) :
    (L.map f).sum = ((L.filter p).map f).sum + ((L.filter (fun x => !p x)).map f).sum := by
  induction L with
  | nil => simp
  | cons c t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p c <;> simp <;> omega

private lemma list_sum_filter_le {α : Type*} (L : List α) (p : α → Bool) (f : α → ℕ) :
    ((L.filter p).map f).sum ≤ (L.map f).sum := by
  have := list_sum_filter_split L p f; omega

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1.H2 := by
  intro hH1 hH2 m hm G hbip hnoEmpty hnoCyc
  let A := 4 * m - 1
  let Y := 4 * m - 2
  let V := Fin A ⊕ Fin Y
  have hnoK : ∀ (SA : Finset (Fin A)) (SY : Finset (Fin Y)),
      2 * m ≤ SA.card → 2 * m ≤ SY.card →
      (∀ x ∈ SA, ∀ y ∈ SY, ¬ G.Adj (Sum.inl x) (Sum.inr y)) → False := by
    intro SA SY hSA hSY hzero
    obtain ⟨SA', hSA'_sub, hSA'_card⟩ := Finset.exists_subset_card_eq hSA
    obtain ⟨SY', hSY'_sub, hSY'_card⟩ := Finset.exists_subset_card_eq hSY
    exact hnoEmpty ⟨SA', SY', hSA'_card, hSY'_card, fun x hx y hy => hzero x (hSA'_sub hx) y (hSY'_sub hy)⟩
  -- Step 1: Centroid decomposition with `w = Sum.isLeft` and `W = 2*m - 1`
  have hinit : ValidDecomp G (fun v : V => v.isLeft) (2 * m - 1) Finset.univ [] :=
    ⟨by simp, by simp, by simp, by simp [listUnion], by simp,
     fun i => Fin.elim0 i, by simp⟩
  have htotW : ((Finset.univ : Finset V).filter (fun v => v.isLeft)).card ≤ 2 * (2 * m - 1) + 1 := by
    have hbij : ((Finset.univ : Finset V).filter (fun v => v.isLeft)).card = A := by
      calc ((Finset.univ : Finset V).filter (fun v => v.isLeft)).card
          = (Finset.univ : Finset (Fin A)).card := by
            refine Finset.card_bij (fun v _ => match v with | Sum.inl x => x | Sum.inr _ => (⟨0, by omega⟩ : Fin A))
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro u hu v hv heq
              have hu' := (Finset.mem_filter.mp hu).2; have hv' := (Finset.mem_filter.mp hv).2
              cases u <;> cases v <;> simp at hu' hv' heq ⊢
              exact congrArg Sum.inl heq
            · intro x _; exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        _ = A := by simp
    rw [hbij]; omega
  obtain ⟨S, L, hd, hS_type⟩ := centroid_decomp_aux G (fun v : V => v.isLeft) (2 * m - 1)
    htotW (Finset.univ : Finset V).card Finset.univ [] le_rfl hinit
  -- Helpers for left/right slices of any `c : Finset V`
  let getA : Finset V → Finset (Fin A) := fun c => Finset.univ.filter (fun x => Sum.inl x ∈ c)
  let getY : Finset V → Finset (Fin Y) := fun c => Finset.univ.filter (fun y => Sum.inr y ∈ c)
  have hgetA_card : ∀ c : Finset V, (getA c).card = (c.filter (fun v => v.isLeft)).card := by
    intro c
    refine Finset.card_bij (fun x _ => Sum.inl x)
      (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
      (fun _ _ _ _ h => Sum.inl.inj h) ?_
    intro v hv; obtain ⟨hvc, hvl⟩ := Finset.mem_filter.mp hv
    cases v with
    | inl x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩, rfl⟩
    | inr y => simp at hvl
  have hgetY_card : ∀ c : Finset V, (getY c).card = (c.filter (fun v => v.isRight)).card := by
    intro c
    refine Finset.card_bij (fun y _ => Sum.inr y)
      (fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩)
      (fun _ _ _ _ h => Sum.inr.inj h) ?_
    intro v hv; obtain ⟨hvc, hvr⟩ := Finset.mem_filter.mp hv
    cases v with
    | inl x => simp at hvr
    | inr y => exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩, rfl⟩
  -- Step 2: Subcase 1A — some `c ∈ L` has `(getY c).card >= 2*m`!
  by_cases h1A : ∃ c ∈ L, 2 * m ≤ (getY c).card
  · obtain ⟨c1, hc1L, hc1Y⟩ := h1A
    exact h2_subcase1A m hm hH1 G hbip hnoEmpty hnoCyc S L hd c1 hc1L hc1Y
  -- Step 3: Subcase 1B — every `c ∈ L` has `(getA c).card ≤ 2*m - 1 ∧ (getY c).card ≤ 2*m - 1`!
  push Not at h1A
  have hc_bounds : ∀ c ∈ L, (getA c).card ≤ 2 * m - 1 ∧ (getY c).card ≤ 2 * m - 1 := fun c hc =>
    ⟨by rw [hgetA_card]; exact hd.weight_le c hc, by have := h1A c hc; omega⟩
  -- Define per-component edge count (internal edges + edges to `S`)
  let compE : Finset V → ℕ := fun c =>
    (Finset.univ.filter fun p : Fin A × Fin Y =>
      G.Adj (Sum.inl p.1) (Sum.inr p.2) ∧
      ((p.1 ∈ getA c ∧ p.2 ∈ getY c) ∨
       (p.1 ∈ getA c ∧ p.2 ∈ getY S) ∨
       (p.1 ∈ getA S ∧ p.2 ∈ getY c))).card
  -- Every component `c ∈ L` has `compE c <= hComp m (getA c).card (getY c).card`!
  have hcompE_le : ∀ c ∈ L, compE c ≤ hComp m (getA c).card (getY c).card := by
    intro c hc
    obtain ⟨v, hv⟩ := hd.att_le_one c hc
    cases hveq : v with
    | inl xv =>
      by_cases hxvS : Sum.inl xv ∈ S
      · have hxv_not : xv ∉ getA c := fun h =>
          Finset.disjoint_left.mp (hd.disj_S c hc) (Finset.mem_filter.mp h).2 hxvS
        by_cases hYpos : 0 < (getY c).card
        · have hsub : (Finset.univ.filter fun p : Fin A × Fin Y =>
              G.Adj (Sum.inl p.1) (Sum.inr p.2) ∧
              ((p.1 ∈ getA c ∧ p.2 ∈ getY c) ∨ (p.1 ∈ getA c ∧ p.2 ∈ getY S) ∨ (p.1 ∈ getA S ∧ p.2 ∈ getY c))) ⊆
              (Finset.univ.filter fun p : Fin A × Fin Y =>
                p.1 ∈ insert xv (getA c) ∧ p.2 ∈ getY c ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
            intro p hp; obtain ⟨hadj, hcases⟩ := (Finset.mem_filter.mp hp).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hadj⟩
            · rcases hcases with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Finset.mem_insert_of_mem h1
              · exfalso
                have := hv (Sum.inl p.1) (Finset.mem_filter.mp h1).2 (Sum.inr p.2) (Finset.mem_filter.mp h2).2 hadj
                rw [hveq] at this; cases this
              · have heq := hv (Sum.inr p.2) (Finset.mem_filter.mp h2).2 (Sum.inl p.1) (Finset.mem_filter.mp h1).2 hadj.symm
                rw [hveq] at heq; exact Finset.mem_insert.mpr (Or.inl (Sum.inl.inj heq))
            · rcases hcases with ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
              · exact h2
              · exfalso
                have := hv (Sum.inl p.1) (Finset.mem_filter.mp h1).2 (Sum.inr p.2) (Finset.mem_filter.mp h2).2 hadj
                rw [hveq] at this; cases this
              · exact h2
          have h1 := (Finset.card_le_card hsub).trans (restrict_bip_gEG hm hH1 G hbip hnoCyc (insert xv (getA c)) (getY c))
          rw [Finset.card_insert_of_notMem hxv_not] at h1
          unfold hComp; simp only [hYpos, ↓reduceIte]; exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
        · have hsub : (Finset.univ.filter fun p : Fin A × Fin Y =>
              G.Adj (Sum.inl p.1) (Sum.inr p.2) ∧
              ((p.1 ∈ getA c ∧ p.2 ∈ getY c) ∨ (p.1 ∈ getA c ∧ p.2 ∈ getY S) ∨ (p.1 ∈ getA S ∧ p.2 ∈ getY c))) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
            obtain ⟨hadj, hcases⟩ := (Finset.mem_filter.mp hp).2
            rcases hcases with ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
            · exact hYpos (Finset.card_pos.mpr ⟨p.2, h2⟩)
            · have := hv (Sum.inl p.1) (Finset.mem_filter.mp h1).2 (Sum.inr p.2) (Finset.mem_filter.mp h2).2 hadj
              rw [hveq] at this; cases this
            · exact hYpos (Finset.card_pos.mpr ⟨p.2, h2⟩)
          show (Finset.univ.filter _).card ≤ _; rw [hsub]; simp
      · -- `v ∉ S`: no edges between `c` and `S` at all!
        have hsub : (Finset.univ.filter fun p : Fin A × Fin Y =>
            G.Adj (Sum.inl p.1) (Sum.inr p.2) ∧
            ((p.1 ∈ getA c ∧ p.2 ∈ getY c) ∨ (p.1 ∈ getA c ∧ p.2 ∈ getY S) ∨ (p.1 ∈ getA S ∧ p.2 ∈ getY c))) ⊆
            (Finset.univ.filter fun p : Fin A × Fin Y =>
              p.1 ∈ getA c ∧ p.2 ∈ getY c ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
          intro p hp; obtain ⟨hadj, hcases⟩ := (Finset.mem_filter.mp hp).2
          rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hadj⟩
          · exfalso; have := hv (Sum.inl p.1) (Finset.mem_filter.mp h1).2 (Sum.inr p.2) (Finset.mem_filter.mp h2).2 hadj
            rw [hveq] at this; cases this
          · exfalso; have heq := hv (Sum.inr p.2) (Finset.mem_filter.mp h2).2 (Sum.inl p.1) (Finset.mem_filter.mp h1).2 hadj.symm
            rw [hveq] at heq; exact hxvS (heq ▸ (Finset.mem_filter.mp h1).2)
        exact (Finset.card_le_card hsub).trans ((restrict_bip_gEG hm hH1 G hbip hnoCyc (getA c) (getY c)).trans (le_max_left _ _))
    | inr yv =>
      by_cases hyvS : Sum.inr yv ∈ S
      · have hyv_not : yv ∉ getY c := fun h =>
          Finset.disjoint_left.mp (hd.disj_S c hc) (Finset.mem_filter.mp h).2 hyvS
        by_cases hApos : 0 < (getA c).card
        · have hsub : (Finset.univ.filter fun p : Fin A × Fin Y =>
              G.Adj (Sum.inl p.1) (Sum.inr p.2) ∧
              ((p.1 ∈ getA c ∧ p.2 ∈ getY c) ∨ (p.1 ∈ getA c ∧ p.2 ∈ getY S) ∨ (p.1 ∈ getA S ∧ p.2 ∈ getY c))) ⊆
              (Finset.univ.filter fun p : Fin A × Fin Y =>
                p.1 ∈ getA c ∧ p.2 ∈ insert yv (getY c) ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
            intro p hp; obtain ⟨hadj, hcases⟩ := (Finset.mem_filter.mp hp).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hadj⟩
            · rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact h1
              · exact h1
              · exfalso
                have := hv (Sum.inr p.2) (Finset.mem_filter.mp h2).2 (Sum.inl p.1) (Finset.mem_filter.mp h1).2 hadj.symm
                rw [hveq] at this; cases this
            · rcases hcases with ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Finset.mem_insert_of_mem h2
              · have heq := hv (Sum.inl p.1) (Finset.mem_filter.mp h1).2 (Sum.inr p.2) (Finset.mem_filter.mp h2).2 hadj
                rw [hveq] at heq; exact Finset.mem_insert.mpr (Or.inl (Sum.inr.inj heq))
              · exfalso
                have := hv (Sum.inr p.2) (Finset.mem_filter.mp h2).2 (Sum.inl p.1) (Finset.mem_filter.mp h1).2 hadj.symm
                rw [hveq] at this; cases this
          have h1 := (Finset.card_le_card hsub).trans (restrict_bip_gEG hm hH1 G hbip hnoCyc (getA c) (insert yv (getY c)))
          rw [Finset.card_insert_of_notMem hyv_not] at h1
          unfold hComp; simp only [hApos, ↓reduceIte]; exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
        · have hsub : (Finset.univ.filter fun p : Fin A × Fin Y =>
              G.Adj (Sum.inl p.1) (Sum.inr p.2) ∧
              ((p.1 ∈ getA c ∧ p.2 ∈ getY c) ∨ (p.1 ∈ getA c ∧ p.2 ∈ getY S) ∨ (p.1 ∈ getA S ∧ p.2 ∈ getY c))) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
            obtain ⟨hadj, hcases⟩ := (Finset.mem_filter.mp hp).2
            rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact hApos (Finset.card_pos.mpr ⟨p.1, h1⟩)
            · exact hApos (Finset.card_pos.mpr ⟨p.1, h1⟩)
            · have := hv (Sum.inr p.2) (Finset.mem_filter.mp h2).2 (Sum.inl p.1) (Finset.mem_filter.mp h1).2 hadj.symm
              rw [hveq] at this; cases this
          show (Finset.univ.filter _).card ≤ _; rw [hsub]; simp
      · have hsub : (Finset.univ.filter fun p : Fin A × Fin Y =>
            G.Adj (Sum.inl p.1) (Sum.inr p.2) ∧
            ((p.1 ∈ getA c ∧ p.2 ∈ getY c) ∨ (p.1 ∈ getA c ∧ p.2 ∈ getY S) ∨ (p.1 ∈ getA S ∧ p.2 ∈ getY c))) ⊆
            (Finset.univ.filter fun p : Fin A × Fin Y =>
              p.1 ∈ getA c ∧ p.2 ∈ getY c ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
          intro p hp; obtain ⟨hadj, hcases⟩ := (Finset.mem_filter.mp hp).2
          rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hadj⟩
          · exfalso; have heq := hv (Sum.inl p.1) (Finset.mem_filter.mp h1).2 (Sum.inr p.2) (Finset.mem_filter.mp h2).2 hadj
            rw [hveq] at heq; exact hyvS (heq ▸ (Finset.mem_filter.mp h2).2)
          · exfalso; have := hv (Sum.inr p.2) (Finset.mem_filter.mp h2).2 (Sum.inl p.1) (Finset.mem_filter.mp h1).2 hadj.symm
            rw [hveq] at this; cases this
        exact (Finset.card_le_card hsub).trans ((restrict_bip_gEG hm hH1 G hbip hnoCyc (getA c) (getY c)).trans (le_max_left _ _))
  -- Total edges `<= bipEdgesSub G (getA S) (getY S) + (L.map compE).sum`
  have hE_tot : (Finset.univ.filter fun p : Fin A × Fin Y => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
      bipEdgesSub G (getA S) (getY S) + (L.map compE).sum := by
    let Eall := Finset.univ.filter fun p : Fin A × Fin Y => G.Adj (Sum.inl p.1) (Sum.inr p.2)
    let ES := Finset.univ.filter fun p : Fin A × Fin Y =>
      p.1 ∈ getA S ∧ p.2 ∈ getY S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
    let Ec : Finset V → Finset (Fin A × Fin Y) := fun c =>
      Finset.univ.filter fun p : Fin A × Fin Y =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2) ∧
        ((p.1 ∈ getA c ∧ p.2 ∈ getY c) ∨ (p.1 ∈ getA c ∧ p.2 ∈ getY S) ∨ (p.1 ∈ getA S ∧ p.2 ∈ getY c))
    have hsub : Eall ⊆ ES ∪ listUnion (L.map Ec) := by
      intro p hp; have hadj := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_union]
      have hx_cov : Sum.inl p.1 ∈ S ∪ listUnion L := by rw [hd.cover]; exact Finset.mem_univ _
      have hy_cov : Sum.inr p.2 ∈ S ∪ listUnion L := by rw [hd.cover]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hx_cov with hxS | hxL
      · rcases Finset.mem_union.mp hy_cov with hyS | hyL
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS⟩, hadj⟩)
        · obtain ⟨c, hcL, hyc⟩ := mem_listUnion.mp hyL
          exact Or.inr (mem_listUnion.mpr ⟨Ec c, List.mem_map.mpr ⟨c, hcL, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, Or.inr (Or.inr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc⟩⟩)⟩⟩)
      · obtain ⟨c, hcL, hxc⟩ := mem_listUnion.mp hxL
        rcases Finset.mem_union.mp hy_cov with hyS | hyL
        · exact Or.inr (mem_listUnion.mpr ⟨Ec c, List.mem_map.mpr ⟨c, hcL, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, Or.inr (Or.inl
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS⟩⟩)⟩⟩)
        · obtain ⟨c2, hc2L, hyc2⟩ := mem_listUnion.mp hyL
          have heq : c = c2 := by
            by_contra hne
            exact no_cross_of_mem_disj hd hcL hc2L hne hxc hyc2 hadj
          subst heq
          exact Or.inr (mem_listUnion.mpr ⟨Ec c, List.mem_map.mpr ⟨c, hcL, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, Or.inl
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc2⟩⟩⟩⟩)
    have hcard_u : ∀ M : List (Finset (Fin A × Fin Y)), (listUnion M).card ≤ (M.map Finset.card).sum := by
      intro M; induction M with
      | nil => simp [listUnion]
      | cons a t ih => simp only [listUnion, List.map_cons, List.sum_cons]; exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := hcard_u (L.map Ec)
    rw [List.map_map] at h2
    exact h1.trans (Nat.add_le_add_left h2 _)
  -- Partition `L` into `LI` (`cY < cA`) and `LJ` (`cA <= cY`)
  let isI : Finset V → Bool := fun c => decide ((getY c).card < (getA c).card)
  let LI := L.filter isI
  let LJ := L.filter (fun c => !isI c)
  have hsum_split : ∀ f : Finset V → ℕ, (L.map f).sum = (LI.map f).sum + (LJ.map f).sum := fun f => list_sum_filter_split L isI f
  set a := (getA S).card
  set b := (getY S).card
  set XI := (LI.map fun c => (getA c).card).sum
  set YI := (LI.map fun c => (getY c).card).sum
  set XJ := (LJ.map fun c => (getA c).card).sum
  set YJ := (LJ.map fun c => (getY c).card).sum
  set eB := bipEdgesSub G (getA S) (getY S)
  set eI := (LI.map compE).sum
  set eJ := (LJ.map compE).sum
  have hE_sum : (Finset.univ.filter fun p : Fin A × Fin Y => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
      eB + eI + eJ := by
    have := hsum_split compE; omega
  -- Exact vertex count identities `a + XI + XJ = 4*m - 1`, `b + YI + YJ = 4*m - 2`
  have hdisj_SL : Disjoint S (listUnion L) := by
    rw [Finset.disjoint_right]; intro x hxL hxS
    obtain ⟨c, hcL, hxc⟩ := mem_listUnion.mp hxL
    exact Finset.disjoint_left.mp (hd.disj_S c hcL) hxc hxS
  have hAtot_eq : a + XI + XJ = 4 * m - 1 := by
    have hLsum : (L.map fun c => (getA c).card).sum = XI + XJ := hsum_split (fun c => (getA c).card)
    have h1 : (S.filter (fun v : V => v.isLeft)).card + ((listUnion L).filter (fun v : V => v.isLeft)).card = 4 * m - 1 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_SL),
          ← Finset.filter_union, hd.cover]
      calc ((Finset.univ : Finset V).filter (fun v => v.isLeft)).card
          = (Finset.univ : Finset (Fin A)).card := by
            refine Finset.card_bij (fun v _ => match v with | Sum.inl x => x | Sum.inr _ => (⟨0, by omega⟩ : Fin A))
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro u hu v hv heq
              have hu' := (Finset.mem_filter.mp hu).2; have hv' := (Finset.mem_filter.mp hv).2
              cases u <;> cases v <;> simp at hu' hv' heq ⊢
              exact congrArg Sum.inl heq
            · intro x _; exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        _ = 4 * m - 1 := by simp [A]
    rw [card_filter_listUnion_of_pairwise _ hd.pw] at h1
    have h2 : (L.map fun c => (c.filter (fun v : V => v.isLeft)).card) = (L.map fun c => (getA c).card) :=
      List.map_congr_left (fun c _ => (hgetA_card c).symm)
    rw [h2, hLsum, ← hgetA_card S] at h1; omega
  have hYtot_eq : b + YI + YJ = 4 * m - 2 := by
    have hLsum : (L.map fun c => (getY c).card).sum = YI + YJ := hsum_split (fun c => (getY c).card)
    have h1 : (S.filter (fun v : V => v.isRight)).card + ((listUnion L).filter (fun v : V => v.isRight)).card = 4 * m - 2 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_SL),
          ← Finset.filter_union, hd.cover]
      calc ((Finset.univ : Finset V).filter (fun v => v.isRight)).card
          = (Finset.univ : Finset (Fin Y)).card := by
            refine Finset.card_bij (fun v _ => match v with | Sum.inr y => y | Sum.inl _ => (⟨0, by omega⟩ : Fin Y))
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro u hu v hv heq
              have hu' := (Finset.mem_filter.mp hu).2; have hv' := (Finset.mem_filter.mp hv).2
              cases u <;> cases v <;> simp at hu' hv' heq ⊢
              exact congrArg Sum.inr heq
            · intro y _; exact ⟨Sum.inr y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        _ = 4 * m - 2 := by simp [Y]
    rw [card_filter_listUnion_of_pairwise _ hd.pw] at h1
    have h2 : (L.map fun c => (c.filter (fun v : V => v.isRight)).card) = (L.map fun c => (getY c).card) :=
      List.map_congr_left (fun c _ => (hgetY_card c).symm)
    rw [h2, hLsum, ← hgetY_card S] at h1; omega
  have hYI_le_XI : YI ≤ XI :=
    list_sum_le_sum LI (fun c => (getY c).card) (fun c => (getA c).card)
      (fun c hc => by have := of_decide_eq_true (List.mem_filter.mp hc).2; omega)
  have hXJ_le_YJ : XJ ≤ YJ :=
    list_sum_le_sum LJ (fun c => (getA c).card) (fun c => (getY c).card)
      (fun c hc => by
        have h := (List.mem_filter.mp hc).2
        have hnot : ¬ ((getY c).card < (getA c).card) := fun hlt => by simp [isI, hlt] at h
        omega)
  -- `min XI YJ <= 2*m - 1` (since `LI` and `LJ` have NO edges between them!)
  have hnoIJ : XI ≤ 2 * m - 1 ∨ YJ ≤ 2 * m - 1 := by
    by_contra hboth; push Not at hboth
    let AI := getA (listUnion LI)
    let YJset := getY (listUnion LJ)
    have hAI_c : AI.card = XI := by
      rw [hgetA_card, card_filter_listUnion_of_pairwise _ (pairwise_of_filter _ hd.pw)]
      congr 1; exact List.map_congr_left (fun c _ => (hgetA_card c).symm)
    have hYJ_c : YJset.card = YJ := by
      rw [hgetY_card, card_filter_listUnion_of_pairwise _ (pairwise_of_filter _ hd.pw)]
      congr 1; exact List.map_congr_left (fun c _ => (hgetY_card c).symm)
    refine hnoK AI YJset (by omega) (by omega) ?_
    intro x hx y hy hadj
    obtain ⟨c1, hc1, hx1⟩ := mem_listUnion.mp (Finset.mem_filter.mp hx).2
    obtain ⟨c2, hc2, hy2⟩ := mem_listUnion.mp (Finset.mem_filter.mp hy).2
    have h1 := List.mem_filter.mp hc1; have h2 := List.mem_filter.mp hc2
    have hne : c1 ≠ c2 := fun heq => by subst heq; simp [h1.2] at h2
    exact no_cross_of_mem_disj hd h1.1 h2.1 hne hx1 hy2 hadj
  -- Bound `eB` via `H1` (`g_EG`) and `H2` (2-connected)
  have heB_bound : eB ≤ if min a b ≤ m - 1 then a * b
      else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
      else max ((m - 1) * max a b + min a b - (m - 1)) (((m + 1) / 2) * (a + b - (m + 1) / 2)) := by
    by_cases h1 : min a b ≤ m - 1
    · simp only [h1, ↓reduceIte]
      have hg : eB ≤ gEG m a b := restrict_bip_gEG hm hH1 G hbip hnoCyc (getA S) (getY S)
      unfold gEG at hg; simp only [h1, ↓reduceIte] at hg; exact hg
    · by_cases h2 : min a b ≤ 2 * m - 2
      · simp only [h1, h2, ↓reduceIte]
        have hg : eB ≤ gEG m a b := restrict_bip_gEG hm hH1 G hbip hnoCyc (getA S) (getY S)
        unfold gEG at hg; simp only [h1, h2, ↓reduceIte] at hg; exact hg
      · simp only [h1, h2, ↓reduceIte]
        have hScard_ge : 4 * m - 2 ≤ S.card := by
          have : a + b = S.card := by
            change (getA S).card + (getY S).card = S.card
            rw [hgetA_card, hgetY_card]
            have hd' : Disjoint (S.filter (fun v : V => v.isLeft)) (S.filter (fun v : V => v.isRight)) := by
              rw [Finset.disjoint_left]; intro v h1' h2'
              have hl := (Finset.mem_filter.mp h1').2; have hr := (Finset.mem_filter.mp h2').2
              cases v <;> simp at hl hr
            rw [← Finset.card_union_of_disjoint hd']
            congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]
            cases v <;> simp only [Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr,
              and_true, and_false, or_false, false_or, Bool.false_eq_true]
          omega
        rcases hS_type with hS1 | ⟨hS2, _⟩ | h2c
        · omega
        · omega
        · exact restrict_bip_twoConn hm hH2 G hbip hnoCyc S (getA S) (getY S)
            (fun x => by simp [getA]) (fun y => by simp [getY]) (by omega) h2c
  -- Bounds on `eI`: `hI1`, `hI2`, `hI3`
  have hI1 : eI ≤ (m - 1) * XI + YI := by
    have h1 := list_sum_le_sum LI compE (fun c => (m - 1) * (getA c).card + (getY c).card) (fun c hc => by
      have hcL := (List.mem_filter.mp hc).1
      have hlt : (getY c).card < (getA c).card := of_decide_eq_true (List.mem_filter.mp hc).2
      exact (hcompE_le c hcL).trans (hComp_lin_gt m _ _ hm (hc_bounds c hcL).1 hlt))
    rw [list_sum_add, list_sum_mul_left] at h1; exact h1
  have hI2 : eI ≤ (2 * m - 1) * YI + XI := by
    have h1 := list_sum_le_sum LI compE (fun c => (2 * m - 1) * (getY c).card + (getA c).card) (fun c hc => by
      have hcL := (List.mem_filter.mp hc).1
      have hlt : (getY c).card < (getA c).card := of_decide_eq_true (List.mem_filter.mp hc).2
      exact (hcompE_le c hcL).trans (hComp_col_cap m (2 * m - 1) _ _ hm (hc_bounds c hcL).1 (by omega)))
    rw [list_sum_add, list_sum_mul_left] at h1; exact h1
  have hI3 : 2 * m + 2 ≤ b + YJ → eI ≤ 2 * m * m := by
    intro hrI
    by_cases hLI : LI = []
    · simp [eI, hLI]
    · obtain ⟨c1, hc1LI, LI', hmax, hsum, hP, hidx⟩ := list_extract_max LI (fun c => (getA c).card) hLI
      have hc1L := (List.mem_filter.mp hc1LI).1
      have hba1 : (getY c1).card < (getA c1).card := of_decide_eq_true (List.mem_filter.mp hc1LI).2
      have hcap_all : ∀ c ∈ LI', (getA c).card ≤ min (getA c1).card (2 * m - 1 - (getA c1).card) := by
        intro c hc
        have hle1 := hmax c hc
        have hcLI : c ∈ LI := by
          obtain ⟨i, j, _, _, hj⟩ := hidx c hc
          exact hj ▸ List.getElem_mem j.isLt
        have hcL := (List.mem_filter.mp hcLI).1
        have hne : c1 ≠ c := by
          obtain ⟨i, j, hij, hi, hj⟩ := hidx c hc
          have hdisj : Disjoint LI[i] LI[j] := by
            have hpwI := pairwise_of_filter isI hd.pw
            rcases lt_trichotomy i.val j.val with hlt | heq | hgt
            · exact List.pairwise_iff_getElem.mp hpwI i.val j.val i.isLt j.isLt hlt
            · exact absurd (Fin.ext heq) hij
            · exact (List.pairwise_iff_getElem.mp hpwI j.val i.val j.isLt i.isLt hgt).symm
          intro heq; obtain ⟨u, hu⟩ := hd.nonempty c1 hc1L
          exact Finset.disjoint_left.mp hdisj (hi.symm ▸ hu) (hj.symm ▸ heq ▸ hu)
        have hsum_le : (getA c1).card + (getA c).card ≤ 2 * m - 1 := by
          by_contra hgt
          obtain ⟨v1, hv1⟩ := hd.att_le_one c1 hc1L
          obtain ⟨v2, hv2⟩ := hd.att_le_one c hcL
          let s1 : Finset (Fin Y) := Sum.elim (fun _ => ∅) (fun y => {y}) v1
          let s2 : Finset (Fin Y) := Sum.elim (fun _ => ∅) (fun y => {y}) v2
          let Sbad : Finset (Fin Y) := s1 ∪ s2
          have hSbad_le : Sbad.card ≤ 2 := by
            have h1 : s1.card ≤ 1 := by cases v1 <;> simp [s1]
            have h2 : s2.card ≤ 1 := by cases v2 <;> simp [s2]
            exact (Finset.card_union_le s1 s2).trans (by omega)
          let Yopp : Finset (Fin Y) := (getY S ∪ getY (listUnion LJ)) \ Sbad
          have hdisj_SYJ : Disjoint (getY S) (getY (listUnion LJ)) := by
            rw [Finset.disjoint_left]; intro y hyS hyJ
            obtain ⟨cj, hcj, hycj⟩ := mem_listUnion.mp (Finset.mem_filter.mp hyJ).2
            exact Finset.disjoint_left.mp (hd.disj_S cj (List.mem_filter.mp hcj).1) hycj (Finset.mem_filter.mp hyS).2
          have hYJ_c : (getY (listUnion LJ)).card = YJ := by
            rw [hgetY_card, card_filter_listUnion_of_pairwise _ (pairwise_of_filter _ hd.pw)]
            congr 1; exact List.map_congr_left (fun c' _ => (hgetY_card c').symm)
          have hYopp_c : 2 * m ≤ Yopp.card := by
            have hsd : (getY S ∪ getY (listUnion LJ)).card - Sbad.card ≤ Yopp.card :=
              Finset.le_card_sdiff Sbad (getY S ∪ getY (listUnion LJ))
            rw [Finset.card_union_of_disjoint hdisj_SYJ, hYJ_c] at hsd
            change b + YJ - Sbad.card ≤ Yopp.card at hsd; omega
          have hdisj_A12 : Disjoint (getA c1) (getA c) := by
            obtain ⟨i, j, hij, hi, hj⟩ := hidx c hc
            have hpwI := pairwise_of_filter isI hd.pw
            have hd12 : Disjoint c1 c := by
              rw [← hi, ← hj]
              rcases lt_trichotomy i.val j.val with hlt | heq | hgt
              · exact List.pairwise_iff_getElem.mp hpwI i.val j.val i.isLt j.isLt hlt
              · exact absurd (Fin.ext heq) hij
              · exact (List.pairwise_iff_getElem.mp hpwI j.val i.val j.isLt i.isLt hgt).symm
            rw [Finset.disjoint_left]; intro x hx1 hx2
            exact Finset.disjoint_left.mp hd12 (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
          refine hnoK (getA c1 ∪ getA c) Yopp (by rw [Finset.card_union_of_disjoint hdisj_A12]; omega) hYopp_c ?_
          intro x hx y hy hadj
          have hy_nS : y ∉ Sbad := (Finset.mem_sdiff.mp hy).2
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hy).1 with hyS | hyJ
          · rcases Finset.mem_union.mp hx with hx1 | hx2
            · have heq := hv1 (Sum.inl x) (Finset.mem_filter.mp hx1).2 (Sum.inr y) (Finset.mem_filter.mp hyS).2 hadj
              exact hy_nS (Finset.mem_union_left _ (by dsimp only [s1]; rw [← heq]; simp))
            · have heq := hv2 (Sum.inl x) (Finset.mem_filter.mp hx2).2 (Sum.inr y) (Finset.mem_filter.mp hyS).2 hadj
              exact hy_nS (Finset.mem_union_right _ (by dsimp only [s2]; rw [← heq]; simp))
          · obtain ⟨cj, hcj, hycj⟩ := mem_listUnion.mp (Finset.mem_filter.mp hyJ).2
            have hcjL := (List.mem_filter.mp hcj).1
            have hne1 : c1 ≠ cj := fun heq => by subst heq; have h1 := (List.mem_filter.mp hc1LI).2; have h2 := (List.mem_filter.mp hcj).2; simp [h1] at h2
            have hne2 : c ≠ cj := fun heq => by subst heq; have h1 := (List.mem_filter.mp hcLI).2; have h2 := (List.mem_filter.mp hcj).2; simp [h1] at h2
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · exact no_cross_of_mem_disj hd hc1L hcjL hne1 (Finset.mem_filter.mp hx1).2 hycj hadj
            · exact no_cross_of_mem_disj hd hcL hcjL hne2 (Finset.mem_filter.mp hx2).2 hycj hadj
        omega
      set Xr := (LI'.map fun c => (getA c).card).sum
      set Yr := (LI'.map fun c => (getY c).card).sum
      have hXI_eq : XI = (getA c1).card + Xr := hsum (fun c => (getA c).card)
      have hYI_eq : YI = (getY c1).card + Yr := hsum (fun c => (getY c).card)
      have heI_eq : eI = compE c1 + (LI'.map compE).sum := hsum compE
      have hLI'_in : ∀ c ∈ LI', c ∈ LI := (hP (· ∈ LI) (fun _ h => h)).2
      have hrem1 : (LI'.map compE).sum ≤ (m - 1) * Xr + Yr := by
        have h1 := list_sum_le_sum LI' compE (fun c => (m - 1) * (getA c).card + (getY c).card) (fun c hc => by
          have hcL := (List.mem_filter.mp (hLI'_in c hc)).1
          have hlt : (getY c).card < (getA c).card := of_decide_eq_true (List.mem_filter.mp (hLI'_in c hc)).2
          exact (hcompE_le c hcL).trans (hComp_lin_gt m _ _ hm (hc_bounds c hcL).1 hlt))
        rw [list_sum_add, list_sum_mul_left] at h1; exact h1
      have hrem2 : (LI'.map compE).sum ≤ min (getA c1).card (2 * m - 1 - (getA c1).card) * Yr + Xr := by
        have h1 := list_sum_le_sum LI' compE (fun c => min (getA c1).card (2 * m - 1 - (getA c1).card) * (getY c).card + (getA c).card) (fun c hc => by
          have hcL := (List.mem_filter.mp (hLI'_in c hc)).1
          have hlt : (getY c).card < (getA c).card := of_decide_eq_true (List.mem_filter.mp (hLI'_in c hc)).2
          exact (hcompE_le c hcL).trans (hComp_col_cap m _ _ _ hm (hcap_all c hc) (by omega)))
        rw [list_sum_add, list_sum_mul_left] at h1; exact h1
      have hcap0 : Xr > 0 → 1 ≤ min (getA c1).card (2 * m - 1 - (getA c1).card) := by
        intro hpos
        by_contra h0
        have hsum0 : Xr = 0 := by
          have hle := list_sum_le_sum LI' (fun c => (getA c).card) (fun _ => 0) (fun c hc => by
            have := hcap_all c hc; omega)
          simp at hle; omega
        omega
      have hbd := side_r2_bound m (getA c1).card (getY c1).card Xr Yr hm
        (hc_bounds c1 hc1L).1 (by omega) (by omega) (by omega) hcap0 (compE c1)
        ((hcompE_le c1 hc1L).trans (hComp_lin_gt m _ _ hm (hc_bounds c1 hc1L).1 hba1))
        (fun hsm => (hcompE_le c1 hc1L).trans (hComp_small_b m _ _ hm hsm (by omega)))
        ((hcompE_le c1 hc1L).trans (hComp_col_cap m _ _ _ hm le_rfl (by omega)))
      have : (LI'.map compE).sum ≤ min ((m - 1) * Xr + Yr) (min (getA c1).card (2 * m - 1 - (getA c1).card) * Yr + Xr) :=
        le_min hrem1 hrem2
      omega
  -- Bounds on `eJ`: handle `>= 2` `(2m-1, 2m-1)` pieces in `LJ` directly, else `extra <= m - 2`!
  let isBig : Finset V → Bool := fun c => decide ((getA c).card = 2 * m - 1 ∧ (getY c).card = 2 * m - 1)
  by_cases h2big : 2 ≤ (LJ.filter isBig).length
  · -- At least 2 pieces of size `(2m-1, 2m-1)` in `LJ` -> `a <= 1, b = 0, XI = 0, YI = 0, eB = 0, eI = 0`!
    have hBig_A : 2 * (2 * m - 1) ≤ XJ := by
      have hsub := list_sum_le_sum (LJ.filter isBig) (fun _ => 2 * m - 1) (fun c => (getA c).card)
        (fun c hc => by have := of_decide_eq_true (List.mem_filter.mp hc).2; omega)
      have hle : ((LJ.filter isBig).map (fun c => (getA c).card)).sum ≤ XJ := list_sum_filter_le LJ isBig (fun c => (getA c).card)
      simp at hsub; nlinarith only [h2big, hsub, hle]
    have hBig_Y : 2 * (2 * m - 1) ≤ YJ := by
      have hsub := list_sum_le_sum (LJ.filter isBig) (fun _ => 2 * m - 1) (fun c => (getY c).card)
        (fun c hc => by have := of_decide_eq_true (List.mem_filter.mp hc).2; omega)
      have hle : ((LJ.filter isBig).map (fun c => (getY c).card)).sum ≤ YJ := list_sum_filter_le LJ isBig (fun c => (getY c).card)
      simp at hsub; nlinarith only [h2big, hsub, hle]
    have hb0 : b = 0 := by omega
    have hYI0 : YI = 0 := by omega
    have hXI1 : XI ≤ 1 := by omega
    have heB0 : eB = 0 := by
      have h0 : min a b ≤ m - 1 := by omega
      simp only [h0, ↓reduceIte] at heB_bound; rw [hb0, mul_zero] at heB_bound; omega
    have heI_le : eI ≤ 1 := by rw [hYI0, mul_zero, zero_add] at hI2; omega
    have hBig_len : (LJ.filter isBig).length ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ (LJ.filter isBig).length := by omega
      have hsub := list_sum_le_sum (LJ.filter isBig) (fun _ => 2 * m - 1) (fun c => (getY c).card)
        (fun c hc => by have := of_decide_eq_true (List.mem_filter.mp hc).2; omega)
      have hle : ((LJ.filter isBig).map (fun c => (getY c).card)).sum ≤ YJ := list_sum_filter_le LJ isBig (fun c => (getY c).card)
      simp at hsub; have h3m : 3 * (2 * m - 1) ≤ (LJ.filter isBig).length * (2 * m - 1) := Nat.mul_le_mul_right _ h3; omega
    have heJ_le : eJ ≤ (m - 1) * YJ + XJ + 2 * (m - 2) := by
      have h1 := list_sum_le_sum LJ compE
        (fun c => (m - 1) * (getY c).card + (getA c).card + (if isBig c then m - 2 else 0)) (fun c hc => by
          have hcL := (List.mem_filter.mp hc).1
          have hle : (getA c).card ≤ (getY c).card := by
            have h := (List.mem_filter.mp hc).2
            have hnot : ¬ ((getY c).card < (getA c).card) := fun hlt => by simp [isI, hlt] at h
            omega
          have hlin := hComp_lin_eq m (getY c).card (getA c).card hm (hc_bounds c hcL).2 hle
          rw [hComp_comm] at hlin
          have hcond : (isBig c = true) ↔ ((getY c).card = 2 * m - 1 ∧ (getA c).card = 2 * m - 1) := by
            dsimp only [isBig]; rw [decide_eq_true_eq, and_comm]
          have hite : (if isBig c then m - 2 else 0) = (if (getY c).card = 2 * m - 1 ∧ (getA c).card = 2 * m - 1 then m - 2 else 0) := by
            by_cases hc' : isBig c = true
            · rw [if_pos hc', if_pos (hcond.mp hc')]
            · rw [if_neg hc', if_neg (fun h => hc' (hcond.mpr h))]
          rw [hite]
          exact (hcompE_le c hcL).trans hlin)
      rw [list_sum_add, list_sum_add, list_sum_mul_left] at h1
      have hbig_sum : ∀ M : List (Finset V), (M.map fun c => if isBig c then m - 2 else 0).sum = (M.filter isBig).length * (m - 2) := by
        intro M; induction M with
        | nil => simp
        | cons c t ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          cases isBig c <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ih, List.length_cons] <;> ring
      rw [hbig_sum LJ] at h1
      change eJ ≤ (m - 1) * YJ + XJ + (LJ.filter isBig).length * (m - 2) at h1
      have : (LJ.filter isBig).length * (m - 2) ≤ 2 * (m - 2) := Nat.mul_le_mul_right _ hBig_len
      omega
    have hYJ_le : YJ ≤ 4 * m - 2 := by omega
    have hXJ_le : XJ ≤ 4 * m - 1 := by omega
    zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hm hE_sum heB0 heI_le heJ_le hYJ_le hXJ_le ⊢
    have h1 : (0 : ℤ) ≤ ((m : ℤ) - 1) * (4 * m - 2 - YJ) := mul_nonneg (by linarith only [hm]) (by linarith only [hYJ_le])
    have hq : (0 : ℤ) ≤ ((m : ℤ) - 5) * (4 * (m : ℤ) + 5) := mul_nonneg (by linarith only [hm]) (by linarith only [hm])
    linarith only [hm, hE_sum, heB0, heI_le, heJ_le, hXJ_le, h1, hq]
  -- Otherwise `(LJ.filter isBig).length <= 1`!
  set extra := (LJ.filter isBig).length * (m - 2)
  have hex_bound : extra ≤ if 2 * m - 1 ≤ XJ ∧ 2 * m - 1 ≤ YJ then m - 2 else 0 := by
    by_cases hlen0 : (LJ.filter isBig).length = 0
    · simp [extra, hlen0]
    · have hlen1 : (LJ.filter isBig).length = 1 := by omega
      have hne : LJ.filter isBig ≠ [] := fun h => hlen0 (by simp [h])
      obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil _ hne
      have hc0J := (List.mem_filter.mp hc0).1
      have hc0b := of_decide_eq_true (List.mem_filter.mp hc0).2
      have hXJ_ge : 2 * m - 1 ≤ XJ := by
        have hm' : (getA c0).card ∈ LJ.map (fun c => (getA c).card) := List.mem_map.mpr ⟨c0, hc0J, rfl⟩
        have := List.le_sum_of_mem hm'; omega
      have hYJ_ge : 2 * m - 1 ≤ YJ := by
        have hm' : (getY c0).card ∈ LJ.map (fun c => (getY c).card) := List.mem_map.mpr ⟨c0, hc0J, rfl⟩
        have := List.le_sum_of_mem hm'; omega
      simp [extra, hlen1, hXJ_ge, hYJ_ge]
  have hJ1 : eJ ≤ (m - 1) * YJ + XJ + extra := by
    have h1 := list_sum_le_sum LJ compE
      (fun c => (m - 1) * (getY c).card + (getA c).card + (if isBig c then m - 2 else 0)) (fun c hc => by
        have hcL := (List.mem_filter.mp hc).1
        have hle : (getA c).card ≤ (getY c).card := by
          have h := (List.mem_filter.mp hc).2
          have hnot : ¬ ((getY c).card < (getA c).card) := fun hlt => by simp [isI, hlt] at h
          omega
        have hlin := hComp_lin_eq m (getY c).card (getA c).card hm (hc_bounds c hcL).2 hle
        rw [hComp_comm] at hlin
        have hcond : (isBig c = true) ↔ ((getY c).card = 2 * m - 1 ∧ (getA c).card = 2 * m - 1) := by
          dsimp only [isBig]; rw [decide_eq_true_eq, and_comm]
        have hite : (if isBig c then m - 2 else 0) = (if (getY c).card = 2 * m - 1 ∧ (getA c).card = 2 * m - 1 then m - 2 else 0) := by
          by_cases hc' : isBig c = true
          · rw [if_pos hc', if_pos (hcond.mp hc')]
          · rw [if_neg hc', if_neg (fun h => hc' (hcond.mpr h))]
        rw [hite]
        exact (hcompE_le c hcL).trans hlin)
    rw [list_sum_add, list_sum_add, list_sum_mul_left] at h1
    have hbig_sum : ∀ M : List (Finset V), (M.map fun c => if isBig c then m - 2 else 0).sum = (M.filter isBig).length * (m - 2) := by
      intro M; induction M with
      | nil => simp
      | cons c t ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases isBig c <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ih, List.length_cons] <;> ring
    rw [hbig_sum LJ] at h1; exact h1
  have hJ2 : eJ ≤ (2 * m - 1) * XJ + YJ := by
    have h1 := list_sum_le_sum LJ compE (fun c => (2 * m - 1) * (getA c).card + (getY c).card) (fun c hc => by
      have hcL := (List.mem_filter.mp hc).1
      have hle : (getA c).card ≤ (getY c).card := by
        have h := (List.mem_filter.mp hc).2
        have hnot : ¬ ((getY c).card < (getA c).card) := fun hlt => by simp [isI, hlt] at h
        omega
      have hcol := hComp_col_cap m (2 * m - 1) (getY c).card (getA c).card hm (hc_bounds c hcL).2 hle
      rw [hComp_comm] at hcol
      exact (hcompE_le c hcL).trans hcol)
    rw [list_sum_add, list_sum_mul_left] at h1; exact h1
  have hJ3 : 2 * m + 2 ≤ a + XI → eJ ≤ 2 * m * m := by
    intro hrJ
    have hXJ_le : XJ ≤ 2 * m - 3 := by omega
    by_cases hLJ : LJ = []
    · simp [eJ, hLJ]
    · obtain ⟨c1, hc1LJ, LJ', hmax, hsum, hP, hidx⟩ := list_extract_max LJ (fun c => (getY c).card) hLJ
      have hc1L := (List.mem_filter.mp hc1LJ).1
      have hab1 : (getA c1).card ≤ (getY c1).card := by
        have h := (List.mem_filter.mp hc1LJ).2
        have hnot : ¬ ((getY c1).card < (getA c1).card) := fun hlt => by simp [isI, hlt] at h
        omega
      have hcap_all : ∀ c ∈ LJ', (getY c).card ≤ min (getY c1).card (2 * m - 1 - (getY c1).card) := by
        intro c hc
        have hle1 := hmax c hc
        have hcLJ : c ∈ LJ := by
          obtain ⟨i, j, _, _, hj⟩ := hidx c hc
          exact hj ▸ List.getElem_mem j.isLt
        have hcL := (List.mem_filter.mp hcLJ).1
        have hsum_le : (getY c1).card + (getY c).card ≤ 2 * m - 1 := by
          by_contra hgt
          obtain ⟨v1, hv1⟩ := hd.att_le_one c1 hc1L
          obtain ⟨v2, hv2⟩ := hd.att_le_one c hcL
          let s1 : Finset (Fin A) := Sum.elim (fun x => {x}) (fun _ => ∅) v1
          let s2 : Finset (Fin A) := Sum.elim (fun x => {x}) (fun _ => ∅) v2
          let Sbad : Finset (Fin A) := s1 ∪ s2
          have hSbad_le : Sbad.card ≤ 2 := by
            have h1 : s1.card ≤ 1 := by cases v1 <;> simp [s1]
            have h2 : s2.card ≤ 1 := by cases v2 <;> simp [s2]
            exact (Finset.card_union_le s1 s2).trans (by omega)
          let Aopp : Finset (Fin A) := (getA S ∪ getA (listUnion LI)) \ Sbad
          have hdisj_SXI : Disjoint (getA S) (getA (listUnion LI)) := by
            rw [Finset.disjoint_left]; intro x hxS hxI
            obtain ⟨ci, hci, hxci⟩ := mem_listUnion.mp (Finset.mem_filter.mp hxI).2
            exact Finset.disjoint_left.mp (hd.disj_S ci (List.mem_filter.mp hci).1) hxci (Finset.mem_filter.mp hxS).2
          have hXI_c : (getA (listUnion LI)).card = XI := by
            rw [hgetA_card, card_filter_listUnion_of_pairwise _ (pairwise_of_filter _ hd.pw)]
            congr 1; exact List.map_congr_left (fun c' _ => (hgetA_card c').symm)
          have hAopp_c : 2 * m ≤ Aopp.card := by
            have hsd : (getA S ∪ getA (listUnion LI)).card - Sbad.card ≤ Aopp.card :=
              Finset.le_card_sdiff Sbad (getA S ∪ getA (listUnion LI))
            rw [Finset.card_union_of_disjoint hdisj_SXI, hXI_c] at hsd
            change a + XI - Sbad.card ≤ Aopp.card at hsd; omega
          have hdisj_Y12 : Disjoint (getY c1) (getY c) := by
            obtain ⟨i, j, hij, hi, hj⟩ := hidx c hc
            have hpwJ : LJ.Pairwise Disjoint := pairwise_of_filter (fun c => !isI c) hd.pw
            have hd12 : Disjoint c1 c := by
              rw [← hi, ← hj]
              rcases lt_trichotomy i.val j.val with hlt | heq | hgt
              · exact List.pairwise_iff_getElem.mp hpwJ i.val j.val i.isLt j.isLt hlt
              · exact absurd (Fin.ext heq) hij
              · exact (List.pairwise_iff_getElem.mp hpwJ j.val i.val j.isLt i.isLt hgt).symm
            rw [Finset.disjoint_left]; intro y hy1 hy2
            exact Finset.disjoint_left.mp hd12 (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
          refine hnoK Aopp (getY c1 ∪ getY c) hAopp_c (by rw [Finset.card_union_of_disjoint hdisj_Y12]; omega) ?_
          intro x hx y hy hadj
          have hx_nS : x ∉ Sbad := (Finset.mem_sdiff.mp hx).2
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1 with hxS | hxI
          · rcases Finset.mem_union.mp hy with hy1 | hy2
            · have heq := hv1 (Sum.inr y) (Finset.mem_filter.mp hy1).2 (Sum.inl x) (Finset.mem_filter.mp hxS).2 hadj.symm
              exact hx_nS (Finset.mem_union_left _ (by dsimp only [s1]; rw [← heq]; simp))
            · have heq := hv2 (Sum.inr y) (Finset.mem_filter.mp hy2).2 (Sum.inl x) (Finset.mem_filter.mp hxS).2 hadj.symm
              exact hx_nS (Finset.mem_union_right _ (by dsimp only [s2]; rw [← heq]; simp))
          · obtain ⟨ci, hci, hxci⟩ := mem_listUnion.mp (Finset.mem_filter.mp hxI).2
            have hciL := (List.mem_filter.mp hci).1
            have hne1 : ci ≠ c1 := fun heq => by subst heq; have h1 := (List.mem_filter.mp hci).2; have h2 := (List.mem_filter.mp hc1LJ).2; simp [h1] at h2
            have hne2 : ci ≠ c := fun heq => by subst heq; have h1 := (List.mem_filter.mp hci).2; have h2 := (List.mem_filter.mp hcLJ).2; simp [h1] at h2
            rcases Finset.mem_union.mp hy with hy1 | hy2
            · exact no_cross_of_mem_disj hd hciL hc1L hne1 hxci (Finset.mem_filter.mp hy1).2 hadj
            · exact no_cross_of_mem_disj hd hciL hcL hne2 hxci (Finset.mem_filter.mp hy2).2 hadj
        omega
      set Yr := (LJ'.map fun c => (getY c).card).sum
      set Xr := (LJ'.map fun c => (getA c).card).sum
      have hYJ_eq : YJ = (getY c1).card + Yr := hsum (fun c => (getY c).card)
      have hXJ_eq : XJ = (getA c1).card + Xr := hsum (fun c => (getA c).card)
      have heJ_eq : eJ = compE c1 + (LJ'.map compE).sum := hsum compE
      have hLJ'_in : ∀ c ∈ LJ', c ∈ LJ := (hP (· ∈ LJ) (fun _ h => h)).2
      have hrem1 : (LJ'.map compE).sum ≤ (m - 1) * Yr + Xr := by
        have h1 := list_sum_le_sum LJ' compE (fun c => (m - 1) * (getY c).card + (getA c).card) (fun c hc => by
          have hcL := (List.mem_filter.mp (hLJ'_in c hc)).1
          have hle : (getA c).card ≤ (getY c).card := by
            have h := (List.mem_filter.mp (hLJ'_in c hc)).2
            have hnot : ¬ ((getY c).card < (getA c).card) := fun hlt => by simp [isI, hlt] at h
            omega
          have hAc_le : (getA c).card ≤ 2 * m - 3 := by
            have hm' : (getA c).card ∈ LJ.map (fun c => (getA c).card) := List.mem_map.mpr ⟨c, hLJ'_in c hc, rfl⟩
            have := List.le_sum_of_mem hm'; omega
          have hlin := hComp_lin_eq m (getY c).card (getA c).card hm (hc_bounds c hcL).2 hle
          have hnb : ¬ ((getY c).card = 2 * m - 1 ∧ (getA c).card = 2 * m - 1) := by omega
          simp only [hnb, ↓reduceIte, add_zero] at hlin
          rw [hComp_comm] at hlin
          exact (hcompE_le c hcL).trans hlin)
        rw [list_sum_add, list_sum_mul_left] at h1; exact h1
      have hrem2 : (LJ'.map compE).sum ≤ min (getY c1).card (2 * m - 1 - (getY c1).card) * Xr + Yr := by
        have h1 := list_sum_le_sum LJ' compE (fun c => min (getY c1).card (2 * m - 1 - (getY c1).card) * (getA c).card + (getY c).card) (fun c hc => by
          have hcL := (List.mem_filter.mp (hLJ'_in c hc)).1
          have hle : (getA c).card ≤ (getY c).card := by
            have h := (List.mem_filter.mp (hLJ'_in c hc)).2
            have hnot : ¬ ((getY c).card < (getA c).card) := fun hlt => by simp [isI, hlt] at h
            omega
          have hcol := hComp_col_cap m _ (getY c).card (getA c).card hm (hcap_all c hc) hle
          rw [hComp_comm] at hcol
          exact (hcompE_le c hcL).trans hcol)
        rw [list_sum_add, list_sum_mul_left] at h1; exact h1
      have hcap0 : Yr > 0 → 1 ≤ min (getY c1).card (2 * m - 1 - (getY c1).card) := by
        intro hpos
        by_contra h0
        have hsum0 : Yr = 0 := by
          have hle := list_sum_le_sum LJ' (fun c => (getY c).card) (fun _ => 0) (fun c hc => by
            have := hcap_all c hc; omega)
          simp at hle; omega
        omega
      have hc1_lin : compE c1 ≤ (m - 1) * (getY c1).card + (getA c1).card := by
        have hlin := hComp_lin_eq m (getY c1).card (getA c1).card hm (hc_bounds c1 hc1L).2 hab1
        have hnb : ¬ ((getY c1).card = 2 * m - 1 ∧ (getA c1).card = 2 * m - 1) := by omega
        simp only [hnb, ↓reduceIte, add_zero] at hlin
        rw [hComp_comm] at hlin
        exact (hcompE_le c1 hc1L).trans hlin
      have hbd := side_r2_bound m (getY c1).card (getA c1).card Yr Xr hm
        (hc_bounds c1 hc1L).2 hab1 (by omega) (by omega) hcap0 (compE c1)
        hc1_lin
        (fun hsm => by
          have h := hComp_small_b m (getY c1).card (getA c1).card hm hsm hab1
          rw [hComp_comm] at h; exact (hcompE_le c1 hc1L).trans h)
        (by
          have h := hComp_col_cap m (getY c1).card (getY c1).card (getA c1).card hm le_rfl hab1
          rw [hComp_comm] at h; exact (hcompE_le c1 hc1L).trans h)
      have : (LJ'.map compE).sum ≤ min ((m - 1) * Yr + Xr) (min (getY c1).card (2 * m - 1 - (getY c1).card) * Xr + Yr) :=
        le_min hrem1 hrem2
      omega
  have hfinal := h2_subcase1B_alg m a b XI YI XJ YJ eB eI eJ extra hm hAtot_eq hYtot_eq
    hYI_le_XI hXJ_le_YJ hnoIJ heB_bound hI1 hI2 hI3 hJ1 hJ2 hJ3 hex_bound
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 3 hE_sum) hfinal

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H2_R1
