import OMAReductions.R_VizingConjecture_vizing_conjecture_R2_H2_R2

/-
# Vizing's Conjecture for `2 ≤ γ(G) ≤ 3`

We prove Vizing's conjecture whenever `2 ≤ G.dominationNumber ≤ 3` (for arbitrary finite graph `H`):
- Edge-maximal reduction: it suffices to consider graphs `G` such that adding any non-edge strictly
  decreases `G.dominationNumber`.
- `γ(G) = 2` (Barcalkin-German 1979): every edge-maximal graph with `γ(G) = 2` has a vertex
  partition into two cliques `C1, C2`, yielding two dominating sets of `H` of total size `≤ |D|`.
- `γ(G) = 3` (Sun 2004 / Bresar 2015): using a maximal valid partial projection `(A, f)` obeying
  Bresar's rule `(R)` and a simultaneous Step-3 re-projection on the independent set of remaining
  isolated `2/1` fibers, we partition any dominating set `D` of `G □ H` into three dominating sets
  of `H`.
-/

namespace OMA.VizingLe3

open Classical SimpleGraph

private def addEdge {α : Type} (G : SimpleGraph α) (a b : α) (hab : a ≠ b) : SimpleGraph α where
  Adj u v := G.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
  symm := by
    refine ⟨fun u v h => ?_⟩
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  loopless := by
    refine ⟨fun u h => ?_⟩
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact G.ne_of_adj h rfl
    · exact hab h
    · exact hab h.symm

private lemma le_addEdge {α : Type} (G : SimpleGraph α) (a b : α) (hab : a ≠ b) :
    G ≤ addEdge G a b hab := fun _ _ h => Or.inl h

private lemma dominationNumber_anti_of_le {α : Type} [Fintype α] [DecidableEq α]
    {G G' : SimpleGraph α} (hle : G ≤ G') :
    G'.dominationNumber ≤ G.dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber G
  refine le_trans (dominationNumber_le_of_isDominating G' D ?_) (le_of_eq hcard)
  intro v
  rcases hD v with hv | ⟨w, hw, hadj⟩
  · exact Or.inl hv
  · exact Or.inr ⟨w, hw, hle hadj⟩

private lemma boxProd_le_boxProd_left {α β : Type} {G G' : SimpleGraph α} (H : SimpleGraph β)
    (hle : G ≤ G') : SimpleGraph.boxProd G H ≤ SimpleGraph.boxProd G' H := by
  intro p q hpq
  rw [boxProd_adj] at hpq ⊢
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hle h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

private def IsEdgeMaximal {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) : Prop :=
  ∀ a b : α, (hab : a ≠ b) → ¬ G.Adj a b →
    (addEdge G a b hab).dominationNumber < G.dominationNumber

private lemma edge_maximal_reduction {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (k : ℕ) (H : SimpleGraph β)
    (hmax : ∀ G : SimpleGraph α, G.dominationNumber = k → IsEdgeMaximal G →
      k * H.dominationNumber ≤ (G □ H).dominationNumber) :
    ∀ G : SimpleGraph α, G.dominationNumber = k →
      k * H.dominationNumber ≤ (G □ H).dominationNumber := by
  let nonEdges : SimpleGraph α → Finset (α × α) :=
    fun G => Finset.univ.filter fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2
  suffices h : ∀ n (G : SimpleGraph α), (nonEdges G).card = n → G.dominationNumber = k →
      k * H.dominationNumber ≤ (G □ H).dominationNumber by
    intro G hG
    exact h (nonEdges G).card G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hcard hG
    by_cases hm : IsEdgeMaximal G
    · exact hmax G hG hm
    · unfold IsEdgeMaximal at hm
      push Not at hm
      rcases hm with ⟨a, b, hab, hnab, hge⟩
      let G' := addEdge G a b hab
      have hle : G ≤ G' := le_addEdge G a b hab
      have hG' : G'.dominationNumber = k :=
        le_antisymm ((dominationNumber_anti_of_le hle).trans (le_of_eq hG)) (hG ▸ hge)
      have hsub : nonEdges G' ⊂ nonEdges G := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hnab⟩, ?_⟩
          simp [nonEdges, G', addEdge]
        · intro p hp
          simp only [nonEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, fun h => hp.2 (hle h)⟩
      have hlt : (nonEdges G').card < n := hcard ▸ Finset.card_lt_card hsub
      exact (ih _ hlt G' rfl hG').trans (dominationNumber_anti_of_le (boxProd_le_boxProd_left H hle))

private lemma exists_nonedge_of_two_le {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hG : 2 ≤ G.dominationNumber) :
    ∃ a b : α, a ≠ b ∧ ¬ G.Adj a b := by
  by_contra h
  push Not at h
  by_cases hne : Nonempty α
  · obtain ⟨v⟩ := hne
    have hdom : G.IsDominating ({v} : Finset α) := by
      intro u
      by_cases huv : u = v
      · exact Or.inl (by simp [huv])
      · exact Or.inr ⟨v, by simp, h u v huv⟩
    have hle := dominationNumber_le_of_isDominating G {v} hdom
    simp at hle
    omega
  · rw [not_nonempty_iff] at hne
    have hle := dominationNumber_le_of_isDominating G ∅ (fun v => (IsEmpty.false v).elim)
    simp at hle
    omega

/- ### Case `γ(G) = 2` (Barcalkin-German 1979) -/

private lemma vizing_gamma_two_max {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    (hG : G.dominationNumber = 2) (hmax : IsEdgeMaximal G) :
    2 * H.dominationNumber ≤ (G □ H).dominationNumber := by
  have hnonadj_deg : ∀ u v : α, u ≠ v → ¬ G.Adj u v →
      (∀ w, w ≠ u → w ≠ v → G.Adj u w) ∨ (∀ w, w ≠ u → w ≠ v → G.Adj v w) := by
    intro u v huv hnuv
    have hlt := hmax u v huv hnuv
    rw [hG] at hlt
    obtain ⟨S, hS, hScard⟩ := exists_isNDominatingSet_dominationNumber (addEdge G u v huv)
    have hne : S.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      rcases hS u with hu | ⟨w, hw, _⟩ <;> simp [he] at *
    have hcard1 : S.card = 1 := by
      have : 0 < S.card := Finset.card_pos.mpr hne
      omega
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hzu_or_v : z = u ∨ z = v := by
      by_contra hnot
      push Not at hnot
      have hdomG : G.IsDominating ({z} : Finset α) := by
        intro w
        rcases hS w with hw | ⟨x, hx, hadj⟩
        · exact Or.inl hw
        · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
          subst hx
          rcases hadj with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨x, by simp, h1⟩
          · exact (hnot.2 rfl).elim
          · exact (hnot.1 rfl).elim
      have := dominationNumber_le_of_isDominating G {z} hdomG
      simp at this
      omega
    rcases hzu_or_v with rfl | rfl
    · left
      intro w hwu hwv
      rcases hS w with hw | ⟨x, hx, hadj⟩
      · simp at hw; exact (hwu hw).elim
      · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
        subst hx
        rcases hadj with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1.symm
        · exact (hwu h1).elim
        · exact (hwv h1).elim
    · right
      intro w hwu hwv
      rcases hS w with hw | ⟨x, hx, hadj⟩
      · simp at hw; exact (hwv hw).elim
      · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
        subst hx
        rcases hadj with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1.symm
        · exact (hwu h1).elim
        · exact (hwv h1).elim
  let coN : α → Finset α := fun x => Finset.univ.filter fun y => y ≠ x ∧ ¬ G.Adj x y
  let ord : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hco_mem : ∀ x y, y ∈ coN x ↔ y ≠ x ∧ ¬ G.Adj x y := by
    intro x y; simp [coN]
  have hdeg_one : ∀ u v, u ≠ v → ¬ G.Adj u v → (coN u).card = 1 ∨ (coN v).card = 1 := by
    intro u v huv hnuv
    rcases hnonadj_deg u v huv hnuv with hu | hv
    · left
      have : coN u = {v} := by
        ext w
        simp only [hco_mem, Finset.mem_singleton]
        constructor
        · rintro ⟨hwu, hnw⟩
          by_contra hwv
          exact hnw (hu w hwu hwv)
        · rintro rfl
          exact ⟨huv.symm, hnuv⟩
      simp [this]
    · right
      have : coN v = {u} := by
        ext w
        simp only [hco_mem, Finset.mem_singleton]
        constructor
        · rintro ⟨hwv, hnw⟩
          by_contra hwu
          exact hnw (hv w hwu hwv)
        · rintro rfl
          exact ⟨huv, fun h => hnuv h.symm⟩
      simp [this]
  let C1 : α → Prop := fun x =>
    2 ≤ (coN x).card ∨ ((coN x).card = 1 ∧ ∀ y ∈ coN x, (coN y).card = 1 ∧ ord x < ord y)
  have hC1_clique : ∀ x y, C1 x → C1 y → x ≠ y → G.Adj x y := by
    intro x y hx hy hxy
    by_contra hnxy
    have hyx : y ∈ coN x := (hco_mem x y).mpr ⟨hxy.symm, hnxy⟩
    have hxy' : x ∈ coN y := (hco_mem y x).mpr ⟨hxy, fun h => hnxy h.symm⟩
    rcases hdeg_one x y hxy hnxy with hdx | hdy
    · rcases hx with h2 | ⟨_, hfor⟩
      · omega
      · obtain ⟨hdy1, hlt1⟩ := hfor y hyx
        rcases hy with h2' | ⟨_, hfor'⟩
        · omega
        · obtain ⟨_, hlt2⟩ := hfor' x hxy'
          exact lt_asymm hlt1 hlt2
    · rcases hy with h2 | ⟨_, hfor⟩
      · omega
      · obtain ⟨hdx1, hlt1⟩ := hfor x hxy'
        rcases hx with h2' | ⟨_, hfor'⟩
        · omega
        · obtain ⟨_, hlt2⟩ := hfor' y hyx
          exact lt_asymm hlt1 hlt2
  have hC2_clique : ∀ x y, ¬ C1 x → ¬ C1 y → x ≠ y → G.Adj x y := by
    intro x y hnx hny hxy
    by_contra hnxy
    have hyx : y ∈ coN x := (hco_mem x y).mpr ⟨hxy.symm, hnxy⟩
    have hxy' : x ∈ coN y := (hco_mem y x).mpr ⟨hxy, fun h => hnxy h.symm⟩
    have hdx_pos : 1 ≤ (coN x).card := Finset.card_pos.mpr ⟨y, hyx⟩
    have hdy_pos : 1 ≤ (coN y).card := Finset.card_pos.mpr ⟨x, hxy'⟩
    have hdx1 : (coN x).card = 1 := by
      have : ¬ 2 ≤ (coN x).card := fun h => hnx (Or.inl h)
      omega
    have hdy1 : (coN y).card = 1 := by
      have : ¬ 2 ≤ (coN y).card := fun h => hny (Or.inl h)
      omega
    have hco_x : coN x = {y} := Finset.card_eq_one.mp hdx1 |>.elim fun z hz => by
      have : y ∈ ({z} : Finset α) := hz ▸ hyx
      simp only [Finset.mem_singleton] at this
      exact this ▸ hz
    have hco_y : coN y = {x} := Finset.card_eq_one.mp hdy1 |>.elim fun z hz => by
      have : x ∈ ({z} : Finset α) := hz ▸ hxy'
      simp only [Finset.mem_singleton] at this
      exact this ▸ hz
    rcases lt_trichotomy (ord x) (ord y) with hlt | heq | hgt
    · apply hnx
      right
      refine ⟨hdx1, fun z hz => ?_⟩
      rw [hco_x, Finset.mem_singleton] at hz
      subst hz
      exact ⟨hdy1, hlt⟩
    · exact hxy (ord.injective heq)
    · apply hny
      right
      refine ⟨hdy1, fun z hz => ?_⟩
      rw [hco_y, Finset.mem_singleton] at hz
      subst hz
      exact ⟨hdx1, hgt⟩
  obtain ⟨a0, b0, hab0, hnab0⟩ := exists_nonedge_of_two_le G (by omega)
  have hC1_ne : ∃ x, C1 x := by
    by_contra h
    push Not at h
    exact hnab0 (hC2_clique a0 b0 (h a0) (h b0) hab0)
  have hC2_ne : ∃ x, ¬ C1 x := by
    by_contra h
    push Not at h
    exact hnab0 (hC1_clique a0 b0 (h a0) (h b0) hab0)
  obtain ⟨D, hD, hDcard⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  let n1 : β → ℕ := fun h => (D.filter fun p => p.2 = h ∧ C1 p.1).card
  let n2 : β → ℕ := fun h => (D.filter fun p => p.2 = h ∧ ¬ C1 p.1).card
  let A1 : Finset β := Finset.univ.filter fun h => 1 ≤ n1 h ∨ 2 ≤ n2 h
  let A2 : Finset β := Finset.univ.filter fun h => 1 ≤ n2 h ∨ 2 ≤ n1 h
  have hdom_side : ∀ (P : α → Prop) (A : Finset β),
      (∀ x y, P x → P y → x ≠ y → G.Adj x y) →
      (∀ x y, ¬ P x → ¬ P y → x ≠ y → G.Adj x y) →
      (∃ x, P x) →
      (∀ h, h ∈ A ↔ 1 ≤ (D.filter fun p => p.2 = h ∧ P p.1).card ∨
        2 ≤ (D.filter fun p => p.2 = h ∧ ¬ P p.1).card) →
      H.IsDominating A := by
    intro P A hPcl hNPcl hPne hAiff h
    by_contra hnot
    push Not at hnot
    obtain ⟨hnA, hnb⟩ := hnot
    have h1 : (D.filter fun p => p.2 = h ∧ P p.1).card = 0 := by
      have := mt (hAiff h).mpr hnA
      push Not at this
      omega
    have h2 : (D.filter fun p => p.2 = h ∧ ¬ P p.1).card ≤ 1 := by
      have := mt (hAiff h).mpr hnA
      push Not at this
      omega
    have hnb0 : ∀ h', H.Adj h h' → (D.filter fun p => p.2 = h' ∧ P p.1).card = 0 := by
      intro h' hadj
      have hnA' : h' ∉ A := fun hm => hnb h' hm hadj
      have := mt (hAiff h').mpr hnA'
      push Not at this
      omega
    have hhor : ∀ x, P x → ∃ y, (y, h) ∈ D ∧ ¬ P y ∧ G.Adj x y := by
      intro x hx
      rcases hD (x, h) with hmem | ⟨⟨y, h'⟩, hyD, hadj⟩
      · have : (x, h) ∈ D.filter fun p => p.2 = h ∧ P p.1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hmem, rfl, hx⟩
        have := Finset.card_pos.mpr ⟨(x, h), this⟩
        omega
      · rw [boxProd_adj] at hadj
        rcases hadj with ⟨hxy, rfl⟩ | ⟨hhh', rfl⟩
        · by_cases hyP : P y
          · have : (y, h) ∈ D.filter fun p => p.2 = h ∧ P p.1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hyD, rfl, hyP⟩
            have := Finset.card_pos.mpr ⟨(y, h), this⟩
            omega
          · exact ⟨y, Finset.mem_coe.mp hyD, hyP, hxy⟩
        · have : (x, h') ∈ D.filter fun p => p.2 = h' ∧ P p.1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hyD, rfl, hx⟩
          have := Finset.card_pos.mpr ⟨(x, h'), this⟩
          have := hnb0 h' hhh'
          omega
    obtain ⟨x0, hx0⟩ := hPne
    obtain ⟨y0, hy0D, hy0NP, _⟩ := hhor x0 hx0
    have hy0_uniq : ∀ y, (y, h) ∈ D → ¬ P y → y = y0 := by
      intro y hyD hyNP
      by_contra hne
      have hpair : ({(y, h), (y0, h)} : Finset (α × β)) ⊆
          D.filter fun p => p.2 = h ∧ ¬ P p.1 := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hyD, rfl, hyNP⟩
        · exact Finset.mem_filter.mpr ⟨hy0D, rfl, hy0NP⟩
      have hcard2 : ({(y, h), (y0, h)} : Finset (α × β)).card = 2 := by
        rw [Finset.card_pair]
        intro heq
        exact hne (Prod.mk.inj heq).1
      have := Finset.card_le_card hpair
      omega
    have hdom1 : G.IsDominating ({y0} : Finset α) := by
      intro u
      by_cases hu : P u
      · obtain ⟨y, hyD, hyNP, hadj⟩ := hhor u hu
        rw [hy0_uniq y hyD hyNP] at hadj
        exact Or.inr ⟨y0, by simp, hadj⟩
      · by_cases huy : u = y0
        · exact Or.inl (by simp [huy])
        · exact Or.inr ⟨y0, by simp, hNPcl u y0 hu hy0NP huy⟩
    have := dominationNumber_le_of_isDominating G {y0} hdom1
    simp at this
    omega
  have hA1 : H.IsDominating A1 :=
    hdom_side C1 A1 hC1_clique hC2_clique hC1_ne (fun h => by
      simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and, n1, n2]
      convert Iff.rfl)
  have hA2 : H.IsDominating A2 :=
    hdom_side (fun x => ¬ C1 x) A2 hC2_clique
      (fun x y hx hy => hC1_clique x y (not_not.mp hx) (not_not.mp hy))
      hC2_ne (fun h => by
        simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and, n1, n2, not_not]
        convert Iff.rfl)
  have hsum : A1.card + A2.card ≤ D.card := by
    have h1 : A1.card = ∑ h : β, if h ∈ A1 then 1 else 0 := by simp
    have h2 : A2.card = ∑ h : β, if h ∈ A2 then 1 else 0 := by simp
    have hD_eq : D.card = ∑ h : β, (n1 h + n2 h) := by
      have hpart : ∀ h : β, n1 h + n2 h = (D.filter fun p => p.2 = h).card := by
        intro h
        have hdisj : Disjoint (D.filter fun p => p.2 = h ∧ C1 p.1)
            (D.filter fun p => p.2 = h ∧ ¬ C1 p.1) := by
          rw [Finset.disjoint_filter]
          intro p _ h1 h2; exact h2.2 h1.2
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1
        ext p
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      simp_rw [hpart]
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp
      · intro h1 _ h2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro p _ hp1 hp2
        exact hne (hp1.symm.trans hp2)
    rw [h1, h2, ← Finset.sum_add_distrib, hD_eq]
    refine Finset.sum_le_sum fun h _ => ?_
    simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  have hle1 := dominationNumber_le_of_isDominating H A1 hA1
  have hle2 := dominationNumber_le_of_isDominating H A2 hA2
  omega

/- ### Case `γ(G) = 3` (Bresar 2015 via maximal good partial projection) -/

private lemma fin3_eq (m : Fin 3) : m = 0 ∨ m = 1 ∨ m = 2 := by
  rcases m with ⟨_ | _ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma exists_good_triple {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hG : G.dominationNumber = 3) (hmax : IsEdgeMaximal G) :
    ∃ v : Fin 3 → α,
      Function.Injective v ∧
      (∀ x, (∃ i : Fin 3, x = v i) ∨ ∃ i : Fin 3, G.Adj x (v i)) ∧
      ¬ G.Adj (v 0) (v 2) ∧
      ¬ G.Adj (v 1) (v 2) ∧
      (∀ x, x ≠ v 2 → x = v 0 ∨ x = v 1 ∨ G.Adj x (v 0) ∨ G.Adj x (v 1)) := by
  obtain ⟨a, c, hac, hnac⟩ := exists_nonedge_of_two_le G (by omega)
  have hlt := hmax a c hac hnac
  rw [hG] at hlt
  obtain ⟨S, hS, hScard⟩ := exists_isNDominatingSet_dominationNumber (addEdge G a c hac)
  have hS_not_G : ¬ G.IsDominating S := fun h => by
    have := dominationNumber_le_of_isDominating G S h
    omega
  have ha_or_c : a ∈ S ∨ c ∈ S := by
    by_contra hnot
    push Not at hnot
    apply hS_not_G
    intro x
    rcases hS x with hx | ⟨w, hw, hadj⟩
    · exact Or.inl hx
    · rcases hadj with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨w, hw, h1⟩
      · exact (hnot.2 (Finset.mem_coe.mp hw)).elim
      · exact (hnot.1 (Finset.mem_coe.mp hw)).elim
  have hmain : ∀ a' c' : α, (hac' : a' ≠ c') → ¬ G.Adj a' c' →
      ∀ T : Finset α, (addEdge G a' c' hac').IsDominating T → T.card ≤ 2 → a' ∈ T →
      ∃ b : α, a' ≠ b ∧ b ≠ c' ∧
        (∀ x, x ≠ c' → x = a' ∨ x = b ∨ G.Adj x a' ∨ G.Adj x b) := by
    intro a' c' hac' hnac' T hT hTcard haT
    have hT2 : T.card = 2 := by
      by_contra hne2
      have hT1 : T.card = 1 := by
        have := Finset.card_pos.mpr ⟨a', haT⟩
        omega
      have hTeq : T = {a'} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨haT, fun x hx => by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hT1
          have h1 : a' = z := by simpa [hz] using haT
          have h2 : x = z := by simpa [hz] using hx
          exact h2.trans h1.symm⟩
      have hdom2 : G.IsDominating ({a', c'} : Finset α) := by
        intro x
        by_cases hxc : x = c'
        · exact Or.inl (by simp [hxc])
        · rcases hT x with hx | ⟨w, hw, hadj⟩
          · rw [hTeq] at hx; simp at hx; exact Or.inl (by simp [hx])
          · rw [hTeq] at hw; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
            subst hw
            rcases hadj with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inr ⟨w, by simp, h1⟩
            · exact (hac' h2).elim
            · exact (hxc h1).elim
      have := dominationNumber_le_of_isDominating G {a', c'} hdom2
      have hcp : ({a', c'} : Finset α).card ≤ 2 := Finset.card_le_two
      omega
    have hsub : (T.erase a').card = 1 := by
      rw [Finset.card_erase_of_mem haT, hT2]
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hsub
    have hba : b ≠ a' := by
      have : b ∈ T.erase a' := by simp [hb]
      exact (Finset.mem_erase.mp this).1
    have hbT : b ∈ T := by
      have : b ∈ T.erase a' := by simp [hb]
      exact (Finset.mem_erase.mp this).2
    have hTeq : T = {a', b} := by
      ext x
      constructor
      · intro hx
        by_cases hxa : x = a'
        · simp [hxa]
        · have : x ∈ T.erase a' := Finset.mem_erase.mpr ⟨hxa, hx⟩
          rw [hb, Finset.mem_singleton] at this
          simp [this]
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact haT
        · exact hbT
    have hbc : b ≠ c' := by
      rintro rfl
      have hdom2 : G.IsDominating ({a', b} : Finset α) := by
        intro x
        rcases hT x with hx | ⟨w, hw, hadj⟩
        · exact Or.inl (by simpa [hTeq] using hx)
        · rw [hTeq] at hw
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hw
          rcases hadj with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr ⟨w, by simpa using hw, h1⟩
          · exact Or.inl (by simp [h1])
          · exact Or.inl (by simp [h1])
      have := dominationNumber_le_of_isDominating G {a', b} hdom2
      have hcp : ({a', b} : Finset α).card ≤ 2 := Finset.card_le_two
      omega
    refine ⟨b, hba.symm, hbc, fun x hxc => ?_⟩
    rcases hT x with hx | ⟨w, hw, hadj⟩
    · rw [hTeq] at hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rw [hTeq] at hw
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hadj with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hw with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr h1))
      · exact Or.inl rfl
      · exact (hxc rfl).elim
  have hbuild : ∀ a' b' c' : α, a' ≠ b' → a' ≠ c' → b' ≠ c' →
      (∀ x, x ≠ c' → x = a' ∨ x = b' ∨ G.Adj x a' ∨ G.Adj x b') →
      ∃ v : Fin 3 → α,
        Function.Injective v ∧
        (∀ x, (∃ i : Fin 3, x = v i) ∨ ∃ i : Fin 3, G.Adj x (v i)) ∧
        ¬ G.Adj (v 0) (v 2) ∧
        ¬ G.Adj (v 1) (v 2) ∧
        (∀ x, x ≠ v 2 → x = v 0 ∨ x = v 1 ∨ G.Adj x (v 0) ∨ G.Adj x (v 1)) := by
    intro a' b' c' hab' hac' hbc' hcov
    have hna' : ¬ G.Adj a' c' := by
      intro hadj
      have hdom2 : G.IsDominating ({a', b'} : Finset α) := by
        intro x
        by_cases hxc : x = c'
        · subst hxc; exact Or.inr ⟨a', by simp, hadj.symm⟩
        · rcases hcov x hxc with rfl | rfl | h1 | h2
          · exact Or.inl (by simp)
          · exact Or.inl (by simp)
          · exact Or.inr ⟨a', by simp, h1⟩
          · exact Or.inr ⟨b', by simp, h2⟩
      have := dominationNumber_le_of_isDominating G {a', b'} hdom2
      have hcp : ({a', b'} : Finset α).card ≤ 2 := Finset.card_le_two
      omega
    have hnb' : ¬ G.Adj b' c' := by
      intro hadj
      have hdom2 : G.IsDominating ({a', b'} : Finset α) := by
        intro x
        by_cases hxc : x = c'
        · subst hxc; exact Or.inr ⟨b', by simp, hadj.symm⟩
        · rcases hcov x hxc with rfl | rfl | h1 | h2
          · exact Or.inl (by simp)
          · exact Or.inl (by simp)
          · exact Or.inr ⟨a', by simp, h1⟩
          · exact Or.inr ⟨b', by simp, h2⟩
      have := dominationNumber_le_of_isDominating G {a', b'} hdom2
      have hcp : ({a', b'} : Finset α).card ≤ 2 := Finset.card_le_two
      omega
    let v : Fin 3 → α := ![a', b', c']
    refine ⟨v, ?_, ?_, hna', hnb', hcov⟩
    · intro i j hij
      rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
        simp [v] at hij ⊢
      · exact (hab' hij).elim
      · exact (hac' hij).elim
      · exact (hab' hij.symm).elim
      · exact (hbc' hij).elim
      · exact (hac' hij.symm).elim
      · exact (hbc' hij.symm).elim
    · intro x
      by_cases hxc : x = c'
      · exact Or.inl ⟨2, hxc⟩
      · rcases hcov x hxc with rfl | rfl | h1 | h2
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inl ⟨1, rfl⟩
        · exact Or.inr ⟨0, h1⟩
        · exact Or.inr ⟨1, h2⟩
  rcases ha_or_c with haS | hcS
  · obtain ⟨b, hab, hbc, hcov⟩ := hmain a c hac hnac S hS (by omega) haS
    exact hbuild a b c hab hac hbc hcov
  · have hS' : (addEdge G c a hac.symm).IsDominating S := by
      intro x
      rcases hS x with hx | ⟨w, hw, hadj⟩
      · exact Or.inl hx
      · refine Or.inr ⟨w, hw, ?_⟩
        rcases hadj with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨b, hcb, hba, hcov⟩ := hmain c a hac.symm (fun h => hnac h.symm) S hS' (by omega) hcS
    exact hbuild c b a hcb hac.symm hba hcov

private lemma fin3_pair_cover {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {S1 S2 : Finset (Fin 3)}
    (h1 : 2 ≤ S1.card) (h2 : 2 ≤ S2.card)
    (hi : i ∈ S1 ∨ i ∈ S2) (hj : j ∈ S1 ∨ j ∈ S2) :
    (i ∈ S1 ∧ j ∈ S2) ∨ (j ∈ S1 ∧ i ∈ S2) := by
  have hall : ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by
    intro m
    rcases fin3_eq i with rfl | rfl | rfl <;>
    rcases fin3_eq j with rfl | rfl | rfl <;>
    rcases fin3_eq k with rfl | rfl | rfl <;>
    rcases fin3_eq m with rfl | rfl | rfl <;> simp_all
  have hmem_pair : ∀ S : Finset (Fin 3), 2 ≤ S.card → i ∈ S ∨ j ∈ S := by
    intro S hS
    by_contra hnot
    push Not at hnot
    have hsub : S ⊆ {k} := by
      intro m hm
      rw [Finset.mem_singleton]
      rcases hall m with rfl | rfl | rfl
      · exact (hnot.1 hm).elim
      · exact (hnot.2 hm).elim
      · rfl
    have := Finset.card_le_card hsub
    simp at this
    omega
  rcases hmem_pair S1 h1 with hi1 | hj1 <;> rcases hmem_pair S2 h2 with hi2 | hj2
  · rcases hj with hj1' | hj2'
    · exact Or.inr ⟨hj1', hi2⟩
    · exact Or.inl ⟨hi1, hj2'⟩
  · exact Or.inl ⟨hi1, hj2⟩
  · exact Or.inr ⟨hj1, hi2⟩
  · rcases hi with hi1' | hi2'
    · exact Or.inl ⟨hi1', hj2⟩
    · exact Or.inr ⟨hj1, hi2'⟩

private lemma fin3_exhaust {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (m : Fin 3) :
    m = i ∨ m = j ∨ m = k := by
  rcases fin3_eq i with rfl | rfl | rfl <;>
  rcases fin3_eq j with rfl | rfl | rfl <;>
  rcases fin3_eq k with rfl | rfl | rfl <;>
  rcases fin3_eq m with rfl | rfl | rfl <;> simp_all

private lemma fin3_other_two (k : Fin 3) : ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  rcases fin3_eq k with rfl | rfl | rfl
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private structure V3Ctx (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] where
  G : SimpleGraph α
  H : SimpleGraph β
  hG : G.dominationNumber = 3
  v : Fin 3 → α
  hv_inj : Function.Injective v
  hv_dom : ∀ x, (∃ i : Fin 3, x = v i) ∨ ∃ i : Fin 3, G.Adj x (v i)
  hv02 : ¬ G.Adj (v 0) (v 2)
  hv12 : ¬ G.Adj (v 1) (v 2)
  hv01_cov : ∀ x, x ≠ v 2 → x = v 0 ∨ x = v 1 ∨ G.Adj x (v 0) ∨ G.Adj x (v 1)
  D : Finset (α × β)
  hD : (G □ H).IsDominating D

namespace V3Ctx

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (c : V3Ctx α β)

def inI (x : α) : Prop := ∃ i : Fin 3, x = c.v i
def P (i : Fin 3) (x : α) : Prop := ¬ c.inI x ∧ ∀ j : Fin 3, c.G.Adj x (c.v j) ↔ j = i
def Q (i : Fin 3) (x : α) : Prop := x = c.v i ∨ c.P i x
def inQ (x : α) : Prop := ∃ i : Fin 3, c.Q i x
noncomputable def S (x : α) : Finset (Fin 3) := Finset.univ.filter fun j => c.G.Adj x (c.v j)
def closedN (h h' : β) : Prop := h' = h ∨ c.H.Adj h h'
noncomputable def U (h : β) : Finset (Fin 3) :=
  Finset.univ.filter fun i => ∀ x h', c.Q i x → c.closedN h h' → (x, h') ∉ c.D
noncomputable def M (h : β) : Finset α :=
  (c.D.filter fun p => p.2 = h ∧ ¬ c.inQ p.1).image Prod.fst
noncomputable def F (h : β) : Finset α :=
  (c.D.filter fun p => p.2 = h).image Prod.fst
noncomputable def projSet (A : Finset β) (f : α × β → Fin 3) (m : Fin 3) : Finset β :=
  Finset.univ.filter fun h =>
    (h ∈ A ∧ ∃ x, (x, h) ∈ c.D ∧ f (x, h) = m) ∨
    (h ∉ A ∧ ∃ x, c.Q m x ∧ (x, h) ∈ c.D)
def QKeepAt (f : α × β → Fin 3) (h : β) : Prop :=
  ∀ m : Fin 3, (∃ x, c.Q m x ∧ (x, h) ∈ c.D) → ∃ x, (x, h) ∈ c.D ∧ f (x, h) = m
def RRuleAt (f : α × β → Fin 3) (h : β) : Prop :=
  ∀ x, (x, h) ∈ c.D → ¬ c.inQ x → ∃ m ∈ c.S x, ∃ y, (y, h) ∈ c.D ∧ f (y, h) = m
def Good (A : Finset β) (f : α × β → Fin 3) : Prop :=
  (∀ h ∈ A, c.QKeepAt f h) ∧
  (∀ h ∈ A, c.RRuleAt f h) ∧
  (∀ h ∈ A, ∀ m : Fin 3, ∃ h', c.closedN h h' ∧ h' ∈ c.projSet A f m)
noncomputable def qIdx (x : α) : Fin 3 :=
  if c.Q 0 x then 0 else if c.Q 1 x then 1 else 2
noncomputable def defG (x : α) : Fin 3 :=
  if c.inQ x then c.qIdx x else if (0 : Fin 3) ∈ c.S x then 0 else 1

lemma mem_S {x : α} {j : Fin 3} : j ∈ c.S x ↔ c.G.Adj x (c.v j) := by
  simp [S]

lemma mem_U {h : β} {i : Fin 3} :
    i ∈ c.U h ↔ ∀ x h', c.Q i x → c.closedN h h' → (x, h') ∉ c.D := by
  simp [U]

lemma mem_M {h : β} {x : α} : x ∈ c.M h ↔ (x, h) ∈ c.D ∧ ¬ c.inQ x := by
  simp only [M, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl, ha⟩, rfl⟩; exact ⟨hab, ha⟩
  · rintro ⟨hx, hnq⟩; exact ⟨x, h, ⟨hx, rfl, hnq⟩, rfl⟩

lemma mem_F {h : β} {x : α} : x ∈ c.F h ↔ (x, h) ∈ c.D := by
  simp only [F, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩; exact hab
  · intro hx; exact ⟨x, h, ⟨hx, rfl⟩, rfl⟩

lemma mem_projSet {A : Finset β} {f : α × β → Fin 3} {m : Fin 3} {h : β} :
    h ∈ c.projSet A f m ↔
      (h ∈ A ∧ ∃ x, (x, h) ∈ c.D ∧ f (x, h) = m) ∨
      (h ∉ A ∧ ∃ x, c.Q m x ∧ (x, h) ∈ c.D) := by
  simp [projSet]

lemma P2_empty (x : α) : ¬ c.P 2 x := by
  rintro ⟨hnotI, hadj⟩
  have hx2 : x ≠ c.v 2 := fun h => hnotI ⟨2, h⟩
  rcases c.hv01_cov x hx2 with rfl | rfl | h0 | h1
  · exact hnotI ⟨0, rfl⟩
  · exact hnotI ⟨1, rfl⟩
  · have : (0 : Fin 3) = 2 := (hadj 0).mp h0; exact absurd this (by decide)
  · have : (1 : Fin 3) = 2 := (hadj 1).mp h1; exact absurd this (by decide)

lemma Q_disj {i j : Fin 3} {x : α} (hi : c.Q i x) (hj : c.Q j x) : i = j := by
  rcases hi with rfl | ⟨hni, hpi⟩ <;> rcases hj with h2 | ⟨hnj, hpj⟩
  · exact c.hv_inj h2
  · exact (hnj ⟨i, rfl⟩).elim
  · exact (hni ⟨j, h2⟩).elim
  · exact (hpj i).mp ((hpi i).mpr rfl)

lemma card_S_ge_two {x : α} (hx : ¬ c.inQ x) : 2 ≤ (c.S x).card := by
  have hnotI : ¬ c.inI x := fun ⟨i, hi⟩ => hx ⟨i, Or.inl hi⟩
  have hne : (c.S x).Nonempty := by
    rcases c.hv_dom x with hI | ⟨i, hi⟩
    · exact (hnotI hI).elim
    · exact ⟨i, c.mem_S.mpr hi⟩
  by_contra hlt
  have hc1 : (c.S x).card = 1 := by
    have := Finset.card_pos.mpr hne
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
  apply hx
  refine ⟨i, Or.inr ⟨hnotI, fun j => ?_⟩⟩
  have : j ∈ c.S x ↔ j = i := by rw [hi, Finset.mem_singleton]
  simpa [c.mem_S] using this

lemma P_nonempty_of_adj01 (hadj01 : c.G.Adj (c.v 0) (c.v 1)) :
    (∃ u, c.P 0 u) ∧ (∃ u, c.P 1 u) := by
  constructor
  · by_contra hno
    push Not at hno
    have hdom2 : c.G.IsDominating ({c.v 1, c.v 2} : Finset α) := by
      intro x
      by_cases hI : c.inI x
      · obtain ⟨i, rfl⟩ := hI
        rcases fin3_eq i with rfl | rfl | rfl
        · exact Or.inr ⟨c.v 1, by simp, hadj01⟩
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
      · rcases c.hv_dom x with hI' | ⟨i, hi⟩
        · exact (hI hI').elim
        · by_cases h1 : c.G.Adj x (c.v 1)
          · exact Or.inr ⟨c.v 1, by simp, h1⟩
          · by_cases h2 : c.G.Adj x (c.v 2)
            · exact Or.inr ⟨c.v 2, by simp, h2⟩
            · exfalso
              apply hno x
              refine ⟨hI, fun j => ?_⟩
              constructor
              · intro hj
                rcases fin3_eq j with rfl | rfl | rfl
                · rfl
                · exact (h1 hj).elim
                · exact (h2 hj).elim
              · rintro rfl
                rcases fin3_eq i with rfl | rfl | rfl
                · exact hi
                · exact (h1 hi).elim
                · exact (h2 hi).elim
    have := dominationNumber_le_of_isDominating c.G {c.v 1, c.v 2} hdom2
    have hcp : ({c.v 1, c.v 2} : Finset α).card ≤ 2 := Finset.card_le_two
    have := c.hG
    omega
  · by_contra hno
    push Not at hno
    have hdom2 : c.G.IsDominating ({c.v 0, c.v 2} : Finset α) := by
      intro x
      by_cases hI : c.inI x
      · obtain ⟨i, rfl⟩ := hI
        rcases fin3_eq i with rfl | rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr ⟨c.v 0, by simp, hadj01.symm⟩
        · exact Or.inl (by simp)
      · rcases c.hv_dom x with hI' | ⟨i, hi⟩
        · exact (hI hI').elim
        · by_cases h0 : c.G.Adj x (c.v 0)
          · exact Or.inr ⟨c.v 0, by simp, h0⟩
          · by_cases h2 : c.G.Adj x (c.v 2)
            · exact Or.inr ⟨c.v 2, by simp, h2⟩
            · exfalso
              apply hno x
              refine ⟨hI, fun j => ?_⟩
              constructor
              · intro hj
                rcases fin3_eq j with rfl | rfl | rfl
                · exact (h0 hj).elim
                · rfl
                · exact (h2 hj).elim
              · rintro rfl
                rcases fin3_eq i with rfl | rfl | rfl
                · exact (h0 hi).elim
                · exact hi
                · exact (h2 hi).elim
    have := dominationNumber_le_of_isDominating c.G {c.v 0, c.v 2} hdom2
    have hcp : ({c.v 0, c.v 2} : Finset α).card ≤ 2 := Finset.card_le_two
    have := c.hG
    omega

lemma Q_not_adj_v2 {x : α} (hx : c.inQ x) : ¬ c.G.Adj x (c.v 2) := by
  intro hadj
  obtain ⟨i, hi⟩ := hx
  rcases hi with rfl | ⟨hni, hp⟩
  · rcases fin3_eq i with rfl | rfl | rfl
    · exact c.hv02 hadj
    · exact c.hv12 hadj
    · exact c.G.ne_of_adj hadj rfl
  · have hi2 : (2 : Fin 3) = i := (hp 2).mp hadj
    subst hi2
    exact c.P2_empty x ⟨hni, hp⟩

lemma not_dom_two (x y : α) : ∃ z : α, z ≠ x ∧ z ≠ y ∧ ¬ c.G.Adj z x ∧ ¬ c.G.Adj z y := by
  by_contra h
  push Not at h
  have hdom2 : c.G.IsDominating ({x, y} : Finset α) := by
    intro z
    by_cases hzx : z = x
    · exact Or.inl (by simp [hzx])
    · by_cases hzy : z = y
      · exact Or.inl (by simp [hzy])
      · by_cases h1 : c.G.Adj z x
        · exact Or.inr ⟨x, by simp, h1⟩
        · exact Or.inr ⟨y, by simp, h z hzx hzy h1⟩
  have := dominationNumber_le_of_isDominating c.G {x, y} hdom2
  have hcp : ({x, y} : Finset α).card ≤ 2 := Finset.card_le_two
  have := c.hG
  omega

lemma hor_of_U {h : β} {i : Fin 3} {x : α} (hiU : i ∈ c.U h) (hQx : c.Q i x) :
    ∃ y, (y, h) ∈ c.D ∧ c.G.Adj x y := by
  rcases c.hD (x, h) with hmem | ⟨⟨y, h'⟩, hyD, hadj⟩
  · exact ((c.mem_U.mp hiU) x h hQx (Or.inl rfl) (Finset.mem_coe.mp hmem)).elim
  · rw [boxProd_adj] at hadj
    rcases hadj with ⟨hxy, rfl⟩ | ⟨hhh', rfl⟩
    · exact ⟨y, Finset.mem_coe.mp hyD, hxy⟩
    · exact ((c.mem_U.mp hiU) x h' hQx (Or.inr hhh') (Finset.mem_coe.mp hyD)).elim

lemma qIdx_eq {m : Fin 3} {x : α} (hQ : c.Q m x) : c.qIdx x = m := by
  rcases fin3_eq m with rfl | rfl | rfl
  · simp [qIdx, hQ]
  · have h0 : ¬ c.Q 0 x := fun h => absurd (c.Q_disj h hQ) (by decide)
    simp [qIdx, h0, hQ]
  · have h0 : ¬ c.Q 0 x := fun h => absurd (c.Q_disj h hQ) (by decide)
    have h1 : ¬ c.Q 1 x := fun h => absurd (c.Q_disj h hQ) (by decide)
    simp [qIdx, h0, h1]

lemma defG_Q {m : Fin 3} {x : α} (hQ : c.Q m x) : c.defG x = m := by
  have : c.inQ x := ⟨m, hQ⟩
  simp [defG, this, c.qIdx_eq hQ]

lemma defG_S {x : α} (hnq : ¬ c.inQ x) : c.defG x ∈ c.S x := by
  simp only [defG, hnq, ↓reduceIte]
  split_ifs with h0
  · exact h0
  · by_contra h1
    have hsub : c.S x ⊆ {2} := by
      intro m hm
      rw [Finset.mem_singleton]
      rcases fin3_eq m with rfl | rfl | rfl
      · exact (h0 hm).elim
      · exact (h1 hm).elim
      · rfl
    have hle1 := Finset.card_le_card hsub
    simp at hle1
    have hge2 := c.card_S_ge_two hnq
    omega

lemma good_empty : c.Good ∅ (fun _ => 0) := ⟨by simp, by simp, by simp⟩

lemma proj_not_U {A : Finset β} {f : α × β → Fin 3} (hGood : c.Good A f)
    {h : β} {m : Fin 3} (hm : m ∉ c.U h) :
    ∃ h', c.closedN h h' ∧ h' ∈ c.projSet A f m := by
  rw [c.mem_U] at hm
  push Not at hm
  rcases hm with ⟨x, h', hQx, hcl, hxD⟩
  refine ⟨h', hcl, c.mem_projSet.mpr ?_⟩
  by_cases hh' : h' ∈ A
  · exact Or.inl ⟨hh', hGood.1 h' hh' m ⟨x, hQx, hxD⟩⟩
  · exact Or.inr ⟨hh', x, hQx, hxD⟩

lemma good_extend_one {A : Finset β} {f : α × β → Fin 3} (hGood : c.Good A f)
    {h : β} (hnA : h ∉ A) (g : α → Fin 3)
    (hQk : c.QKeepAt (fun p => if p.2 = h then g p.1 else f p) h)
    (hRr : c.RRuleAt (fun p => if p.2 = h then g p.1 else f p) h)
    (hDomU : ∀ m ∈ c.U h, ∃ h', c.closedN h h' ∧
      h' ∈ c.projSet (insert h A) (fun p => if p.2 = h then g p.1 else f p) m) :
    c.Good (insert h A) (fun p => if p.2 = h then g p.1 else f p) := by
  let f' : α × β → Fin 3 := fun p => if p.2 = h then g p.1 else f p
  have hmono : ∀ m h1, h1 ∈ c.projSet A f m → h1 ∈ c.projSet (insert h A) f' m := by
    intro m h1 hh1
    rw [c.mem_projSet] at hh1 ⊢
    rcases hh1 with ⟨h1A, x, hxD, hfx⟩ | ⟨h1nA, x, hQx, hxD⟩
    · have hne : h1 ≠ h := fun heq => hnA (heq ▸ h1A)
      exact Or.inl ⟨Finset.mem_insert_of_mem h1A, x, hxD, by simp [f', hne, hfx]⟩
    · by_cases h1h : h1 = h
      · subst h1h
        exact Or.inl ⟨Finset.mem_insert_self _ _, hQk m ⟨x, hQx, hxD⟩⟩
      · exact Or.inr ⟨by simp [h1h, h1nA], x, hQx, hxD⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h1 hh1
    rcases Finset.mem_insert.mp hh1 with rfl | h1A
    · exact hQk
    · have hne : h1 ≠ h := fun heq => hnA (heq ▸ h1A)
      intro m hm
      obtain ⟨x, hxD, hfx⟩ := hGood.1 h1 h1A m hm
      exact ⟨x, hxD, by simp [hne, hfx]⟩
  · intro h1 hh1
    rcases Finset.mem_insert.mp hh1 with rfl | h1A
    · exact hRr
    · have hne : h1 ≠ h := fun heq => hnA (heq ▸ h1A)
      intro x hxD hnq
      obtain ⟨m, hmS, y, hyD, hfy⟩ := hGood.2.1 h1 h1A x hxD hnq
      exact ⟨m, hmS, y, hyD, by simp [hne, hfy]⟩
  · intro h1 hh1 m
    rcases Finset.mem_insert.mp hh1 with rfl | h1A
    · by_cases hmU : m ∈ c.U h1
      · exact hDomU m hmU
      · obtain ⟨h', hcl, hh'⟩ := c.proj_not_U hGood hmU
        exact ⟨h', hcl, hmono m h' hh'⟩
    · obtain ⟨h', hcl, hh'⟩ := hGood.2.2 h1 h1A m
      exact ⟨h', hcl, hmono m h' hh'⟩

lemma good_extend_two {A : Finset β} {f : α × β → Fin 3} (hGood : c.Good A f)
    {h1 h2 : β} (hn1 : h1 ∉ A) (hn2 : h2 ∉ A) (h12 : h1 ≠ h2) (g1 g2 : α → Fin 3)
    (hQk1 : c.QKeepAt (fun p => if p.2 = h1 then g1 p.1 else if p.2 = h2 then g2 p.1 else f p) h1)
    (hRr1 : c.RRuleAt (fun p => if p.2 = h1 then g1 p.1 else if p.2 = h2 then g2 p.1 else f p) h1)
    (hQk2 : c.QKeepAt (fun p => if p.2 = h1 then g1 p.1 else if p.2 = h2 then g2 p.1 else f p) h2)
    (hRr2 : c.RRuleAt (fun p => if p.2 = h1 then g1 p.1 else if p.2 = h2 then g2 p.1 else f p) h2)
    (hDom1 : ∀ m ∈ c.U h1, ∃ h', c.closedN h1 h' ∧
      h' ∈ c.projSet (insert h1 (insert h2 A))
        (fun p => if p.2 = h1 then g1 p.1 else if p.2 = h2 then g2 p.1 else f p) m)
    (hDom2 : ∀ m ∈ c.U h2, ∃ h', c.closedN h2 h' ∧
      h' ∈ c.projSet (insert h1 (insert h2 A))
        (fun p => if p.2 = h1 then g1 p.1 else if p.2 = h2 then g2 p.1 else f p) m) :
    c.Good (insert h1 (insert h2 A))
      (fun p => if p.2 = h1 then g1 p.1 else if p.2 = h2 then g2 p.1 else f p) := by
  let f' : α × β → Fin 3 := fun p => if p.2 = h1 then g1 p.1 else if p.2 = h2 then g2 p.1 else f p
  have hmono : ∀ m h0, h0 ∈ c.projSet A f m →
      h0 ∈ c.projSet (insert h1 (insert h2 A)) f' m := by
    intro m h0 hh0
    rw [c.mem_projSet] at hh0 ⊢
    rcases hh0 with ⟨h0A, x, hxD, hfx⟩ | ⟨h0nA, x, hQx, hxD⟩
    · have hne1 : h0 ≠ h1 := fun heq => hn1 (heq ▸ h0A)
      have hne2 : h0 ≠ h2 := fun heq => hn2 (heq ▸ h0A)
      exact Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h0A),
        x, hxD, by simp [f', hne1, hne2, hfx]⟩
    · by_cases heq1 : h0 = h1
      · subst heq1
        exact Or.inl ⟨Finset.mem_insert_self _ _, hQk1 m ⟨x, hQx, hxD⟩⟩
      · by_cases heq2 : h0 = h2
        · subst heq2
          exact Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hQk2 m ⟨x, hQx, hxD⟩⟩
        · exact Or.inr ⟨by simp [heq1, heq2, h0nA], x, hQx, hxD⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h0 hh0
    rcases Finset.mem_insert.mp hh0 with rfl | hh0'
    · exact hQk1
    · rcases Finset.mem_insert.mp hh0' with rfl | h0A
      · exact hQk2
      · have hne1 : h0 ≠ h1 := fun heq => hn1 (heq ▸ h0A)
        have hne2 : h0 ≠ h2 := fun heq => hn2 (heq ▸ h0A)
        intro m hm
        obtain ⟨x, hxD, hfx⟩ := hGood.1 h0 h0A m hm
        exact ⟨x, hxD, by simp [hne1, hne2, hfx]⟩
  · intro h0 hh0
    rcases Finset.mem_insert.mp hh0 with rfl | hh0'
    · exact hRr1
    · rcases Finset.mem_insert.mp hh0' with rfl | h0A
      · exact hRr2
      · have hne1 : h0 ≠ h1 := fun heq => hn1 (heq ▸ h0A)
        have hne2 : h0 ≠ h2 := fun heq => hn2 (heq ▸ h0A)
        intro x hxD hnq
        obtain ⟨m, hmS, y, hyD, hfy⟩ := hGood.2.1 h0 h0A x hxD hnq
        exact ⟨m, hmS, y, hyD, by simp [hne1, hne2, hfy]⟩
  · intro h0 hh0 m
    rcases Finset.mem_insert.mp hh0 with rfl | hh0'
    · by_cases hmU : m ∈ c.U h0
      · exact hDom1 m hmU
      · obtain ⟨h', hcl, hh'⟩ := c.proj_not_U hGood hmU
        exact ⟨h', hcl, hmono m h' hh'⟩
    · rcases Finset.mem_insert.mp hh0' with rfl | h0A
      · by_cases hmU : m ∈ c.U h0
        · exact hDom2 m hmU
        · obtain ⟨h', hcl, hh'⟩ := c.proj_not_U hGood hmU
          exact ⟨h', hcl, hmono m h' hh'⟩
      · obtain ⟨h', hcl, hh'⟩ := hGood.2.2 h0 h0A m
        exact ⟨h', hcl, hmono m h' hh'⟩

def IsMaxGood (A : Finset β) (f : α × β → Fin 3) : Prop :=
  c.Good A f ∧ ∀ A' : Finset β, ∀ f' : α × β → Fin 3, c.Good A' f' → A'.card ≤ A.card

lemma exists_maxGood : ∃ A f, c.IsMaxGood A f := by
  let goodSets : Finset (Finset β) :=
    Finset.univ.powerset.filter fun A => ∃ f, c.Good A f
  have hne : goodSets.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      fun _ => 0, c.good_empty⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image goodSets Finset.card hne
  obtain ⟨f, hGood⟩ := (Finset.mem_filter.mp hA_mem).2
  refine ⟨A, f, hGood, fun A' f' hG' => ?_⟩
  exact hA_max A' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), f', hG'⟩)

lemma no_ext1 {A : Finset β} {f : α × β → Fin 3} (hMax : c.IsMaxGood A f)
    {h : β} (hnA : h ∉ A) (g : α → Fin 3)
    (hQk : c.QKeepAt (fun p => if p.2 = h then g p.1 else f p) h)
    (hRr : c.RRuleAt (fun p => if p.2 = h then g p.1 else f p) h)
    (hDomU : ∀ m ∈ c.U h, ∃ h', c.closedN h h' ∧
      h' ∈ c.projSet (insert h A) (fun p => if p.2 = h then g p.1 else f p) m) : False := by
  have hle := hMax.2 (insert h A) _ (c.good_extend_one hMax.1 hnA g hQk hRr hDomU)
  rw [Finset.card_insert_of_notMem hnA] at hle
  omega

lemma no_ext2 {A : Finset β} {f : α × β → Fin 3} (hMax : c.IsMaxGood A f)
    {h1 h2 : β} (hn1 : h1 ∉ A) (hn2 : h2 ∉ A) (h12 : h1 ≠ h2) (g1 g2 : α → Fin 3)
    (hQk1 : c.QKeepAt (fun p => if p.2 = h1 then g1 p.1 else if p.2 = h2 then g2 p.1 else f p) h1)
    (hRr1 : c.RRuleAt (fun p => if p.2 = h1 then g1 p.1 else if p.2 = h2 then g2 p.1 else f p) h1)
    (hQk2 : c.QKeepAt (fun p => if p.2 = h1 then g1 p.1 else if p.2 = h2 then g2 p.1 else f p) h2)
    (hRr2 : c.RRuleAt (fun p => if p.2 = h1 then g1 p.1 else if p.2 = h2 then g2 p.1 else f p) h2)
    (hDom1 : ∀ m ∈ c.U h1, ∃ h', c.closedN h1 h' ∧
      h' ∈ c.projSet (insert h1 (insert h2 A))
        (fun p => if p.2 = h1 then g1 p.1 else if p.2 = h2 then g2 p.1 else f p) m)
    (hDom2 : ∀ m ∈ c.U h2, ∃ h', c.closedN h2 h' ∧
      h' ∈ c.projSet (insert h1 (insert h2 A))
        (fun p => if p.2 = h1 then g1 p.1 else if p.2 = h2 then g2 p.1 else f p) m) : False := by
  have hle := hMax.2 _ _ (c.good_extend_two hMax.1 hn1 hn2 h12 g1 g2 hQk1 hRr1 hQk2 hRr2 hDom1 hDom2)
  have h1n : h1 ∉ insert h2 A := by simp [h12, hn1]
  rw [Finset.card_insert_of_notMem h1n, Finset.card_insert_of_notMem hn2] at hle
  omega

lemma U_pos {A : Finset β} {f : α × β → Fin 3} (hMax : c.IsMaxGood A f)
    {h : β} (hnA : h ∉ A) : 1 ≤ (c.U h).card := by
  by_contra h0
  have hUe : c.U h = ∅ := Finset.card_eq_zero.mp (by omega)
  refine c.no_ext1 hMax hnA c.defG ?_ ?_ ?_
  · intro m ⟨x, hQx, hxD⟩
    exact ⟨x, hxD, by simp [c.defG_Q hQx]⟩
  · intro x hxD hnq
    exact ⟨c.defG x, c.defG_S hnq, x, hxD, by simp⟩
  · intro m hm; simp [hUe] at hm

lemma M_pos {A : Finset β} {f : α × β → Fin 3} (hMax : c.IsMaxGood A f)
    {h : β} (hnA : h ∉ A) : 1 ≤ (c.M h).card := by
  by_contra hM0
  have hMe : ∀ x, (x, h) ∈ c.D → c.inQ x := by
    intro x hxD
    by_contra hnq
    have := Finset.card_pos.mpr ⟨x, c.mem_M.mpr ⟨hxD, hnq⟩⟩
    omega
  have h2nU : (2 : Fin 3) ∉ c.U h := by
    intro h2U
    obtain ⟨y, hyD, hadj⟩ := c.hor_of_U h2U (Or.inl rfl)
    exact c.Q_not_adj_v2 (hMe y hyD) hadj.symm
  have hnot01 : ¬ ((0 : Fin 3) ∈ c.U h ∧ (1 : Fin 3) ∈ c.U h) := by
    rintro ⟨h0U, h1U⟩
    obtain ⟨y, hyD, hadj⟩ := c.hor_of_U h0U (Or.inl rfl)
    obtain ⟨i, hQi⟩ := hMe y hyD
    rcases fin3_eq i with rfl | rfl | rfl
    · exact (c.mem_U.mp h0U) y h hQi (Or.inl rfl) hyD
    · exact (c.mem_U.mp h1U) y h hQi (Or.inl rfl) hyD
    · rcases hQi with rfl | hP2
      · exact c.hv02 hadj
      · exact c.P2_empty y hP2
  have hcase10 : ∀ (i j : Fin 3), (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) →
      i ∈ c.U h → j ∉ c.U h → False := by
    intro i j hij hiU hjU
    obtain ⟨y, hyD, hadj⟩ := c.hor_of_U hiU (Or.inl rfl)
    obtain ⟨r, hQr⟩ := hMe y hyD
    have hrj : r = j := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases fin3_eq r with rfl | rfl | rfl
        · exact ((c.mem_U.mp hiU) y h hQr (Or.inl rfl) hyD).elim
        · rfl
        · rcases hQr with rfl | hP2
          · exact (c.hv02 hadj).elim
          · exact (c.P2_empty y hP2).elim
      · rcases fin3_eq r with rfl | rfl | rfl
        · rfl
        · exact ((c.mem_U.mp hiU) y h hQr (Or.inl rfl) hyD).elim
        · rcases hQr with rfl | hP2
          · exact (c.hv12 hadj).elim
          · exact (c.P2_empty y hP2).elim
    subst hrj
    have hy_eq : y = c.v r := by
      rcases hQr with rfl | ⟨_, hp⟩
      · rfl
      · have : i = r := (hp i).mp hadj.symm
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd this (by decide)
    subst hy_eq
    have hadj01 : c.G.Adj (c.v 0) (c.v 1) := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    have hPi_ne : ∃ u, c.P i u := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (c.P_nonempty_of_adj01 hadj01).1
      · exact (c.P_nonempty_of_adj01 hadj01).2
    obtain ⟨u, huP⟩ := hPi_ne
    obtain ⟨w, hwD, huw⟩ := c.hor_of_U hiU (Or.inr huP)
    obtain ⟨s, hQs⟩ := hMe w hwD
    have hwPr : c.P r w := by
      rcases hQs with rfl | hPs
      · have hsi : s = i := (huP.2 s).mp huw
        subst hsi
        exact ((c.mem_U.mp hiU) (c.v s) h (Or.inl rfl) (Or.inl rfl) hwD).elim
      · have hsr : s = r := by
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases fin3_eq s with rfl | rfl | rfl
            · exact ((c.mem_U.mp hiU) w h (Or.inr hPs) (Or.inl rfl) hwD).elim
            · rfl
            · exact (c.P2_empty w hPs).elim
          · rcases fin3_eq s with rfl | rfl | rfl
            · rfl
            · exact ((c.mem_U.mp hiU) w h (Or.inr hPs) (Or.inl rfl) hwD).elim
            · exact (c.P2_empty w hPs).elim
        exact hsr ▸ hPs
    have hw_ne : w ≠ c.v r := fun heq => hwPr.1 ⟨r, heq⟩
    let g : α → Fin 3 := fun x => if x = w then i else c.defG x
    refine c.no_ext1 hMax hnA g ?_ ?_ ?_
    · intro m ⟨x, hQx, hxD⟩
      by_cases hmr : m = r
      · subst hmr
        exact ⟨c.v m, hyD, by simp [g, hw_ne.symm, c.defG_Q (Or.inl rfl : c.Q m (c.v m))]⟩
      · have hxw : x ≠ w := by
          rintro rfl
          exact hmr (c.Q_disj hQx (Or.inr hwPr))
        exact ⟨x, hxD, by simp [g, hxw, c.defG_Q hQx]⟩
    · intro x hxD hnq
      exact (hnq (hMe x hxD)).elim
    · intro m hmU
      have hmi : m = i := by
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases fin3_eq m with rfl | rfl | rfl
          · rfl
          · exact (hjU hmU).elim
          · exact (h2nU hmU).elim
        · rcases fin3_eq m with rfl | rfl | rfl
          · exact (hjU hmU).elim
          · rfl
          · exact (h2nU hmU).elim
      subst hmi
      exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, w, hwD, by simp [g]⟩)⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (c.U_pos hMax hnA)
  rcases fin3_eq i with rfl | rfl | rfl
  · exact hcase10 0 1 (Or.inl ⟨rfl, rfl⟩) hi (fun h1 => hnot01 ⟨hi, h1⟩)
  · exact hcase10 1 0 (Or.inr ⟨rfl, rfl⟩) hi (fun h0 => hnot01 ⟨h0, hi⟩)
  · exact h2nU hi

lemma U_ge_two {A : Finset β} {f : α × β → Fin 3} (hMax : c.IsMaxGood A f)
    {h : β} (hnA : h ∉ A) : 2 ≤ (c.U h).card := by
  have h1 := c.U_pos hMax hnA
  by_contra hlt
  have hU1 : (c.U h).card = 1 := by omega
  obtain ⟨i, hiEq⟩ := Finset.card_eq_one.mp hU1
  have hiU : i ∈ c.U h := by rw [hiEq]; exact Finset.mem_singleton_self i
  by_cases hex : ∃ x ∈ c.M h, i ∈ c.S x
  · obtain ⟨x, hxM, hiS⟩ := hex
    obtain ⟨hxD, hnqx⟩ := c.mem_M.mp hxM
    let g : α → Fin 3 := fun z => if z = x then i else c.defG z
    refine c.no_ext1 hMax hnA g ?_ ?_ ?_
    · intro m ⟨z, hQz, hzD⟩
      have hzx : z ≠ x := fun heq => hnqx (heq ▸ ⟨m, hQz⟩)
      exact ⟨z, hzD, by simp [g, hzx, c.defG_Q hQz]⟩
    · intro z hzD hnqz
      by_cases hzx : z = x
      · subst hzx; exact ⟨i, hiS, z, hzD, by simp [g]⟩
      · exact ⟨c.defG z, c.defG_S hnqz, z, hzD, by simp [g, hzx]⟩
    · intro m hmU
      rw [hiEq, Finset.mem_singleton] at hmU
      subst hmU
      exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, x, hxD, by simp [g]⟩)⟩
  · push Not at hex
    obtain ⟨y, hyD, hadj⟩ := c.hor_of_U hiU (Or.inl rfl)
    have hyQ : c.inQ y := by
      by_contra hnq
      exact hex y (c.mem_M.mpr ⟨hyD, hnq⟩) (c.mem_S.mpr hadj.symm)
    obtain ⟨j, hQj⟩ := hyQ
    have hji : j ≠ i := fun heq => by
      subst heq; exact (c.mem_U.mp hiU) y h hQj (Or.inl rfl) hyD
    have hy_eq : y = c.v j := by
      rcases hQj with rfl | ⟨_, hp⟩
      · rfl
      · exact (hji ((hp i).mp hadj.symm).symm).elim
    subst hy_eq
    have h2ne : i ≠ 2 ∧ j ≠ 2 := by
      constructor
      · rintro rfl; exact c.Q_not_adj_v2 ⟨j, Or.inl rfl⟩ hadj.symm
      · rintro rfl; exact c.Q_not_adj_v2 ⟨i, Or.inl rfl⟩ hadj
    obtain ⟨x0, hx0M⟩ := Finset.card_pos.mp (c.M_pos hMax hnA)
    obtain ⟨hx0D, hnqx0⟩ := c.mem_M.mp hx0M
    let g : α → Fin 3 := fun z => if z = x0 then i else c.defG z
    refine c.no_ext1 hMax hnA g ?_ ?_ ?_
    · intro m ⟨z, hQz, hzD⟩
      have hzx : z ≠ x0 := fun heq => hnqx0 (heq ▸ ⟨m, hQz⟩)
      exact ⟨z, hzD, by simp [g, hzx, c.defG_Q hQz]⟩
    · intro z hzD hnqz
      have hniS : i ∉ c.S z := hex z (c.mem_M.mpr ⟨hzD, hnqz⟩)
      have hjS : j ∈ c.S z := by
        by_contra hnjS
        have hsub : c.S z ⊆ {2} := by
          intro m hm
          rw [Finset.mem_singleton]
          rcases fin3_eq i with rfl | rfl | rfl <;>
          rcases fin3_eq j with rfl | rfl | rfl <;>
          rcases fin3_eq m with rfl | rfl | rfl <;> simp_all
        have hle1 := Finset.card_le_card hsub
        simp at hle1
        have hge2 := c.card_S_ge_two hnqz
        omega
      have hvj_ne : c.v j ≠ x0 := fun heq => hnqx0 (heq ▸ ⟨j, Or.inl rfl⟩)
      exact ⟨j, hjS, c.v j, hyD, by simp [g, hvj_ne, c.defG_Q (Or.inl rfl : c.Q j (c.v j))]⟩
    · intro m hmU
      rw [hiEq, Finset.mem_singleton] at hmU
      subst hmU
      exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, x0, hx0D, by simp [g]⟩)⟩

lemma U_card_le_three (h : β) : (c.U h).card ≤ 3 := by
  calc (c.U h).card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
  _ = 3 := by simp

lemma U_eq_two_split {h : β} (hU2 : (c.U h).card = 2) :
    ∃ k i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ k ∉ c.U h ∧ c.U h = {i, j} := by
  have hcomp : (Finset.univ \ c.U h).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp [hU2]
  obtain ⟨k, hkEq⟩ := Finset.card_eq_one.mp hcomp
  have hk_mem : k ∈ Finset.univ \ c.U h := by simp [hkEq]
  have hknU : k ∉ c.U h := (Finset.mem_sdiff.mp hk_mem).2
  obtain ⟨i, j, hij, hik, hjk⟩ := fin3_other_two k
  have hUeq : c.U h = {i, j} := by
    have hsub : c.U h ⊆ {i, j} := by
      intro m hm
      rcases fin3_exhaust hij hik hjk m with rfl | rfl | rfl
      · simp
      · simp
      · exact (hknU hm).elim
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij]; omega)
  exact ⟨k, i, j, hij, hik, hjk, hknU, hUeq⟩

lemma not_2_ge2 {A : Finset β} {f : α × β → Fin 3} (hMax : c.IsMaxGood A f)
    {h : β} (hnA : h ∉ A) (hU2 : (c.U h).card = 2) : (c.M h).card = 1 := by
  have hM1 := c.M_pos hMax hnA
  by_contra hne1
  have hM2 : 2 ≤ (c.M h).card := by omega
  obtain ⟨k, i, j, hij, hik, hjk, hknU, hUeq⟩ := c.U_eq_two_split hU2
  have hiU : i ∈ c.U h := by rw [hUeq]; simp
  have hjU : j ∈ c.U h := by rw [hUeq]; simp
  have hpair_ext : ∀ x y : α, x ∈ c.M h → y ∈ c.M h → x ≠ y →
      (i ∈ c.S x ∨ (c.v k, h) ∈ c.D ∧ k ∈ c.S x) →
      (j ∈ c.S y ∨ (c.v k, h) ∈ c.D ∧ k ∈ c.S y) → False := by
    intro x y hxM hyM hxy hxok hyok
    obtain ⟨hxD, hnqx⟩ := c.mem_M.mp hxM
    obtain ⟨hyD, hnqy⟩ := c.mem_M.mp hyM
    let g : α → Fin 3 := fun z => if z = x then i else if z = y then j else c.defG z
    refine c.no_ext1 hMax hnA g ?_ ?_ ?_
    · intro m ⟨z, hQz, hzD⟩
      have hzx : z ≠ x := fun heq => hnqx (heq ▸ ⟨m, hQz⟩)
      have hzy : z ≠ y := fun heq => hnqy (heq ▸ ⟨m, hQz⟩)
      exact ⟨z, hzD, by simp [g, hzx, hzy, c.defG_Q hQz]⟩
    · intro z hzD hnqz
      by_cases hzx : z = x
      · subst hzx
        rcases hxok with hiS | ⟨hvkD, hkS⟩
        · exact ⟨i, hiS, z, hzD, by simp [g]⟩
        · have hvkx : c.v k ≠ z := fun heq => hnqx (heq ▸ ⟨k, Or.inl rfl⟩)
          have hvky : c.v k ≠ y := fun heq => hnqy (heq ▸ ⟨k, Or.inl rfl⟩)
          exact ⟨k, hkS, c.v k, hvkD, by simp [g, hvkx, hvky, c.defG_Q (Or.inl rfl : c.Q k (c.v k))]⟩
      · by_cases hzy : z = y
        · subst hzy
          rcases hyok with hjS | ⟨hvkD, hkS⟩
          · exact ⟨j, hjS, z, hzD, by simp [g, hxy.symm]⟩
          · have hvkx : c.v k ≠ x := fun heq => hnqx (heq ▸ ⟨k, Or.inl rfl⟩)
            have hvky : c.v k ≠ z := fun heq => hnqy (heq ▸ ⟨k, Or.inl rfl⟩)
            exact ⟨k, hkS, c.v k, hvkD, by simp [g, hvkx, hvky, c.defG_Q (Or.inl rfl : c.Q k (c.v k))]⟩
        · exact ⟨c.defG z, c.defG_S hnqz, z, hzD, by simp [g, hzx, hzy]⟩
    · intro m hmU
      rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hmU
      rcases hmU with rfl | rfl
      · exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, x, hxD, by simp [g]⟩)⟩
      · exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, y, hyD, by simp [g, hxy.symm]⟩)⟩
  by_cases hvkD : (c.v k, h) ∈ c.D
  · obtain ⟨x, hxM, y, hyM, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (c.M h).card)
    have hok : ∀ z ∈ c.M h, ∀ m ∈ ({i, j} : Finset (Fin 3)),
        m ∈ c.S z ∨ (c.v k, h) ∈ c.D ∧ k ∈ c.S z := by
      intro z hzM m hm
      by_cases hkS : k ∈ c.S z
      · exact Or.inr ⟨hvkD, hkS⟩
      · left
        have hsub : c.S z ⊆ {i, j} := by
          intro r hr
          rcases fin3_exhaust hij hik hjk r with rfl | rfl | rfl
          · simp
          · simp
          · exact (hkS hr).elim
        have heq : c.S z = {i, j} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij]; exact c.card_S_ge_two (c.mem_M.mp hzM).2)
        rw [heq]; exact hm
    exact hpair_ext x y hxM hyM hxy (hok x hxM i (by simp)) (hok y hyM j (by simp))
  · have hdom_v : ∀ m ∈ ({i, j} : Finset (Fin 3)), ∃ x ∈ c.M h, m ∈ c.S x := by
      intro m hm
      have hmU : m ∈ c.U h := by rw [hUeq]; exact hm
      obtain ⟨x, hxD, hadj⟩ := c.hor_of_U hmU (Or.inl rfl)
      have hnqx : ¬ c.inQ x := by
        rintro ⟨r, hQr⟩
        rcases fin3_exhaust hij hik hjk r with rfl | rfl | rfl
        · exact (c.mem_U.mp hiU) x h hQr (Or.inl rfl) hxD
        · exact (c.mem_U.mp hjU) x h hQr (Or.inl rfl) hxD
        · rcases hQr with rfl | ⟨_, hp⟩
          · exact hvkD hxD
          · exact hknU ((hp m).mp hadj.symm ▸ hmU)
      exact ⟨x, c.mem_M.mpr ⟨hxD, hnqx⟩, c.mem_S.mpr hadj.symm⟩
    obtain ⟨x, hxM, hiSx⟩ := hdom_v i (by simp)
    obtain ⟨y, hyM, hjSy⟩ := hdom_v j (by simp)
    by_cases hxy : x = y
    · subst hxy
      have hne_other : (c.M h \ {x}).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxM)]
        simp; omega
      obtain ⟨z, hz⟩ := hne_other
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hz
      obtain ⟨hzM, hzx⟩ := hz
      have hSz_ij : i ∈ c.S z ∨ j ∈ c.S z := by
        by_contra hnot
        push Not at hnot
        have hsub : c.S z ⊆ {k} := by
          intro r hr
          rw [Finset.mem_singleton]
          rcases fin3_exhaust hij hik hjk r with rfl | rfl | rfl
          · exact (hnot.1 hr).elim
          · exact (hnot.2 hr).elim
          · rfl
        have hle1 := Finset.card_le_card hsub
        simp at hle1
        have hge2 := c.card_S_ge_two (c.mem_M.mp hzM).2
        omega
      rcases hSz_ij with hiSz | hjSz
      · exact hpair_ext z x hzM hxM hzx (Or.inl hiSz) (Or.inl hjSy)
      · exact hpair_ext x z hxM hzM (Ne.symm hzx) (Or.inl hiSx) (Or.inl hjSz)
    · exact hpair_ext x y hxM hyM hxy (Or.inl hiSx) (Or.inl hjSy)

lemma not_3_ge3 {A : Finset β} {f : α × β → Fin 3} (hMax : c.IsMaxGood A f)
    {h : β} (hnA : h ∉ A) (hU3 : (c.U h).card = 3) : (c.M h).card ≤ 2 := by
  by_contra hge3
  have hM3 : 3 ≤ (c.M h).card := by omega
  have hUall : ∀ m : Fin 3, m ∈ c.U h := by
    have hUeq : c.U h = Finset.univ := Finset.eq_univ_of_card (c.U h) (by simp [hU3])
    intro m; rw [hUeq]; exact Finset.mem_univ m
  have hQempty : ∀ x, (x, h) ∈ c.D → ¬ c.inQ x := fun x hxD ⟨m, hQm⟩ =>
    (c.mem_U.mp (hUall m)) x h hQm (Or.inl rfl) hxD
  have hdom_all : ∀ m : Fin 3, ∃ x ∈ c.M h, m ∈ c.S x := by
    intro m
    obtain ⟨x, hxD, hadj⟩ := c.hor_of_U (hUall m) (Or.inl rfl)
    exact ⟨x, c.mem_M.mpr ⟨hxD, hQempty x hxD⟩, c.mem_S.mpr hadj.symm⟩
  obtain ⟨x0, hx0M, h0S⟩ := hdom_all 0
  let M' := c.M h \ {x0}
  have hM'2 : 2 ≤ M'.card := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx0M)]
    simp; omega
  have hM'_cov : ∀ y ∈ M', (1 : Fin 3) ∈ c.S y ∨ (2 : Fin 3) ∈ c.S y := by
    intro y hy
    have hyM : y ∈ c.M h := (Finset.mem_sdiff.mp hy).1
    by_contra hnot
    push Not at hnot
    have hsub : c.S y ⊆ {0} := by
      intro r hr
      rw [Finset.mem_singleton]
      rcases fin3_eq r with rfl | rfl | rfl
      · rfl
      · exact (hnot.1 hr).elim
      · exact (hnot.2 hr).elim
    have hle1 := Finset.card_le_card hsub
    simp at hle1
    have hge2 := c.card_S_ge_two (c.mem_M.mp hyM).2
    omega
  have hex_match : ∃ y0 y1 y2 : α, y0 ∈ c.M h ∧ y1 ∈ c.M h ∧ y2 ∈ c.M h ∧
      y0 ≠ y1 ∧ y0 ≠ y2 ∧ y1 ≠ y2 ∧
      (0 : Fin 3) ∈ c.S y0 ∧ (1 : Fin 3) ∈ c.S y1 ∧ (2 : Fin 3) ∈ c.S y2 := by
    let A1 := M'.filter fun y => (1 : Fin 3) ∈ c.S y
    let A2 := M'.filter fun y => (2 : Fin 3) ∈ c.S y
    by_cases hA1 : A1.Nonempty
    · by_cases hA2 : A2.Nonempty
      · by_cases hsame : ∃ y1 ∈ A1, ∃ y2 ∈ A2, y1 ≠ y2
        · obtain ⟨y1, hy1, y2, hy2, h12⟩ := hsame
          rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton] at hy1 hy2
          exact ⟨x0, y1, y2, hx0M, hy1.1.1, hy2.1.1,
            Ne.symm hy1.1.2, Ne.symm hy2.1.2, h12, h0S, hy1.2, hy2.2⟩
        · push Not at hsame
          obtain ⟨y1, hy1⟩ := hA1
          obtain ⟨y2, hy2⟩ := hA2
          have heq : y1 = y2 := hsame y1 hy1 y2 hy2
          subst heq
          have hM'sub : M' ⊆ {y1} := by
            intro z hz
            rw [Finset.mem_singleton]
            rcases hM'_cov z hz with h1 | h2
            · exact hsame z (Finset.mem_filter.mpr ⟨hz, h1⟩) y1 hy2
            · exact (hsame y1 hy1 z (Finset.mem_filter.mpr ⟨hz, h2⟩)).symm
          have := Finset.card_le_card hM'sub
          simp at this
          omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hA2
        obtain ⟨z, hzM, h2Sz⟩ := hdom_all 2
        have hzx0 : z = x0 := by
          by_contra hne
          have : z ∈ A2 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzM, by simp [hne]⟩, h2Sz⟩
          simp [hA2] at this
        subst hzx0
        obtain ⟨y0, hy0, y1, hy1, h01⟩ := Finset.one_lt_card.mp (by omega : 1 < M'.card)
        have hno2 : ∀ y ∈ M', (2 : Fin 3) ∉ c.S y := fun y hy h2 => by
          have : y ∈ A2 := Finset.mem_filter.mpr ⟨hy, h2⟩
          simp [hA2] at this
        have h01S : ∀ y ∈ M', (0 : Fin 3) ∈ c.S y ∧ (1 : Fin 3) ∈ c.S y := by
          intro y hy
          have hyM : y ∈ c.M h := (Finset.mem_sdiff.mp hy).1
          have h2n := hno2 y hy
          have hsub : c.S y ⊆ {0, 1} := by
            intro r hr
            rcases fin3_eq r with rfl | rfl | rfl
            · simp
            · simp
            · exact (h2n hr).elim
          have hc := c.card_S_ge_two (c.mem_M.mp hyM).2
          have heq : c.S y = {0, 1} := Finset.eq_of_subset_of_card_le hsub (by simp; omega)
          rw [heq]; simp
        have hy0' := hy0
        have hy1' := hy1
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hy0 hy1
        exact ⟨y0, y1, z, hy0.1, hy1.1, hx0M, h01, hy0.2, hy1.2,
          (h01S y0 hy0').1, (h01S y1 hy1').2, h2Sz⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hA1
      obtain ⟨z, hzM, h1Sz⟩ := hdom_all 1
      have hzx0 : z = x0 := by
        by_contra hne
        have : z ∈ A1 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzM, by simp [hne]⟩, h1Sz⟩
        simp [hA1] at this
      subst hzx0
      obtain ⟨y0, hy0, y2, hy2, h02⟩ := Finset.one_lt_card.mp (by omega : 1 < M'.card)
      have hno1 : ∀ y ∈ M', (1 : Fin 3) ∉ c.S y := fun y hy h1 => by
        have : y ∈ A1 := Finset.mem_filter.mpr ⟨hy, h1⟩
        simp [hA1] at this
      have h02S : ∀ y ∈ M', (0 : Fin 3) ∈ c.S y ∧ (2 : Fin 3) ∈ c.S y := by
        intro y hy
        have hyM : y ∈ c.M h := (Finset.mem_sdiff.mp hy).1
        have h1n := hno1 y hy
        have hsub : c.S y ⊆ {0, 2} := by
          intro r hr
          rcases fin3_eq r with rfl | rfl | rfl
          · simp
          · exact (h1n hr).elim
          · simp
        have hc := c.card_S_ge_two (c.mem_M.mp hyM).2
        have heq : c.S y = {0, 2} := Finset.eq_of_subset_of_card_le hsub (by simp; omega)
        rw [heq]; simp
      have hy0' := hy0
      have hy2' := hy2
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hy0 hy2
      exact ⟨y0, z, y2, hy0.1, hx0M, hy2.1, hy0.2, h02, Ne.symm hy2.2,
        (h02S y0 hy0').1, h1Sz, (h02S y2 hy2').2⟩
  obtain ⟨y0, y1, y2, hy0M, hy1M, hy2M, h01, h02, h12, hS0, hS1, hS2⟩ := hex_match
  let g : α → Fin 3 := fun z =>
    if z = y0 then 0 else if z = y1 then 1 else if z = y2 then 2 else c.defG z
  refine c.no_ext1 hMax hnA g ?_ ?_ ?_
  · intro m ⟨z, hQz, hzD⟩; exact (hQempty z hzD ⟨m, hQz⟩).elim
  · intro z hzD hnqz
    by_cases h0 : z = y0
    · subst h0; exact ⟨0, hS0, z, hzD, by simp [g]⟩
    · by_cases h1 : z = y1
      · subst h1; exact ⟨1, hS1, z, hzD, by simp [g, h0]⟩
      · by_cases h2 : z = y2
        · subst h2; exact ⟨2, hS2, z, hzD, by simp [g, h0, h1]⟩
        · exact ⟨c.defG z, c.defG_S hnqz, z, hzD, by simp [g, h0, h1, h2]⟩
  · intro m _
    rcases fin3_eq m with rfl | rfl | rfl
    · exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, y0, (c.mem_M.mp hy0M).1, by simp [g]⟩)⟩
    · exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, y1, (c.mem_M.mp hy1M).1, by simp [g, h01.symm]⟩)⟩
    · exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, y2, (c.mem_M.mp hy2M).1, by simp [g, h02.symm, h12.symm]⟩)⟩

lemma not_2_Fge3 {A : Finset β} {f : α × β → Fin 3} (hMax : c.IsMaxGood A f)
    {h : β} (hnA : h ∉ A) (hU2 : (c.U h).card = 2) : (c.F h).card ≤ 2 := by
  by_contra hge3
  have hF3 : 3 ≤ (c.F h).card := by omega
  have hM1 : (c.M h).card = 1 := c.not_2_ge2 hMax hnA hU2
  obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp hM1
  have hxM : x ∈ c.M h := by rw [hxEq]; exact Finset.mem_singleton_self x
  obtain ⟨hxD, hnqx⟩ := c.mem_M.mp hxM
  obtain ⟨k, i, j, hij, hik, hjk, hknU, hUeq⟩ := c.U_eq_two_split hU2
  have hiU : i ∈ c.U h := by rw [hUeq]; simp
  have hjU : j ∈ c.U h := by rw [hUeq]; simp
  let QkF := c.F h \ {x}
  have hQkF2 : 2 ≤ QkF.card := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (c.mem_F.mpr hxD))]
    simp; omega
  obtain ⟨q1, hq1, q2, hq2, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < QkF.card)
  have hQk_all : ∀ q ∈ QkF, c.Q k q ∧ (q, h) ∈ c.D := by
    intro q hq
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hq
    have hqD : (q, h) ∈ c.D := c.mem_F.mp hq.1
    have hqQ : c.inQ q := by
      by_contra hnq
      have : q ∈ c.M h := c.mem_M.mpr ⟨hqD, hnq⟩
      rw [hxEq, Finset.mem_singleton] at this
      exact hq.2 this
    obtain ⟨r, hQr⟩ := hqQ
    rcases fin3_exhaust hij hik hjk r with rfl | rfl | rfl
    · exact ((c.mem_U.mp hiU) q h hQr (Or.inl rfl) hqD).elim
    · exact ((c.mem_U.mp hjU) q h hQr (Or.inl rfl) hqD).elim
    · exact ⟨hQr, hqD⟩
  obtain ⟨hQq1, hq1D⟩ := hQk_all q1 hq1
  obtain ⟨hQq2, hq2D⟩ := hQk_all q2 hq2
  have hq1x : q1 ≠ x := (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hq1).2)
  have hq2x : q2 ≠ x := (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hq2).2)
  let g : α → Fin 3 := fun z => if z = q2 then i else if z = x then j else c.defG z
  refine c.no_ext1 hMax hnA g ?_ ?_ ?_
  · intro m ⟨z, hQz, hzD⟩
    rcases fin3_exhaust hij hik hjk m with rfl | rfl | rfl
    · exact ((c.mem_U.mp hiU) z h hQz (Or.inl rfl) hzD).elim
    · exact ((c.mem_U.mp hjU) z h hQz (Or.inl rfl) hzD).elim
    · exact ⟨q1, hq1D, by simp [g, hq12, hq1x, c.defG_Q hQq1]⟩
  · intro z hzD hnqz
    have hzx : z = x := by
      have : z ∈ c.M h := c.mem_M.mpr ⟨hzD, hnqz⟩
      rwa [hxEq, Finset.mem_singleton] at this
    subst hzx
    obtain ⟨m, hmS⟩ := Finset.card_pos.mp (by have := c.card_S_ge_two hnqz; omega : 0 < (c.S z).card)
    rcases fin3_exhaust hij hik hjk m with rfl | rfl | rfl
    · exact ⟨m, hmS, q2, hq2D, by simp [g]⟩
    · exact ⟨m, hmS, z, hzD, by simp [g, hq2x.symm]⟩
    · exact ⟨m, hmS, q1, hq1D, by simp [g, hq12, hq1x, c.defG_Q hQq1]⟩
  · intro m hmU
    rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hmU
    rcases hmU with rfl | rfl
    · exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, q2, hq2D, by simp [g]⟩)⟩
    · exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, x, hxD, by simp [g, hq2x.symm]⟩)⟩

lemma local_T32 {f : α × β → Fin 3} {h : β} (hU3 : (c.U h).card = 3) (hM2 : (c.M h).card = 2)
    (m0 : Fin 3) :
    ∃ g : α → Fin 3,
      c.QKeepAt (fun p => if p.2 = h then g p.1 else f p) h ∧
      c.RRuleAt (fun p => if p.2 = h then g p.1 else f p) h ∧
      ∀ m : Fin 3, m ≠ m0 → ∃ x, (x, h) ∈ c.D ∧ g x = m := by
  have hUall : ∀ m : Fin 3, m ∈ c.U h := by
    have hUeq : c.U h = Finset.univ := Finset.eq_univ_of_card (c.U h) (by simp [hU3])
    intro m; rw [hUeq]; exact Finset.mem_univ m
  have hQempty : ∀ x, (x, h) ∈ c.D → ¬ c.inQ x := fun x hxD ⟨m, hQm⟩ =>
    (c.mem_U.mp (hUall m)) x h hQm (Or.inl rfl) hxD
  obtain ⟨x, y, hxy, hMeq⟩ := Finset.card_eq_two.mp hM2
  have hxM : x ∈ c.M h := by simp [hMeq]
  have hyM : y ∈ c.M h := by simp [hMeq]
  obtain ⟨hxD, hnqx⟩ := c.mem_M.mp hxM
  obtain ⟨hyD, hnqy⟩ := c.mem_M.mp hyM
  obtain ⟨i, j, hij, him0, hjm0⟩ := fin3_other_two m0
  have hcov_m : ∀ m : Fin 3, m ∈ c.S x ∨ m ∈ c.S y := by
    intro m
    obtain ⟨z, hzD, hadj⟩ := c.hor_of_U (hUall m) (Or.inl rfl)
    have hzM : z ∈ c.M h := c.mem_M.mpr ⟨hzD, hQempty z hzD⟩
    rw [hMeq, Finset.mem_insert, Finset.mem_singleton] at hzM
    rcases hzM with rfl | rfl
    · exact Or.inl (c.mem_S.mpr hadj.symm)
    · exact Or.inr (c.mem_S.mpr hadj.symm)
  have hmatch := fin3_pair_cover hij him0 hjm0
    (c.card_S_ge_two hnqx) (c.card_S_ge_two hnqy) (hcov_m i) (hcov_m j)
  rcases hmatch with ⟨hiSx, hjSy⟩ | ⟨hjSx, hiSy⟩
  · refine ⟨fun z => if z = x then i else j, ?_, ?_, ?_⟩
    · intro m ⟨z, hQz, hzD⟩; exact (hQempty z hzD ⟨m, hQz⟩).elim
    · intro z hzD hnqz
      have hzM : z ∈ c.M h := c.mem_M.mpr ⟨hzD, hnqz⟩
      rw [hMeq, Finset.mem_insert, Finset.mem_singleton] at hzM
      rcases hzM with rfl | rfl
      · exact ⟨i, hiSx, z, hzD, by simp⟩
      · exact ⟨j, hjSy, z, hzD, by simp [hxy.symm]⟩
    · intro m hm
      rcases fin3_exhaust hij him0 hjm0 m with rfl | rfl | rfl
      · exact ⟨x, hxD, by simp⟩
      · exact ⟨y, hyD, by simp [hxy.symm]⟩
      · exact (hm rfl).elim
  · refine ⟨fun z => if z = x then j else i, ?_, ?_, ?_⟩
    · intro m ⟨z, hQz, hzD⟩; exact (hQempty z hzD ⟨m, hQz⟩).elim
    · intro z hzD hnqz
      have hzM : z ∈ c.M h := c.mem_M.mpr ⟨hzD, hnqz⟩
      rw [hMeq, Finset.mem_insert, Finset.mem_singleton] at hzM
      rcases hzM with rfl | rfl
      · exact ⟨j, hjSx, z, hzD, by simp⟩
      · exact ⟨i, hiSy, z, hzD, by simp [hxy.symm]⟩
    · intro m hm
      rcases fin3_exhaust hij him0 hjm0 m with rfl | rfl | rfl
      · exact ⟨y, hyD, by simp [hxy.symm]⟩
      · exact ⟨x, hxD, by simp⟩
      · exact (hm rfl).elim

lemma not_T32 {A : Finset β} {f : α × β → Fin 3} (hMax : c.IsMaxGood A f)
    {h : β} (hnA : h ∉ A) : ¬ ((c.U h).card = 3 ∧ (c.M h).card = 2) := by
  rintro ⟨hU3, hM2⟩
  have hUall : ∀ m : Fin 3, m ∈ c.U h := by
    have hUeq : c.U h = Finset.univ := Finset.eq_univ_of_card (c.U h) (by simp [hU3])
    intro m; rw [hUeq]; exact Finset.mem_univ m
  have hQempty : ∀ x, (x, h) ∈ c.D → ¬ c.inQ x := fun x hxD ⟨m, hQm⟩ =>
    (c.mem_U.mp (hUall m)) x h hQm (Or.inl rfl) hxD
  obtain ⟨x, y, hxy, hMeq⟩ := Finset.card_eq_two.mp hM2
  obtain ⟨z, hzx, hzy, hnzx, hnzy⟩ := c.not_dom_two x y
  have hnot_hor : ∀ w, (w, h) ∈ c.D → w ≠ z ∧ ¬ c.G.Adj z w := by
    intro w hwD
    have hwM : w ∈ c.M h := c.mem_M.mpr ⟨hwD, hQempty w hwD⟩
    rw [hMeq, Finset.mem_insert, Finset.mem_singleton] at hwM
    rcases hwM with rfl | rfl
    · exact ⟨hzx.symm, hnzx⟩
    · exact ⟨hzy.symm, hnzy⟩
  have hex_nb : ∃ h', c.H.Adj h h' ∧ (z, h') ∈ c.D := by
    rcases c.hD (z, h) with hmem | ⟨⟨w, h'⟩, hwD, hadj⟩
    · exact ((hnot_hor z (Finset.mem_coe.mp hmem)).1 rfl).elim
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨hzw, rfl⟩ | ⟨hhh', rfl⟩
      · exact ((hnot_hor w (Finset.mem_coe.mp hwD)).2 hzw).elim
      · exact ⟨h', hhh', Finset.mem_coe.mp hwD⟩
  obtain ⟨h', hhh', hzD'⟩ := hex_nb
  have hQempty' : ∀ w, (w, h') ∈ c.D → ¬ c.inQ w := fun w hwD' ⟨m, hQm⟩ =>
    (c.mem_U.mp (hUall m)) w h' hQm (Or.inr hhh') hwD'
  have hnqz : ¬ c.inQ z := hQempty' z hzD'
  by_cases hh'A : h' ∈ A
  · obtain ⟨m0, _, w, hwD', hfw⟩ := hMax.1.2.1 h' hh'A z hzD' hnqz
    obtain ⟨g, hQk, hRr, hcov⟩ := c.local_T32 (f := f) hU3 hM2 m0
    refine c.no_ext1 hMax hnA g hQk hRr ?_
    intro m _
    by_cases hmm0 : m = m0
    · subst hmm0
      have hne : h' ≠ h := fun heq => hnA (heq ▸ hh'A)
      exact ⟨h', Or.inr hhh', c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_of_mem hh'A, w, hwD', by simp [hne, hfw]⟩)⟩
    · obtain ⟨u, huD, hgu⟩ := hcov m hmm0
      exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, u, huD, by simp [hgu]⟩)⟩
  · have hne : h ≠ h' := c.H.ne_of_adj hhh'
    have hU2' := c.U_ge_two hMax hh'A
    have hUle3' := c.U_card_le_three h'
    by_cases hU3' : (c.U h').card = 3
    · have hMle2' := c.not_3_ge3 hMax hh'A hU3'
      have hMge1' := c.M_pos hMax hh'A
      by_cases hM2' : (c.M h').card = 2
      · obtain ⟨g2, _, hRr2, hcov2⟩ := c.local_T32 (f := f) hU3' hM2' 0
        obtain ⟨g1, hQk1, hRr1, hcov1⟩ := c.local_T32 (f := fun p => if p.2 = h' then g2 p.1 else f p) hU3 hM2 2
        refine c.no_ext2 hMax hnA hh'A hne g1 g2 hQk1 hRr1 ?_ ?_ ?_ ?_
        · intro m ⟨w, hQw, hwD'⟩; exact (hQempty' w hwD' ⟨m, hQw⟩).elim
        · intro w hwD' hnqw
          obtain ⟨m, hmS, u, huD', hfu⟩ := hRr2 w hwD' hnqw
          simp only [↓reduceIte] at hfu
          exact ⟨m, hmS, u, huD', by simp [hne.symm, hfu]⟩
        · intro m _
          by_cases hm2 : m = 2
          · subst hm2
            obtain ⟨u, huD', hgu⟩ := hcov2 2 (by decide)
            exact ⟨h', Or.inr hhh', c.mem_projSet.mpr
              (Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), u, huD', by simp [hne.symm, hgu]⟩)⟩
          · obtain ⟨u, huD, hgu⟩ := hcov1 m hm2
            exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, u, huD, by simp [hgu]⟩)⟩
        · intro m _
          by_cases hm0 : m = 0
          · subst hm0
            obtain ⟨u, huD, hgu⟩ := hcov1 0 (by decide)
            exact ⟨h, Or.inr hhh'.symm, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, u, huD, by simp [hgu]⟩)⟩
          · obtain ⟨u, huD', hgu⟩ := hcov2 m hm0
            exact ⟨h', Or.inl rfl, c.mem_projSet.mpr
              (Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), u, huD', by simp [hne.symm, hgu]⟩)⟩
      · have hM1' : (c.M h').card = 1 := by omega
        have hzM' : z ∈ c.M h' := c.mem_M.mpr ⟨hzD', hnqz⟩
        have hMeq' : c.M h' = {z} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hzM', fun w hw => by
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hM1'
            have h1 : z = u := by simpa [hu] using hzM'
            have h2 : w = u := by simpa [hu] using hw
            exact h2.trans h1.symm⟩
        have h2Sz : (2 : Fin 3) ∈ c.S z := by
          have hUall' : (2 : Fin 3) ∈ c.U h' := by
            have hUeq' : c.U h' = Finset.univ := Finset.eq_univ_of_card (c.U h') (by simp [hU3'])
            rw [hUeq']; exact Finset.mem_univ 2
          obtain ⟨w, hwD', hadj⟩ := c.hor_of_U hUall' (Or.inl rfl)
          have hwM' : w ∈ c.M h' := c.mem_M.mpr ⟨hwD', hQempty' w hwD'⟩
          rw [hMeq', Finset.mem_singleton] at hwM'
          subst hwM'
          exact c.mem_S.mpr hadj.symm
        obtain ⟨g1, hQk1, hRr1, hcov1⟩ := c.local_T32 (f := fun p => if p.2 = h' then (2 : Fin 3) else f p) hU3 hM2 2
        refine c.no_ext2 hMax hnA hh'A hne g1 (fun _ => 2) hQk1 hRr1 ?_ ?_ ?_ ?_
        · intro m ⟨w, hQw, hwD'⟩; exact (hQempty' w hwD' ⟨m, hQw⟩).elim
        · intro w hwD' hnqw
          have hwM' : w ∈ c.M h' := c.mem_M.mpr ⟨hwD', hnqw⟩
          rw [hMeq', Finset.mem_singleton] at hwM'
          subst hwM'
          exact ⟨2, h2Sz, w, hwD', by simp [hne.symm]⟩
        · intro m _
          by_cases hm2 : m = 2
          · subst hm2
            exact ⟨h', Or.inr hhh', c.mem_projSet.mpr
              (Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), z, hzD', by simp [hne.symm]⟩)⟩
          · obtain ⟨u, huD, hgu⟩ := hcov1 m hm2
            exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, u, huD, by simp [hgu]⟩)⟩
        · intro m _
          by_cases hm2 : m = 2
          · subst hm2
            exact ⟨h', Or.inl rfl, c.mem_projSet.mpr
              (Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), z, hzD', by simp [hne.symm]⟩)⟩
          · obtain ⟨u, huD, hgu⟩ := hcov1 m hm2
            exact ⟨h, Or.inr hhh'.symm, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, u, huD, by simp [hgu]⟩)⟩
    · have hU2'_eq : (c.U h').card = 2 := by omega
      have hM1' : (c.M h').card = 1 := c.not_2_ge2 hMax hh'A hU2'_eq
      have hzM' : z ∈ c.M h' := c.mem_M.mpr ⟨hzD', hnqz⟩
      have hMeq' : c.M h' = {z} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hzM', fun w hw => by
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hM1'
          have h1 : z = u := by simpa [hu] using hzM'
          have h2 : w = u := by simpa [hu] using hw
          exact h2.trans h1.symm⟩
      obtain ⟨j0, hj0U'⟩ := Finset.card_pos.mp (by omega : 0 < (c.U h').card)
      have hj0Sz : j0 ∈ c.S z := by
        obtain ⟨w, hwD', hadj⟩ := c.hor_of_U hj0U' (Or.inl rfl)
        have hwM' : w ∈ c.M h' := c.mem_M.mpr ⟨hwD', hQempty' w hwD'⟩
        rw [hMeq', Finset.mem_singleton] at hwM'
        subst hwM'
        exact c.mem_S.mpr hadj.symm
      obtain ⟨g1, hQk1, hRr1, hcov1⟩ := c.local_T32 (f := fun p => if p.2 = h' then j0 else f p) hU3 hM2 j0
      refine c.no_ext2 hMax hnA hh'A hne g1 (fun _ => j0) hQk1 hRr1 ?_ ?_ ?_ ?_
      · intro m ⟨w, hQw, hwD'⟩; exact (hQempty' w hwD' ⟨m, hQw⟩).elim
      · intro w hwD' hnqw
        have hwM' : w ∈ c.M h' := c.mem_M.mpr ⟨hwD', hnqw⟩
        rw [hMeq', Finset.mem_singleton] at hwM'
        subst hwM'
        exact ⟨j0, hj0Sz, w, hwD', by simp [hne.symm]⟩
      · intro m _
        by_cases hmj0 : m = j0
        · subst hmj0
          exact ⟨h', Or.inr hhh', c.mem_projSet.mpr
            (Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), z, hzD', by simp [hne.symm]⟩)⟩
        · obtain ⟨u, huD, hgu⟩ := hcov1 m hmj0
          exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, u, huD, by simp [hgu]⟩)⟩
      · intro m _
        by_cases hmj0 : m = j0
        · subst hmj0
          exact ⟨h', Or.inl rfl, c.mem_projSet.mpr
            (Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), z, hzD', by simp [hne.symm]⟩)⟩
        · obtain ⟨u, huD, hgu⟩ := hcov1 m hmj0
          exact ⟨h, Or.inr hhh'.symm, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, u, huD, by simp [hgu]⟩)⟩

lemma local_T21 {f : α × β → Fin 3} {h : β} (hU2 : (c.U h).card = 2)
    {x : α} (hMeq : c.M h = {x}) {m : Fin 3} (hmU : m ∈ c.U h) :
    let g : α → Fin 3 := fun z => if z = x then m else c.defG z
    c.QKeepAt (fun p => if p.2 = h then g p.1 else f p) h ∧
    c.RRuleAt (fun p => if p.2 = h then g p.1 else f p) h := by
  intro g
  have hxM : x ∈ c.M h := by simp [hMeq]
  obtain ⟨hxD, hnqx⟩ := c.mem_M.mp hxM
  obtain ⟨k, i, j, hij, hik, hjk, hknU, hUeq⟩ := c.U_eq_two_split hU2
  have hm_ne_k : m ≠ k := fun heq => hknU (heq ▸ hmU)
  constructor
  · intro r ⟨z, hQr, hzD⟩
    have hzx : z ≠ x := fun heq => hnqx (heq ▸ ⟨r, hQr⟩)
    exact ⟨z, hzD, by simp [g, hzx, c.defG_Q hQr]⟩
  · intro z hzD hnqz
    have hzx : z = x := by
      have : z ∈ c.M h := c.mem_M.mpr ⟨hzD, hnqz⟩
      rwa [hMeq, Finset.mem_singleton] at this
    subst hzx
    by_cases hmS : m ∈ c.S z
    · exact ⟨m, hmS, z, hzD, by simp [g]⟩
    · have hkS : k ∈ c.S z := by
        by_contra hnkS
        have hsub : c.S z ⊆ {if m = i then j else i} := by
          intro r hr
          rw [Finset.mem_singleton]
          rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hmU
          rcases fin3_exhaust hij hik hjk r with rfl | rfl | rfl <;>
          rcases hmU with rfl | rfl <;> simp_all
        have hle1 := Finset.card_le_card hsub
        simp at hle1
        have hge2 := c.card_S_ge_two hnqz
        omega
      obtain ⟨y, hyD, hadj⟩ := c.hor_of_U hmU (Or.inl rfl)
      have hyQ : c.inQ y := by
        by_contra hnqy
        have hyM : y ∈ c.M h := c.mem_M.mpr ⟨hyD, hnqy⟩
        rw [hMeq, Finset.mem_singleton] at hyM
        subst hyM
        exact hmS (c.mem_S.mpr hadj.symm)
      obtain ⟨r, hQr⟩ := hyQ
      have hrk : r = k := by
        rcases fin3_exhaust hij hik hjk r with rfl | rfl | rfl
        · exact ((c.mem_U.mp (by rw [hUeq]; simp)) y h hQr (Or.inl rfl) hyD).elim
        · exact ((c.mem_U.mp (by rw [hUeq]; simp)) y h hQr (Or.inl rfl) hyD).elim
        · rfl
      subst hrk
      have hyz : y ≠ z := fun heq => hnqz (heq ▸ ⟨r, hQr⟩)
      exact ⟨r, hkS, y, hyD, by simp [g, hyz, c.defG_Q hQr]⟩

lemma not_T21a {A : Finset β} {f : α × β → Fin 3} (hMax : c.IsMaxGood A f)
    {h : β} (hnA : h ∉ A) (hU2 : (c.U h).card = 2) :
    (c.F h).card = 2 ∧ ∀ k, k ∉ c.U h → (c.v k, h) ∉ c.D := by
  have hM1 : (c.M h).card = 1 := c.not_2_ge2 hMax hnA hU2
  obtain ⟨x, hMeq⟩ := Finset.card_eq_one.mp hM1
  have hxM : x ∈ c.M h := by simp [hMeq]
  obtain ⟨hxD, hnqx⟩ := c.mem_M.mp hxM
  have hFge1 : 1 ≤ (c.F h).card := Finset.card_pos.mpr ⟨x, c.mem_F.mpr hxD⟩
  have hFle2 : (c.F h).card ≤ 2 := c.not_2_Fge3 hMax hnA hU2
  obtain ⟨k, i, j, hij, hik, hjk, hknU, hUeq⟩ := c.U_eq_two_split hU2
  have hiU : i ∈ c.U h := by rw [hUeq]; simp
  have hjU : j ∈ c.U h := by rw [hUeq]; simp
  have hT21a_false : ((c.F h).card = 1 ∨ (c.v k, h) ∈ c.D) → False := by
    intro hcase
    have hFsub : ∀ w, (w, h) ∈ c.D → w = x ∨ w = c.v k := by
      intro w hwD
      rcases hcase with hF1 | hvkD
      · have hFeq : c.F h = {x} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨c.mem_F.mpr hxD, fun u hu => by
            obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp hF1
            have h1 : x = z0 := by simpa [hz0] using c.mem_F.mpr hxD
            have h2 : u = z0 := by simpa [hz0] using hu
            exact h2.trans h1.symm⟩
        left
        have : w ∈ c.F h := c.mem_F.mpr hwD
        rwa [hFeq, Finset.mem_singleton] at this
      · have hvkx : c.v k ≠ x := fun heq => hnqx (heq ▸ ⟨k, Or.inl rfl⟩)
        have hsub : ({x, c.v k} : Finset α) ⊆ c.F h := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact c.mem_F.mpr hxD
          · exact c.mem_F.mpr hvkD
        have hFeq : c.F h = {x, c.v k} :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hvkx.symm]; omega)).symm
        have : w ∈ c.F h := c.mem_F.mpr hwD
        rw [hFeq, Finset.mem_insert, Finset.mem_singleton] at this
        exact this
    obtain ⟨z, hzx, hzvk, hnzx, hnzvk⟩ := c.not_dom_two x (c.v k)
    have hnqz : ¬ c.inQ z := by
      rintro ⟨r, hQr⟩
      rcases fin3_exhaust hij hik hjk r with rfl | rfl | rfl
      · obtain ⟨w, hwD, hadj⟩ := c.hor_of_U hiU hQr
        rcases hFsub w hwD with rfl | rfl
        · exact hnzx hadj
        · exact hnzvk hadj
      · obtain ⟨w, hwD, hadj⟩ := c.hor_of_U hjU hQr
        rcases hFsub w hwD with rfl | rfl
        · exact hnzx hadj
        · exact hnzvk hadj
      · rcases hQr with rfl | ⟨_, hp⟩
        · exact hzvk rfl
        · exact hnzvk ((hp r).mpr rfl)
    have hSz_eq : c.S z = {i, j} := by
      have hsub : c.S z ⊆ {i, j} := by
        intro r hr
        rcases fin3_exhaust hij hik hjk r with rfl | rfl | rfl
        · simp
        · simp
        · exact (hnzvk (c.mem_S.mp hr)).elim
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij]; exact c.card_S_ge_two hnqz)
    have hex_nb : ∃ h', c.H.Adj h h' ∧ (z, h') ∈ c.D := by
      rcases c.hD (z, h) with hmem | ⟨⟨w, h'⟩, hwD, hadj⟩
      · rcases hFsub z (Finset.mem_coe.mp hmem) with rfl | rfl
        · exact (hzx rfl).elim
        · exact (hzvk rfl).elim
      · rw [boxProd_adj] at hadj
        rcases hadj with ⟨hzw, rfl⟩ | ⟨hhh', rfl⟩
        · rcases hFsub w (Finset.mem_coe.mp hwD) with rfl | rfl
          · exact (hnzx hzw).elim
          · exact (hnzvk hzw).elim
        · exact ⟨h', hhh', Finset.mem_coe.mp hwD⟩
    obtain ⟨h', hhh', hzD'⟩ := hex_nb
    by_cases hh'A : h' ∈ A
    · obtain ⟨m0, hm0S, w, hwD', hfw⟩ := hMax.1.2.1 h' hh'A z hzD' hnqz
      rw [hSz_eq, Finset.mem_insert, Finset.mem_singleton] at hm0S
      have hne : h' ≠ h := fun heq => hnA (heq ▸ hh'A)
      let m1 : Fin 3 := if m0 = i then j else i
      have hm1U : m1 ∈ c.U h := by simp only [m1]; split_ifs <;> assumption
      obtain ⟨hQk, hRr⟩ := c.local_T21 (f := f) hU2 hMeq hm1U
      refine c.no_ext1 hMax hnA (fun u => if u = x then m1 else c.defG u) hQk hRr ?_
      intro m hmU
      rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hmU
      by_cases hmm0 : m = m0
      · subst hmm0
        exact ⟨h', Or.inr hhh', c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_of_mem hh'A, w, hwD', by simp [hne, hfw]⟩)⟩
      · have hmm1 : m = m1 := by
          rcases hm0S with rfl | rfl <;> rcases hmU with rfl | rfl <;>
            simp [m1, hij, hij.symm] at hmm0 ⊢
        subst hmm1
        exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, x, hxD, by simp⟩)⟩
    · have hne : h ≠ h' := c.H.ne_of_adj hhh'
      have hU2' := c.U_ge_two hMax hh'A
      have hUle3' := c.U_card_le_three h'
      have hnotU3' : (c.U h').card ≠ 3 := by
        intro hU3'
        have hMle2' := c.not_3_ge3 hMax hh'A hU3'
        have hMge1' := c.M_pos hMax hh'A
        have hnot2' : (c.M h').card ≠ 2 := fun h2 => c.not_T32 hMax hh'A ⟨hU3', h2⟩
        have hM1' : (c.M h').card = 1 := by omega
        have hzM' : z ∈ c.M h' := c.mem_M.mpr ⟨hzD', hnqz⟩
        have hMeq' : c.M h' = {z} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hzM', fun w hw => by
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hM1'
            have h1 : z = u := by simpa [hu] using hzM'
            have h2 : w = u := by simpa [hu] using hw
            exact h2.trans h1.symm⟩
        have hUall' : ∀ m : Fin 3, m ∈ c.U h' := by
          have hUeq' : c.U h' = Finset.univ := Finset.eq_univ_of_card (c.U h') (by simp [hU3'])
          intro m; rw [hUeq']; exact Finset.mem_univ m
        obtain ⟨w, hwD', hadj⟩ := c.hor_of_U (hUall' k) (Or.inl rfl)
        have hnqw : ¬ c.inQ w := fun ⟨r, hQr⟩ => (c.mem_U.mp (hUall' r)) w h' hQr (Or.inl rfl) hwD'
        have hwM' : w ∈ c.M h' := c.mem_M.mpr ⟨hwD', hnqw⟩
        rw [hMeq', Finset.mem_singleton] at hwM'
        subst hwM'
        exact hnzvk hadj.symm
      have hU2'_eq : (c.U h').card = 2 := by omega
      have hM1' : (c.M h').card = 1 := c.not_2_ge2 hMax hh'A hU2'_eq
      have hzM' : z ∈ c.M h' := c.mem_M.mpr ⟨hzD', hnqz⟩
      have hMeq' : c.M h' = {z} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hzM', fun w hw => by
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hM1'
          have h1 : z = u := by simpa [hu] using hzM'
          have h2 : w = u := by simpa [hu] using hw
          exact h2.trans h1.symm⟩
      have hk_nU' : k ∉ c.U h' := by
        intro hkU'
        obtain ⟨w, hwD', hadj⟩ := c.hor_of_U hkU' (Or.inl rfl)
        by_cases hwQ : c.inQ w
        · obtain ⟨r, hQr⟩ := hwQ
          rcases fin3_exhaust hij hik hjk r with rfl | rfl | rfl
          · exact (c.mem_U.mp hiU) w h' hQr (Or.inr hhh') hwD'
          · exact (c.mem_U.mp hjU) w h' hQr (Or.inr hhh') hwD'
          · exact (c.mem_U.mp hkU') w h' hQr (Or.inl rfl) hwD'
        · have hwM' : w ∈ c.M h' := c.mem_M.mpr ⟨hwD', hwQ⟩
          rw [hMeq', Finset.mem_singleton] at hwM'
          subst hwM'
          exact hnzvk hadj.symm
      have hU'_eq : c.U h' = {i, j} := by
        have hsub : c.U h' ⊆ {i, j} := by
          intro r hr
          rcases fin3_exhaust hij hik hjk r with rfl | rfl | rfl
          · simp
          · simp
          · exact (hk_nU' hr).elim
        exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij]; omega)
      have hjU' : j ∈ c.U h' := by rw [hU'_eq]; simp
      let g1 : α → Fin 3 := fun u => if u = x then i else c.defG u
      let g2 : α → Fin 3 := fun u => if u = z then j else c.defG u
      obtain ⟨hQk1, hRr1⟩ := c.local_T21 (f := fun p => if p.2 = h' then g2 p.1 else f p) hU2 hMeq hiU
      obtain ⟨hQk2, hRr2⟩ := c.local_T21 (f := f) hU2'_eq hMeq' hjU'
      refine c.no_ext2 hMax hnA hh'A hne g1 g2 hQk1 hRr1 ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨u, huD', hfu⟩ := hQk2 m hm
        simp only [↓reduceIte] at hfu
        exact ⟨u, huD', by simp [g2, hne.symm, hfu]⟩
      · intro w hwD' hnqw
        obtain ⟨m, hmS, u, huD', hfu⟩ := hRr2 w hwD' hnqw
        simp only [↓reduceIte] at hfu
        exact ⟨m, hmS, u, huD', by simp [g2, hne.symm, hfu]⟩
      · intro m hmU
        rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hmU
        rcases hmU with rfl | rfl
        · exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, x, hxD, by simp [g1]⟩)⟩
        · exact ⟨h', Or.inr hhh', c.mem_projSet.mpr
            (Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), z, hzD', by simp [hne.symm, g2]⟩)⟩
      · intro m hmU'
        rw [hU'_eq, Finset.mem_insert, Finset.mem_singleton] at hmU'
        rcases hmU' with rfl | rfl
        · exact ⟨h, Or.inr hhh'.symm, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, x, hxD, by simp [g1]⟩)⟩
        · exact ⟨h', Or.inl rfl, c.mem_projSet.mpr
            (Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), z, hzD', by simp [hne.symm, g2]⟩)⟩
  constructor
  · by_contra hne2
    exact hT21a_false (Or.inl (by omega))
  · intro k' hk'nU hvk'D
    have hk'eq : k' = k := by
      rcases fin3_exhaust hij hik hjk k' with rfl | rfl | rfl
      · exact (hk'nU hiU).elim
      · exact (hk'nU hjU).elim
      · rfl
    exact hT21a_false (Or.inr (hk'eq ▸ hvk'D))

lemma U_eq_two {A : Finset β} {f : α × β → Fin 3} (hMax : c.IsMaxGood A f)
    {h : β} (hnA : h ∉ A) : (c.U h).card = 2 := by
  have hge2 := c.U_ge_two hMax hnA
  have hle3 := c.U_card_le_three h
  by_contra hne2
  have hU3 : (c.U h).card = 3 := by omega
  have hMle2 := c.not_3_ge3 hMax hnA hU3
  have hMge1 := c.M_pos hMax hnA
  have hnot2 : (c.M h).card ≠ 2 := fun h2 => c.not_T32 hMax hnA ⟨hU3, h2⟩
  have hM1 : (c.M h).card = 1 := by omega
  obtain ⟨x, hMeq⟩ := Finset.card_eq_one.mp hM1
  have hxM : x ∈ c.M h := by simp [hMeq]
  obtain ⟨hxD, hnqx⟩ := c.mem_M.mp hxM
  have hUall : ∀ m : Fin 3, m ∈ c.U h := by
    have hUeq : c.U h = Finset.univ := Finset.eq_univ_of_card (c.U h) (by simp [hU3])
    intro m; rw [hUeq]; exact Finset.mem_univ m
  have hQempty : ∀ w, (w, h) ∈ c.D → ¬ c.inQ w := fun w hwD ⟨m, hQm⟩ =>
    (c.mem_U.mp (hUall m)) w h hQm (Or.inl rfl) hwD
  have hFeq : ∀ w, (w, h) ∈ c.D → w = x := fun w hwD => by
    have : w ∈ c.M h := c.mem_M.mpr ⟨hwD, hQempty w hwD⟩
    rwa [hMeq, Finset.mem_singleton] at this
  have hSx_all : ∀ m : Fin 3, m ∈ c.S x := by
    intro m
    obtain ⟨w, hwD, hadj⟩ := c.hor_of_U (hUall m) (Or.inl rfl)
    rw [hFeq w hwD] at hadj
    exact c.mem_S.mpr hadj.symm
  have hpair_dom : ∀ k0 : Fin 3, ∃ m : Fin 3, m ≠ k0 ∧
      ∃ h', c.H.Adj h h' ∧ h' ∈ A ∧ h' ∈ c.projSet A f m := by
    intro k0
    obtain ⟨z, hzx, hzv, hnzx, hnzv⟩ := c.not_dom_two x (c.v k0)
    have hnqz : ¬ c.inQ z := by
      rintro ⟨r, hQr⟩
      by_cases hrk : r = k0
      · subst hrk
        rcases hQr with rfl | ⟨_, hp⟩
        · exact hzv rfl
        · exact hnzv ((hp r).mpr rfl)
      · obtain ⟨w, hwD, hadj⟩ := c.hor_of_U (hUall r) hQr
        rw [hFeq w hwD] at hadj
        exact hnzx hadj
    have hex_nb : ∃ h', c.H.Adj h h' ∧ (z, h') ∈ c.D := by
      rcases c.hD (z, h) with hmem | ⟨⟨w, h'⟩, hwD, hadj⟩
      · exact (hzx (hFeq z (Finset.mem_coe.mp hmem))).elim
      · rw [boxProd_adj] at hadj
        rcases hadj with ⟨hzw, rfl⟩ | ⟨hhh', rfl⟩
        · exact (hnzx (hFeq w (Finset.mem_coe.mp hwD) ▸ hzw)).elim
        · exact ⟨h', hhh', Finset.mem_coe.mp hwD⟩
    obtain ⟨h', hhh', hzD'⟩ := hex_nb
    have hh'A : h' ∈ A := by
      by_contra hnh'A
      have hQempty' : ∀ w, (w, h') ∈ c.D → ¬ c.inQ w := fun w hwD' ⟨r, hQr⟩ =>
        (c.mem_U.mp (hUall r)) w h' hQr (Or.inr hhh') hwD'
      have hU2' := c.U_ge_two hMax hnh'A
      have hUle3' := c.U_card_le_three h'
      by_cases hU3' : (c.U h').card = 3
      · have hMle2' := c.not_3_ge3 hMax hnh'A hU3'
        have hMge1' := c.M_pos hMax hnh'A
        have hnot2' : (c.M h').card ≠ 2 := fun h2 => c.not_T32 hMax hnh'A ⟨hU3', h2⟩
        have hM1' : (c.M h').card = 1 := by omega
        have hzM' : z ∈ c.M h' := c.mem_M.mpr ⟨hzD', hnqz⟩
        have hMeq' : c.M h' = {z} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hzM', fun w hw => by
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hM1'
            have h1 : z = u := by simpa [hu] using hzM'
            have h2 : w = u := by simpa [hu] using hw
            exact h2.trans h1.symm⟩
        have hUall' : k0 ∈ c.U h' := by
          have hUeq' : c.U h' = Finset.univ := Finset.eq_univ_of_card (c.U h') (by simp [hU3'])
          rw [hUeq']; exact Finset.mem_univ k0
        obtain ⟨w, hwD', hadj⟩ := c.hor_of_U hUall' (Or.inl rfl)
        have hwM' : w ∈ c.M h' := c.mem_M.mpr ⟨hwD', hQempty' w hwD'⟩
        rw [hMeq', Finset.mem_singleton] at hwM'
        subst hwM'
        exact hnzv hadj.symm
      · have hU2'_eq : (c.U h').card = 2 := by omega
        have hM1' : (c.M h').card = 1 := c.not_2_ge2 hMax hnh'A hU2'_eq
        have hF2' : (c.F h').card = 2 := (c.not_T21a hMax hnh'A hU2'_eq).1
        have hFM : c.F h' = c.M h' := by
          ext w
          simp only [c.mem_F, c.mem_M]
          exact ⟨fun hw => ⟨hw, hQempty' w hw⟩, fun hw => hw.1⟩
        rw [hFM] at hF2'
        omega
    obtain ⟨m, hmS, w, hwD', hfw⟩ := hMax.1.2.1 h' hh'A z hzD' hnqz
    have hmc : m ≠ k0 := by
      rintro rfl
      exact hnzv (c.mem_S.mp hmS)
    exact ⟨m, hmc, h', hhh', hh'A, c.mem_projSet.mpr (Or.inl ⟨hh'A, w, hwD', hfw⟩)⟩
  obtain ⟨m0, hm0, h0, hh0, hh0A, hp0⟩ := hpair_dom 0
  obtain ⟨m1, hm1, h1, hh1, hh1A, hp1⟩ := hpair_dom 1
  obtain ⟨m2, hm2, h2, hh2, hh2A, hp2⟩ := hpair_dom 2
  have hex_miss : ∃ m_miss : Fin 3, ∀ m : Fin 3, m ≠ m_miss →
      m = m0 ∨ m = m1 ∨ m = m2 := by
    rcases fin3_eq m0 with rfl | rfl | rfl <;>
    rcases fin3_eq m1 with rfl | rfl | rfl <;>
    rcases fin3_eq m2 with rfl | rfl | rfl <;> simp at hm0 hm1 hm2 <;>
    first
    | exact ⟨0, by decide⟩
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩
  obtain ⟨m_miss, hmiss⟩ := hex_miss
  refine c.no_ext1 hMax hnA (fun _ => m_miss) ?_ ?_ ?_
  · intro m ⟨w, hQw, hwD⟩; exact (hQempty w hwD ⟨m, hQw⟩).elim
  · intro w hwD _
    rw [hFeq w hwD]
    exact ⟨m_miss, hSx_all m_miss, x, hxD, by simp⟩
  · intro m _
    by_cases hmm : m = m_miss
    · subst hmm
      exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, x, hxD, by simp⟩)⟩
    · have hlift : ∀ {h' m'}, h' ∈ A → h' ∈ c.projSet A f m' →
          h' ∈ c.projSet (insert h A) (fun p => if p.2 = h then m_miss else f p) m' := by
        intro h' m' hh'A hp'
        rw [c.mem_projSet] at hp' ⊢
        rcases hp' with ⟨_, w, hwD', hfw⟩ | ⟨hn, _⟩
        · have hne : h' ≠ h := fun heq => hnA (heq ▸ hh'A)
          exact Or.inl ⟨Finset.mem_insert_of_mem hh'A, w, hwD', by simp [hne, hfw]⟩
        · exact (hn hh'A).elim
      rcases hmiss m hmm with rfl | rfl | rfl
      · exact ⟨h0, Or.inr hh0, hlift hh0A hp0⟩
      · exact ⟨h1, Or.inr hh1, hlift hh1A hp1⟩
      · exact ⟨h2, Or.inr hh2, hlift hh2A hp2⟩

lemma T21b_data {A : Finset β} {f : α × β → Fin 3} (hMax : c.IsMaxGood A f)
    {h : β} (hnA : h ∉ A) :
    ∃ (k i j : Fin 3) (v' x : α),
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      c.U h = {i, j} ∧ c.M h = {x} ∧ c.F h = {v', x} ∧
      c.P k v' ∧ ¬ c.inQ x ∧ (v', h) ∈ c.D ∧ (x, h) ∈ c.D := by
  have hU2 := c.U_eq_two hMax hnA
  have hM1 := c.not_2_ge2 hMax hnA hU2
  obtain ⟨hF2, hno_vk⟩ := c.not_T21a hMax hnA hU2
  obtain ⟨x, hMeq⟩ := Finset.card_eq_one.mp hM1
  have hxM : x ∈ c.M h := by simp [hMeq]
  obtain ⟨hxD, hnqx⟩ := c.mem_M.mp hxM
  obtain ⟨k, i, j, hij, hik, hjk, hknU, hUeq⟩ := c.U_eq_two_split hU2
  have hsub1 : (c.F h \ {x}).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (c.mem_F.mpr hxD))]
    simp [hF2]
  obtain ⟨v', hv'Eq⟩ := Finset.card_eq_one.mp hsub1
  have hv'mem : v' ∈ c.F h \ {x} := by simp [hv'Eq]
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hv'mem
  have hv'D : (v', h) ∈ c.D := c.mem_F.mp hv'mem.1
  have hv'x : v' ≠ x := hv'mem.2
  have hFeq : c.F h = {v', x} := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hu
      by_cases hux : u = x
      · exact Or.inr hux
      · left
        have : u ∈ c.F h \ {x} := Finset.mem_sdiff.mpr ⟨hu, by simp [hux]⟩
        rwa [hv'Eq, Finset.mem_singleton] at this
    · rintro (rfl | rfl)
      · exact hv'mem.1
      · exact c.mem_F.mpr hxD
  have hv'Q : c.inQ v' := by
    by_contra hnq
    have : v' ∈ c.M h := c.mem_M.mpr ⟨hv'D, hnq⟩
    rw [hMeq, Finset.mem_singleton] at this
    exact hv'x this
  obtain ⟨r, hQr⟩ := hv'Q
  have hrk : r = k := by
    rcases fin3_exhaust hij hik hjk r with rfl | rfl | rfl
    · exact ((c.mem_U.mp (by rw [hUeq]; simp)) v' h hQr (Or.inl rfl) hv'D).elim
    · exact ((c.mem_U.mp (by rw [hUeq]; simp)) v' h hQr (Or.inl rfl) hv'D).elim
    · rfl
  subst hrk
  have hv'P : c.P r v' := by
    rcases hQr with rfl | hP
    · exact (hno_vk r hknU hv'D).elim
    · exact hP
  exact ⟨r, i, j, v', x, hij, hik, hjk, hUeq, hMeq, hFeq, hv'P, hnqx, hv'D, hxD⟩

lemma indep_rem {A : Finset β} {f : α × β → Fin 3} (hMax : c.IsMaxGood A f)
    {h1 h2 : β} (hn1 : h1 ∉ A) (hn2 : h2 ∉ A) : ¬ c.H.Adj h1 h2 := by
  intro hadj
  have h12 : h1 ≠ h2 := c.H.ne_of_adj hadj
  obtain ⟨k1, i1, j1, v1, x1, hij1, hik1, hjk1, hU1, hM1, _, _, _, _, hx1D⟩ := c.T21b_data hMax hn1
  obtain ⟨k2, i2, j2, v2, x2, hij2, hik2, hjk2, hU2, hM2, _, hP2, _, hv2D, hx2D⟩ := c.T21b_data hMax hn2
  have hk_eq : k2 = k1 := by
    by_contra hne
    have hk2U1 : k2 ∈ c.U h1 := by
      rw [hU1]
      rcases fin3_exhaust hij1 hik1 hjk1 k2 with rfl | rfl | rfl
      · simp
      · simp
      · exact (hne rfl).elim
    exact (c.mem_U.mp hk2U1) v2 h2 (Or.inr hP2) (Or.inr hadj) hv2D
  subst hk_eq
  have hU2_eq : c.U h2 = {i1, j1} := by
    have hk2nU : k2 ∉ c.U h2 := by rw [hU2]; simp [hik2.symm, hjk2.symm]
    have hsub : c.U h2 ⊆ {i1, j1} := by
      intro r hr
      rcases fin3_exhaust hij1 hik1 hjk1 r with rfl | rfl | rfl
      · simp
      · simp
      · exact (hk2nU hr).elim
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij1, c.U_eq_two hMax hn2])
  have hi1U1 : i1 ∈ c.U h1 := by rw [hU1]; simp
  have hj1U2 : j1 ∈ c.U h2 := by rw [hU2_eq]; simp
  let g1 : α → Fin 3 := fun u => if u = x1 then i1 else c.defG u
  let g2 : α → Fin 3 := fun u => if u = x2 then j1 else c.defG u
  obtain ⟨hQk1, hRr1⟩ := c.local_T21 (f := fun p => if p.2 = h2 then g2 p.1 else f p) (c.U_eq_two hMax hn1) hM1 hi1U1
  obtain ⟨hQk2, hRr2⟩ := c.local_T21 (f := f) (c.U_eq_two hMax hn2) hM2 hj1U2
  refine c.no_ext2 hMax hn1 hn2 h12 g1 g2 hQk1 hRr1 ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨u, huD, hfu⟩ := hQk2 m hm
    simp only [↓reduceIte] at hfu
    exact ⟨u, huD, by simp [g2, h12.symm, hfu]⟩
  · intro w hwD hnqw
    obtain ⟨m, hmS, u, huD, hfu⟩ := hRr2 w hwD hnqw
    simp only [↓reduceIte] at hfu
    exact ⟨m, hmS, u, huD, by simp [g2, h12.symm, hfu]⟩
  · intro m hmU1
    rw [hU1, Finset.mem_insert, Finset.mem_singleton] at hmU1
    rcases hmU1 with rfl | rfl
    · exact ⟨h1, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, x1, hx1D, by simp [g1]⟩)⟩
    · exact ⟨h2, Or.inr hadj, c.mem_projSet.mpr
        (Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), x2, hx2D, by simp [h12.symm, g2]⟩)⟩
  · intro m hmU2
    rw [hU2_eq, Finset.mem_insert, Finset.mem_singleton] at hmU2
    rcases hmU2 with rfl | rfl
    · exact ⟨h1, Or.inr hadj.symm, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, x1, hx1D, by simp [g1]⟩)⟩
    · exact ⟨h2, Or.inl rfl, c.mem_projSet.mpr
        (Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), x2, hx2D, by simp [h12.symm, g2]⟩)⟩

lemma no_nb_proj {A : Finset β} {f : α × β → Fin 3} (hMax : c.IsMaxGood A f)
    {h : β} (hnA : h ∉ A) {m : Fin 3} (hmU : m ∈ c.U h) {h' : β} (hhh' : c.H.Adj h h') :
    h' ∉ c.projSet A f m := by
  intro hp'
  have hh'A : h' ∈ A := by
    by_contra hnh'A; exact c.indep_rem hMax hnA hnh'A hhh'
  obtain ⟨k, i, j, v', x, hij, hik, hjk, hUeq, hMeq, _, _, _, _, hxD⟩ := c.T21b_data hMax hnA
  rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hmU
  let m' : Fin 3 := if m = i then j else i
  have hm'U : m' ∈ c.U h := by rw [hUeq]; simp only [m']; split_ifs <;> simp
  let g : α → Fin 3 := fun u => if u = x then m' else c.defG u
  obtain ⟨hQk, hRr⟩ := c.local_T21 (f := f) (c.U_eq_two hMax hnA) hMeq hm'U
  refine c.no_ext1 hMax hnA g hQk hRr ?_
  intro r hrU
  rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hrU
  by_cases hrm : r = m
  · subst hrm
    rw [c.mem_projSet] at hp'
    rcases hp' with ⟨_, w, hwD', hfw⟩ | ⟨hn, _⟩
    · have hne : h' ≠ h := fun heq => hnA (heq ▸ hh'A)
      exact ⟨h', Or.inr hhh', c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_of_mem hh'A, w, hwD', by simp [hne, hfw]⟩)⟩
    · exact (hn hh'A).elim
  · have hrm' : r = m' := by
      rcases hmU with rfl | rfl <;> rcases hrU with rfl | rfl <;>
        simp [m', hij, hij.symm] at hrm ⊢
    subst hrm'
    exact ⟨h, Or.inl rfl, c.mem_projSet.mpr (Or.inl ⟨Finset.mem_insert_self _ _, x, hxD, by simp [g]⟩)⟩

lemma step3_bound : 3 * c.H.dominationNumber ≤ c.D.card := by
  obtain ⟨A, f, hMax⟩ := c.exists_maxGood
  let iRem : β → Fin 3 := fun h => if (0 : Fin 3) ∈ c.U h then 0 else 1
  let jRem : β → Fin 3 := fun h => if (2 : Fin 3) ∈ c.U h then 2 else 1
  have hijRem : ∀ {h}, h ∉ A →
      iRem h ∈ c.U h ∧ jRem h ∈ c.U h ∧ iRem h ≠ jRem h ∧ c.U h = {iRem h, jRem h} := by
    intro h hnA
    obtain ⟨k, i, j, _, _, hij, hik, hjk, hUeq, _, _, _, _, _, _⟩ := c.T21b_data hMax hnA
    rcases fin3_eq k with rfl | rfl | rfl <;>
    rcases fin3_eq i with rfl | rfl | rfl <;>
    rcases fin3_eq j with rfl | rfl | rfl <;> simp at hij hik hjk <;>
    refine ⟨by simp [iRem, hUeq], by simp [jRem, hUeq], by simp [iRem, jRem, hUeq], ?_⟩ <;>
    (ext m; simp only [iRem, jRem, hUeq]; rcases fin3_eq m with rfl | rfl | rfl <;> decide)
  let fFinal : α × β → Fin 3 := fun p =>
    if p.2 ∈ A then f p else if c.inQ p.1 then iRem p.2 else jRem p.2
  let Dset : Fin 3 → Finset β := fun m =>
    (c.D.filter fun p => fFinal p = m).image Prod.snd
  have hDset_mem : ∀ {m h}, h ∈ Dset m ↔ ∃ x, (x, h) ∈ c.D ∧ fFinal (x, h) = m := by
    intro m h
    simp only [Dset, Finset.mem_image, Finset.mem_filter, Prod.exists]
    constructor
    · rintro ⟨x, b, ⟨hxD, hfb⟩, rfl⟩; exact ⟨x, hxD, hfb⟩
    · rintro ⟨x, hxD, hfx⟩; exact ⟨x, h, ⟨hxD, hfx⟩, rfl⟩
  have hDset_of_A : ∀ {h m}, h ∈ A → h ∈ c.projSet A f m → h ∈ Dset m := by
    intro h m hhA hp
    rw [c.mem_projSet] at hp
    rcases hp with ⟨_, x, hxD, hfx⟩ | ⟨hn, _⟩
    · exact hDset_mem.mpr ⟨x, hxD, by simp [fFinal, hhA, hfx]⟩
    · exact (hn hhA).elim
  have hnb_outQ_in_Dk : ∀ {h k h' y}, h ∉ A → k ∉ c.U h → c.H.Adj h h' →
      (y, h') ∈ c.D → ¬ c.inQ y → h' ∈ Dset k := by
    intro h k h' y hnA hknU hhh' hyD' hnqy
    have hh'A : h' ∈ A := by
      by_contra hnh'A; exact c.indep_rem hMax hnA hnh'A hhh'
    obtain ⟨m, _, w, hwD', hfw⟩ := hMax.1.2.1 h' hh'A y hyD' hnqy
    have hp' : h' ∈ c.projSet A f m := c.mem_projSet.mpr (Or.inl ⟨hh'A, w, hwD', hfw⟩)
    have hmnU : m ∉ c.U h := fun hmU => c.no_nb_proj hMax hnA hmU hhh' hp'
    have hmk : m = k := by
      obtain ⟨k0, i0, j0, _, _, hij0, hik0, hjk0, hU0, _, _, _, _, _, _⟩ := c.T21b_data hMax hnA
      have hm0 : m = k0 := by
        rcases fin3_exhaust hij0 hik0 hjk0 m with rfl | rfl | rfl
        · exact (hmnU (by rw [hU0]; simp)).elim
        · exact (hmnU (by rw [hU0]; simp)).elim
        · rfl
      have hk0' : k = k0 := by
        rcases fin3_exhaust hij0 hik0 hjk0 k with rfl | rfl | rfl
        · exact (hknU (by rw [hU0]; simp)).elim
        · exact (hknU (by rw [hU0]; simp)).elim
        · rfl
      exact hm0.trans hk0'.symm
    exact hDset_of_A hh'A (hmk ▸ hp')
  have hDset_dom : ∀ m : Fin 3, c.H.IsDominating (Dset m) := by
    intro m h0
    by_cases hh0A : h0 ∈ A
    · obtain ⟨h1, hcl1, hp1⟩ := hMax.1.2.2 h0 hh0A m
      by_cases hh1A : h1 ∈ A
      · rcases hcl1 with rfl | hadj
        · exact Or.inl (Finset.mem_coe.mpr (hDset_of_A hh0A hp1))
        · exact Or.inr ⟨h1, Finset.mem_coe.mpr (hDset_of_A hh1A hp1), hadj⟩
      · have hadj01 : c.H.Adj h0 h1 := by
          rcases hcl1 with rfl | hadj
          · exact (hh1A hh0A).elim
          · exact hadj
        have hmnU1 : m ∉ c.U h1 := by
          rw [c.mem_projSet] at hp1
          rcases hp1 with ⟨h1A, _⟩ | ⟨_, x, hQm, hxD⟩
          · exact (hh1A h1A).elim
          · intro hmU1
            exact (c.mem_U.mp hmU1) x h1 hQm (Or.inl rfl) hxD
        rcases c.hD (c.v m, h0) with hmem | ⟨⟨y, h2⟩, hyD, hadj⟩
        · have hp0 : h0 ∈ c.projSet A f m :=
            c.mem_projSet.mpr (Or.inl ⟨hh0A, hMax.1.1 h0 hh0A m ⟨c.v m, Or.inl rfl, Finset.mem_coe.mp hmem⟩⟩)
          exact Or.inl (Finset.mem_coe.mpr (hDset_of_A hh0A hp0))
        · rw [boxProd_adj] at hadj
          rcases hadj with ⟨hvm_y, rfl⟩ | ⟨hh02, rfl⟩
          · by_cases hyQ : c.inQ y
            · obtain ⟨r, hQr⟩ := hyQ
              by_cases hrm : r = m
              · subst hrm
                have hp0 : h0 ∈ c.projSet A f r :=
                  c.mem_projSet.mpr (Or.inl ⟨hh0A, hMax.1.1 h0 hh0A r ⟨y, hQr, Finset.mem_coe.mp hyD⟩⟩)
                exact Or.inl (Finset.mem_coe.mpr (hDset_of_A hh0A hp0))
              · have hrU1 : r ∈ c.U h1 := by
                  obtain ⟨k1, i1, j1, _, _, hij1, hik1, hjk1, hU1, _, _, _, _, _, _⟩ := c.T21b_data hMax hh1A
                  have hmk1 : m = k1 := by
                    rcases fin3_exhaust hij1 hik1 hjk1 m with rfl | rfl | rfl
                    · exact (hmnU1 (by rw [hU1]; simp)).elim
                    · exact (hmnU1 (by rw [hU1]; simp)).elim
                    · rfl
                  subst hmk1
                  rw [hU1]
                  rcases fin3_exhaust hij1 hik1 hjk1 r with rfl | rfl | rfl
                  · simp
                  · simp
                  · exact (hrm rfl).elim
                exact ((c.mem_U.mp hrU1) y h0 hQr (Or.inr hadj01.symm) (Finset.mem_coe.mp hyD)).elim
            · exact Or.inl (Finset.mem_coe.mpr
                (hnb_outQ_in_Dk hh1A hmnU1 hadj01.symm (Finset.mem_coe.mp hyD) hyQ))
          · have hh2A : h2 ∈ A := by
              by_contra hnh2A
              by_cases hmU2 : m ∈ c.U h2
              · exact (c.mem_U.mp hmU2) (c.v m) h2 (Or.inl rfl) (Or.inl rfl) (Finset.mem_coe.mp hyD)
              · exact (c.not_T21a hMax hnh2A (c.U_eq_two hMax hnh2A)).2 m hmU2 (Finset.mem_coe.mp hyD)
            have hp2 : h2 ∈ c.projSet A f m :=
              c.mem_projSet.mpr (Or.inl ⟨hh2A, hMax.1.1 h2 hh2A m ⟨c.v m, Or.inl rfl, Finset.mem_coe.mp hyD⟩⟩)
            exact Or.inr ⟨h2, Finset.mem_coe.mpr (hDset_of_A hh2A hp2), hh02⟩
    · obtain ⟨k, i, j, v', x, hij, hik, hjk, hUeq, _, hFeq, hPk, hnqx, hv'D, hxD⟩ := c.T21b_data hMax hh0A
      obtain ⟨hiU, hjU, hij', hUij⟩ := hijRem hh0A
      by_cases hmU : m ∈ c.U h0
      · rw [hUij, Finset.mem_insert, Finset.mem_singleton] at hmU
        rcases hmU with rfl | rfl
        · have hv'inQ : c.inQ v' := ⟨k, Or.inr hPk⟩
          exact Or.inl (Finset.mem_coe.mpr (hDset_mem.mpr
            ⟨v', hv'D, by simp [fFinal, hh0A, hv'inQ]⟩))
        · exact Or.inl (Finset.mem_coe.mpr (hDset_mem.mpr
            ⟨x, hxD, by simp [fFinal, hh0A, hnqx]⟩))
      · have hmk : m = k := by
          rcases fin3_exhaust hij hik hjk m with rfl | rfl | rfl
          · exact (hmU (by rw [hUeq]; simp)).elim
          · exact (hmU (by rw [hUeq]; simp)).elim
          · rfl
        subst hmk
        obtain ⟨y, hyv', hyx, hnyv', hnyx⟩ := c.not_dom_two v' x
        have hnot_hor : ∀ w, (w, h0) ∈ c.D → w ≠ y ∧ ¬ c.G.Adj y w := by
          intro w hwD
          have : w ∈ c.F h0 := c.mem_F.mpr hwD
          rw [hFeq, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact ⟨hyv'.symm, hnyv'⟩
          · exact ⟨hyx.symm, hnyx⟩
        have hex_nb : ∃ h', c.H.Adj h0 h' ∧ (y, h') ∈ c.D := by
          rcases c.hD (y, h0) with hmem | ⟨⟨w, h'⟩, hwD, hadj⟩
          · exact ((hnot_hor y (Finset.mem_coe.mp hmem)).1 rfl).elim
          · rw [boxProd_adj] at hadj
            rcases hadj with ⟨hyw, rfl⟩ | ⟨hh0', rfl⟩
            · exact ((hnot_hor w (Finset.mem_coe.mp hwD)).2 hyw).elim
            · exact ⟨h', hh0', Finset.mem_coe.mp hwD⟩
        obtain ⟨h', hh0', hyD'⟩ := hex_nb
        have hh'A : h' ∈ A := by
          by_contra hnh'A; exact c.indep_rem hMax hh0A hnh'A hh0'
        by_cases hyQ : c.inQ y
        · obtain ⟨r, hQr⟩ := hyQ
          have hrm : r = m := by
            by_contra hne
            have hrU : r ∈ c.U h0 := by
              rw [hUeq]
              rcases fin3_exhaust hij hik hjk r with rfl | rfl | rfl
              · simp
              · simp
              · exact (hne rfl).elim
            obtain ⟨w, hwD, hadj⟩ := c.hor_of_U hrU hQr
            exact (hnot_hor w hwD).2 hadj
          subst hrm
          have hp' : h' ∈ c.projSet A f r :=
            c.mem_projSet.mpr (Or.inl ⟨hh'A, hMax.1.1 h' hh'A r ⟨y, hQr, hyD'⟩⟩)
          exact Or.inr ⟨h', Finset.mem_coe.mpr (hDset_of_A hh'A hp'), hh0'⟩
        · exact Or.inr ⟨h', Finset.mem_coe.mpr (hnb_outQ_in_Dk hh0A hmU hh0' hyD' hyQ), hh0'⟩
  have hsum_le : (Dset 0).card + (Dset 1).card + (Dset 2).card ≤ c.D.card := by
    have hle : ∀ m : Fin 3, (Dset m).card ≤ (c.D.filter fun p => fFinal p = m).card :=
      fun m => Finset.card_image_le
    have hpart : (c.D.filter fun p => fFinal p = 0).card +
        (c.D.filter fun p => fFinal p = 1).card +
        (c.D.filter fun p => fFinal p = 2).card = c.D.card := by
      have hd01 : Disjoint (c.D.filter fun p => fFinal p = 0) (c.D.filter fun p => fFinal p = 1) := by
        rw [Finset.disjoint_filter]; intro p _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
      have hd012 : Disjoint ((c.D.filter fun p => fFinal p = 0) ∪ (c.D.filter fun p => fFinal p = 1))
          (c.D.filter fun p => fFinal p = 2) := by
        rw [Finset.disjoint_left]
        intro p hp h2
        simp only [Finset.mem_union, Finset.mem_filter] at hp h2
        rcases hp with ⟨_, h0⟩ | ⟨_, h1⟩
        · rw [h0] at h2; exact absurd h2.2 (by decide)
        · rw [h1] at h2; exact absurd h2.2 (by decide)
      rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012]
      congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      · intro hp
        rcases fin3_eq (fFinal p) with h0 | h1 | h2
        · exact Or.inl (Or.inl ⟨hp, h0⟩)
        · exact Or.inl (Or.inr ⟨hp, h1⟩)
        · exact Or.inr ⟨hp, h2⟩
    have h0 := hle 0
    have h1 := hle 1
    have h2 := hle 2
    omega
  have hd0 := dominationNumber_le_of_isDominating c.H (Dset 0) (hDset_dom 0)
  have hd1 := dominationNumber_le_of_isDominating c.H (Dset 1) (hDset_dom 1)
  have hd2 := dominationNumber_le_of_isDominating c.H (Dset 2) (hDset_dom 2)
  omega

end V3Ctx

private lemma vizing_gamma_three_max {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    (hG : G.dominationNumber = 3) (hmax : IsEdgeMaximal G) :
    3 * H.dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨v, hv_inj, hv_dom, hv02, hv12, hv01_cov⟩ := exists_good_triple G hG hmax
  obtain ⟨D, hD, hDcard⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  let c : V3Ctx α β := ⟨G, H, hG, v, hv_inj, hv_dom, hv02, hv12, hv01_cov, D, hD⟩
  exact hDcard ▸ c.step3_bound

theorem vizing_of_two_le_le_three {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    (h2 : 2 ≤ G.dominationNumber) (h3 : G.dominationNumber ≤ 3) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  have hcases : G.dominationNumber = 2 ∨ G.dominationNumber = 3 := by omega
  rcases hcases with hG2 | hG3
  · rw [hG2]
    exact edge_maximal_reduction 2 H (fun G' hG' hm => vizing_gamma_two_max G' H hG' hm) G hG2
  · rw [hG3]
    exact edge_maximal_reduction 3 H (fun G' hG' hm => vizing_gamma_three_max G' H hG' hm) G hG3

end OMA.VizingLe3

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R2_H2_R2.H1 := by
  intro α β _ _ _ _ G H hGadj _ h3 _
  by_cases h2 : 2 ≤ G.dominationNumber
  · exact OMA.VizingLe3.vizing_of_two_le_le_three G H h2 h3
  · by_cases h0 : G.dominationNumber = 0
    · simp [h0]
    · have h1 : G.dominationNumber = 1 := by omega
      rw [h1, one_mul]
      obtain ⟨a, _, _⟩ := hGadj
      obtain ⟨D, hD, hDcard⟩ := SimpleGraph.exists_isNDominatingSet_dominationNumber (G □ H)
      refine le_trans (SimpleGraph.dominationNumber_le_of_isDominating H (D.image Prod.snd) ?_) ?_
      · intro h
        rcases hD (a, h) with hm | ⟨⟨x, h1⟩, hx, hadj⟩
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd (Finset.mem_coe.mp hm)))
        · rw [SimpleGraph.boxProd_adj] at hadj
          rcases hadj with ⟨_, heq⟩ | ⟨hh, _⟩
          · dsimp only at heq
            subst heq
            exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd (Finset.mem_coe.mp hx)))
          · exact Or.inr ⟨h1, Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd (Finset.mem_coe.mp hx)), hh⟩
      · exact Finset.card_image_le.trans (le_of_eq hDcard)
