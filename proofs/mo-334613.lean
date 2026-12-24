import OMAStatements.S_mo_334613

open OMA.S_mo_334613
open Finset
open scoped Sym2

namespace OMA

private def graphOf {V : Type} (E : Finset (V × V)) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ((a,b) ∈ E ∨ (b,a) ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem link_mono {V : Type} {E F : Finset (V × V)} (h : E ⊆ F)
    {x y : V} (p : Linked E x y) : Linked F x y := by
  intro P c
  exact p P (fun a b e => c a b (h e))

private theorem graph_reaches {V : Type} {E : Finset (V × V)} {a b : V}
    (h : Linked E a b) : (graphOf E).Reachable a b := by
  let P := fun x => (graphOf E).Reachable a x
  have hc : Closed E P := by
    intro x y hxy
    by_cases same : x = y
    · subst y
      rfl
    · have he : (graphOf E).Adj x y := by
        change x ≠ y ∧ ((x,y) ∈ E ∨ (y,x) ∈ E)
        exact ⟨same, Or.inl hxy⟩
      exact ⟨fun q => q.trans he.reachable, fun q => q.trans he.symm.reachable⟩
  exact (h P hc).mp SimpleGraph.Reachable.rfl

private def agrees {V : Type} (P : V → Prop) : Sym2 V → Prop :=
  Sym2.lift ⟨fun a b => P a ↔ P b, fun _ _ => propext Iff.comm⟩

private theorem walk_same {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (P : V → Prop) (hp : ∀ e ∈ p.edges, agrees P e) : P a ↔ P b := by
  induction p with
  | nil => rfl
  | @cons u v w hu t ih =>
    have h : P u ↔ P v := hp s(u,v) (by simp [SimpleGraph.Walk.edges_cons])
    exact h.trans (ih fun e he => hp e (List.mem_cons_of_mem _ he))

private theorem walk_recover_edge {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (P : V → Prop) (e : Sym2 V)
    (hn : p.edges.Nodup) (hem : e ∈ p.edges)
    (hgood : ∀ f ∈ p.edges, f ≠ e → agrees P f) (ends : P a ↔ P b) :
    agrees P e := by
  induction p with
  | nil => cases hem
  | @cons u v w huv t ih =>
    rw [SimpleGraph.Walk.edges_cons] at hn hem hgood
    have htail (z : Sym2 V) (hz : z ∈ t.edges) (hne : z ≠ e) :=
      hgood z (List.mem_cons_of_mem _ hz) hne
    by_cases first : s(u,v) = e
    · subst e
      have hnot := (List.nodup_cons.mp hn).1
      have rest : P v ↔ P w := walk_same t P
        (fun z hz => htail z hz (fun he => hnot (he ▸ hz)))
      exact ends.trans rest.symm
    · have h : P u ↔ P v := hgood _ List.mem_cons_self first
      exact ih (List.nodup_cons.mp hn).2 ((List.mem_cons.mp hem).resolve_left (fun h => first h.symm))
        htail (h.symm.trans ends)

private theorem edge_represented {V : Type} {E : Finset (V × V)} {a b : V}
    (p : (graphOf E).Walk a b) (e : Sym2 V) (h : e ∈ p.edges) :
    ∃ f ∈ E, s(f.1,f.2) = e := by
  induction p with
  | nil => cases h
  | @cons u v w hu t ih =>
    rcases List.mem_cons.mp h with first | tail
    · change u ≠ v ∧ ((u,v) ∈ E ∨ (v,u) ∈ E) at hu
      rcases hu.2 with hmem | hmem
      · exact ⟨(u,v), hmem, first.symm⟩
      · exact ⟨(v,u), hmem, (Sym2.eq_swap).trans first.symm⟩
    · exact ih tail

private theorem exchange {V : Type} [DecidableEq V] (E F : Finset (V × V))
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (S : Finset V) (a b : V)
    (wa : a ∈ S) (wb : b ∉ S)
    (light : ∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y)
    (Finside : ∀ f ∈ F, f.1 ∈ S ∧ f.2 ∈ S) (EF : F ⊆ E) (spanE : Spans E) :
    ∃ E' : Finset (V × V), Spans E' ∧ insert (a,b) F ⊆ E' ∧
       E'.card = E.card ∧ cost w E' ≤ cost w E := by
  by_cases old : (a,b) ∈ E
  · exact ⟨E, spanE, insert_subset old EF, rfl, le_rfl⟩
  obtain ⟨p, hp⟩ := (graph_reaches (spanE a b)).exists_isPath
  have crossing : ∃ e ∈ p.edges, ¬agrees (fun v => v ∈ S) e := by
    by_contra! h
    exact wb ((walk_same p (fun v => v ∈ S) h).mp wa)
  obtain ⟨e, ep, ec⟩ := crossing
  obtain ⟨f, hf, fe⟩ := edge_represented p e ep
  have cut : ¬(f.1 ∈ S ↔ f.2 ∈ S) := by
    intro j
    apply ec
    rw [← fe]
    exact j
  have fNot : f ∉ F := by
    intro h
    have hh := Finside f h
    exact cut ⟨fun _ => hh.2, fun _ => hh.1⟩
  let E' := insert (a,b) (E.erase f)
  have ea : (a,b) ∈ E' := mem_insert_self _ _
  have sub : insert (a,b) F ⊆ E' := by
    apply insert_subset ea
    intro g hg
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => fNot (eq ▸ hg), EF hg⟩)
  have span' : Spans E' := by
    intro x y P c
    apply spanE x y P
    intro u v huv
    by_cases huvf : (u,v) = f
    · have agrees_e : agrees P e := by
        apply walk_recover_edge p P e hp.isTrail.edges_nodup ep _ (c a b ea)
        intro e' he' hne
        obtain ⟨d, hd, de⟩ := edge_represented p e' he'
        have hdf : d ≠ f := fun h => hne (de.symm.trans (h ▸ fe))
        rw [← de]
        exact c d.1 d.2 (mem_insert_of_mem (mem_erase.mpr ⟨hdf, hd⟩))
      rw [← fe, ← huvf] at agrees_e
      exact agrees_e
    · exact c u v (mem_insert_of_mem (mem_erase.mpr ⟨huvf, huv⟩))
  have card' : E'.card = E.card := by
    rw [show E'.card = (E.erase f).card + 1 from card_insert_of_notMem
      (fun h => old (mem_of_mem_erase h)), card_erase_of_mem hf]
    have pos := Finset.card_pos.mpr ⟨f, hf⟩
    omega
  have weights : w a b ≤ w f.1 f.2 := by
    by_cases hl : f.1 ∈ S
    · exact light _ hl _ (fun r => cut ⟨fun _ => r, fun _ => hl⟩)
    · have hr : f.2 ∈ S := by
        by_contra hn
        exact cut (iff_of_false hl hn)
      rw [hw f.1 f.2]
      exact light _ hr _ hl
  have cost' : cost w E' ≤ cost w E := by
    unfold cost
    rw [show E' = insert (a,b) (E.erase f) from rfl,
      sum_insert (fun h => old (mem_of_mem_erase h)), ← insert_erase hf,
      sum_insert (notMem_erase f E)]
    rw [erase_insert (notMem_erase f E)]
    exact add_le_add weights le_rfl
  exact ⟨E', span', sub, card', cost'⟩


private theorem prim_properties {V : Type} [DecidableEq V] {w : V → V → ℝ}
    {root : V} {S : Finset V} {F : Finset (V × V)} (h : Prim w root S F) :
    (∀ e ∈ F, e.1 ∈ S ∧ e.2 ∈ S) ∧ ∀ x ∈ S, Linked F root x := by
  induction h with
  | start =>
    refine ⟨by simp, ?_⟩
    intro x hx
    rw [mem_singleton.mp hx]
    exact fun _ _ => Iff.rfl
  | @step S F a b prev ha hb light ih =>
    constructor
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact ⟨mem_insert_of_mem ha, mem_insert_self _ _⟩
      · exact ⟨mem_insert_of_mem (ih.1 e he).1, mem_insert_of_mem (ih.1 e he).2⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · intro P c
        have h₁ := link_mono (subset_insert (a,x) F) (ih.2 a ha) P c
        exact h₁.trans (c a x (mem_insert_self _ _))
      · exact link_mono (subset_insert (a,b) F) (ih.2 x hx)

private theorem prim_extension {V : Type} [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) {root : V} {S : Finset V} {F : Finset (V × V)}
    (h : Prim w root S F) :
    ∀ E : Finset (V × V), Spans E →
      ∃ E' : Finset (V × V), Spans E' ∧ F ⊆ E' ∧ E'.card = E.card ∧ cost w E' ≤ cost w E := by
  induction h with
  | start =>
    intro E he
    exact ⟨E, he, empty_subset _, rfl, le_rfl⟩
  | @step S F a b prev ha hb light ih =>
    intro E eSpan
    obtain ⟨E₀, s₀, sub₀, c₀, w₀⟩ := ih E eSpan
    obtain ⟨E₁, s₁, sub₁, c₁, w₁⟩ :=
      exchange E₀ F w hw S a b ha hb light (prim_properties prev).1 sub₀ s₀
    exact ⟨E₁, s₁, sub₁, c₁.trans c₀, w₁.trans w₀⟩

private theorem prim_optimal {V : Type} [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) {r : V} {F : Finset (V × V)} (h : Prim w r univ F) :
    MST w F := by
  constructor
  · intro x y P c
    exact ((prim_properties h).2 x (mem_univ x) P c).symm.trans
      ((prim_properties h).2 y (mem_univ y) P c)
  constructor
  · intro E he
    obtain ⟨E', _, sub, eq, _⟩ := prim_extension hw h E he
    exact eq ▸ card_le_card sub
  · intro E he hc
    obtain ⟨E', _, sub, eq, we⟩ := prim_extension hw h E he
    have same := Finset.eq_of_subset_of_card_le sub (eq.trans hc).le
    exact same ▸ we

private theorem cut_minimum {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (S : Finset V) (hne : S.Nonempty) (hfull : S ≠ univ) :
    ∃ a ∈ S, ∃ b ∉ S, ∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y := by
  have hout : (univ \ S).Nonempty := by
    by_contra! he
    have hu := Finset.eq_of_subset_of_card_le (subset_univ S) (by
      have hl := Finset.card_sdiff_add_card_eq_card (subset_univ S)
      rw [he, Finset.card_empty, zero_add] at hl
      exact hl.ge)
    exact hfull hu
  obtain ⟨p, hp, hmin⟩ := (S ×ˢ (univ \ S)).exists_min_image
    (fun p => w p.1 p.2) (hne.product hout)
  have h := mem_product.mp hp
  exact ⟨p.1, h.1, p.2, (mem_sdiff.mp h.2).2,
    fun x hx y hy => hmin (x,y) (mem_product.mpr ⟨hx, mem_sdiff.mpr ⟨mem_univ _,hy⟩⟩)⟩

private theorem grow_prim {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (allowed : V → V → Prop) (r : V)
    (choose : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      ∃ a ∈ S, ∃ b ∉ S, (∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y) ∧ allowed a b) :
    ∃ F, Prim w r univ F ∧ ∀ e ∈ F, allowed e.1 e.2 := by
  have go : ∀ k : ℕ, ∀ (S : Finset V) (F : Finset (V × V)),
      k = Fintype.card V - S.card →
      S.Nonempty → Prim w r S F → (∀ e ∈ F, allowed e.1 e.2) →
      ∃ T, Prim w r univ T ∧ ∀ e ∈ T, allowed e.1 e.2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S F hk hs htrace hF
      by_cases all : S = univ
      · subst S
        exact ⟨F, htrace, hF⟩
      obtain ⟨a, ha, b, hb, hlo, hab⟩ := choose S hs all
      have hlt : S.card < Fintype.card V := by
        have hi := Finset.card_le_univ (s := insert b S)
        rw [card_insert_of_notMem hb] at hi
        omega
      have hk' : Fintype.card V - (insert b S).card < k := by
        rw [card_insert_of_notMem hb]
        omega
      refine ih _ hk' _ _ rfl ⟨b, mem_insert_self _ _⟩ (Prim.step htrace ha hb hlo) ?_
      intro e he
      rcases mem_insert.mp he with he | he
      · exact he ▸ hab
      · exact hF e he
  exact go _ {r} ∅ rfl ⟨r, mem_singleton_self r⟩ Prim.start (by simp)


private theorem nearest_cross {V : Type} [DecidableEq V] {w : V → V → ℝ}
    {k : ℕ} {N : V → Finset V} (near : Nearest w k N) (S : Finset V)
    (size : S.card ≤ k) (a : V) (ha : a ∈ S) : ∃ b ∈ N a, b ∉ S := by
  by_contra! none
  have sub : N a ⊆ S.erase a := by
    intro z hz
    exact mem_erase.mpr ⟨fun eq => (near a).1 (eq ▸ hz), none z hz⟩
  have h := card_le_card sub
  rw [(near a).2.1, card_erase_of_mem ha] at h
  have pos := Finset.card_pos.mpr ⟨a, ha⟩
  omega

private theorem kept_cut_minimum {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (symm : ∀ x y, w x y = w y x) {k : ℕ} {N : V → Finset V} (near : Nearest w k N)
    (threshold : Fintype.card V / 2 ≤ k) (S : Finset V) (hne : S.Nonempty) (hfull : S ≠ univ) :
    ∃ a ∈ S, ∃ b ∉ S, (∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y) ∧ Kept N a b := by
  obtain ⟨a, ha, b, hb, hmin⟩ := cut_minimum w S hne hfull
  by_cases hkeep : Kept N a b
  · exact ⟨a, ha, b, hb, hmin, hkeep⟩
  have nab : b ∉ N a := fun h => hkeep (Or.inl h)
  have nba : a ∉ N b := fun h => hkeep (Or.inr h)
  have hne : b ≠ a := fun h => hb (h ▸ ha)
  by_cases small : S.card ≤ k
  · obtain ⟨c, hc, hcS⟩ := nearest_cross near S small a ha
    have hcb := (near a).2.2 c hc b hne nab
    exact ⟨a, ha, c, hcS, fun x xS y yS => hcb.trans (hmin x xS y yS), Or.inl hc⟩
  · let R : Finset V := univ \ S
    have rb : b ∈ R := mem_sdiff.mpr ⟨mem_univ _, hb⟩
    have sizeR : R.card ≤ k := by
      have hc := Finset.card_sdiff_add_card_eq_card (subset_univ S)
      change R.card + S.card = univ.card at hc
      rw [Finset.card_univ] at hc
      omega
    obtain ⟨c, hc, hcR⟩ := nearest_cross near R sizeR b rb
    have hcS : c ∈ S := by
      by_contra hn
      exact hcR (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
    have hca : w c b ≤ w a b := by
      rw [symm c b, symm a b]
      exact (near b).2.2 c hc a hne.symm nba
    exact ⟨c, hcS, b, hb, fun x xS y yS => hca.trans (hmin x xS y yS), Or.inr hc⟩

private theorem first_two :
    (∀ n (root : Fin n) (w : Fin n → Fin n → ℝ), (∀ x y, w x y = w y x) →
      ∃ T, Prim w root Finset.univ T ∧ MST w T) ∧
    (∀ n (_root : Fin n) (w : Fin n → Fin n → ℝ), (∀ x y, w x y = w y x) →
      ∀ k (N : Fin n → Finset (Fin n)), Nearest w k N → n / 2 ≤ k →
      ∃ T, MST w T ∧ ∀ e ∈ T, Kept N e.1 e.2) := by
  constructor
  · intro n root w symm
    obtain ⟨T, ht, _⟩ := grow_prim w (fun _ _ => True) root (by
      intro S ne proper
      obtain ⟨a, ha, b, hb, hlo⟩ := cut_minimum w S ne proper
      exact ⟨a, ha, b, hb, hlo, trivial⟩)
    exact ⟨T, ht, prim_optimal symm ht⟩
  · intro n root w symm k N near bound
    have threshold : Fintype.card (Fin n) / 2 ≤ k := by simpa using bound
    obtain ⟨T, ht, kept⟩ := grow_prim w (Kept N) root
      (kept_cut_minimum w symm near threshold)
    exact ⟨T, prim_optimal symm ht, kept⟩


private def sameShore {l r : ℕ} (x : TwoClouds l r) : Finset (TwoClouds l r) :=
  match x with
  | .inl i => (univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩
  | .inr i => (univ.erase i).map ⟨Sum.inr, Sum.inr_injective⟩

private theorem sameShore_mem {l r : ℕ} {x z : TwoClouds l r} (h : z ∈ sameShore x) :
    z ≠ x ∧ bank z = bank x := by
  cases x with
  | inl i =>
    obtain ⟨v, hv, rfl⟩ := mem_map.mp h
    exact ⟨fun e => (mem_erase.mp hv).1 (Sum.inl.inj e), rfl⟩
  | inr i =>
    obtain ⟨v, hv, rfl⟩ := mem_map.mp h
    exact ⟨fun e => (mem_erase.mp hv).1 (Sum.inr.inj e), rfl⟩

private theorem shore_near {l r : ℕ} {x z y : TwoClouds l r}
    (same : bank z = bank x) (opposite : bank y ≠ bank x) :
    lineWeight x z < lineWeight x y := by
  cases x <;> cases z <;> cases y <;> simp [bank] at same opposite
  all_goals simp [lineWeight, line]; omega

private theorem line_inj {l r : ℕ} : Function.Injective (@line l r) := by
  intro x y h
  cases x <;> cases y <;> simp [line] at h
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

private theorem cloud_obstruction (k l r : ℕ) (hl : k < l) (hr : k < r)
    (N : TwoClouds l r → Finset (TwoClouds l r)) (around : Nearest lineWeight k N) :
    ¬∃ E : Finset (TwoClouds l r × TwoClouds l r), Spans E ∧
      ∀ e ∈ E, Kept N e.1 e.2 := by
  have contained (x y : TwoClouds l r) (hy : y ∈ N x) : bank y = bank x := by
    by_contra hn
    have notShore : y ∉ sameShore x := fun h => hn (sameShore_mem h).2
    have size : k ≤ (sameShore x).card := by
      cases x <;> simp [sameShore] <;> omega
    have someOutside : ∃ z ∈ sameShore x, z ∉ N x := by
      by_contra! hall
      have sub : sameShore x ⊆ (N x).erase y := by
        intro z hz
        exact mem_erase.mpr ⟨fun h => notShore (h ▸ hz), hall z hz⟩
      have hcard := card_le_card sub
      rw [card_erase_of_mem hy, (around x).2.1] at hcard
      have hpos := card_pos.mpr ⟨y,hy⟩
      rw [(around x).2.1] at hpos
      omega
    obtain ⟨z, hzs, hzn⟩ := someOutside
    have same := sameShore_mem hzs
    exact (not_le_of_gt (shore_near same.2 hn)) ((around x).2.2 y hy z same.1 hzn)
  rintro ⟨E, hE, kept⟩
  let a : TwoClouds l r := .inl ⟨0, by omega⟩
  let b : TwoClouds l r := .inr ⟨0, by omega⟩
  have closed : Closed E (fun x => bank x = false) := by
    intro u v he
    have bankeq : bank u = bank v := by
      rcases kept (u,v) he with hu | hv
      · exact (contained u v hu).symm
      · exact contained v u hv
    simp only [bankeq]
  exact (hE a b _ closed).mp rfl |> Bool.noConfusion

private theorem fourteen_cut :
    ∀ j : Fin 13, ∀ x ∈ Fourteen.initial j.val, ∀ y ∉ Fourteen.initial j.val,
      Fourteen.d (Fourteen.lower j) (Fourteen.upper j) ≤ Fourteen.d x y := by
  decide

private theorem fourteen_trace (j : ℕ) (hj : j ≤ 13) :
    Prim Fourteen.w (0 : Fin 14) (Fourteen.initial j) (Fourteen.path j) := by
  induction j with
  | zero =>
    have h0 : Fourteen.initial 0 = {(0 : Fin 14)} := by decide
    have p0 : Fourteen.path 0 = ∅ := by decide
    rw [h0, p0]
    exact Prim.start
  | succ j ih =>
    let i : Fin 13 := ⟨j, by omega⟩
    have ha : Fourteen.lower i ∈ Fourteen.initial j := by simp [Fourteen.initial, Fourteen.lower, i]
    have hb : Fourteen.upper i ∉ Fourteen.initial j := by simp [Fourteen.initial, Fourteen.upper, i]
    have minEdge : ∀ x ∈ Fourteen.initial j, ∀ y ∉ Fourteen.initial j,
        Fourteen.w (Fourteen.lower i) (Fourteen.upper i) ≤ Fourteen.w x y := by
      intro x hx y hy
      change (Fourteen.d (Fourteen.lower i) (Fourteen.upper i) : ℝ) ≤ (Fourteen.d x y : ℝ)
      exact_mod_cast fourteen_cut i x hx y hy
    have next := Prim.step (ih (by omega)) ha hb minEdge
    have hs : insert (Fourteen.upper i) (Fourteen.initial j) = Fourteen.initial (j+1) := by
      ext x
      simp only [mem_insert, Fourteen.initial, mem_filter, mem_univ, true_and, Fin.ext_iff,
        Fourteen.upper, i]
      omega
    have he : insert (Fourteen.lower i, Fourteen.upper i) (Fourteen.path j) =
        Fourteen.path (j+1) := by
      ext ⟨x,y⟩
      simp only [mem_insert, Fourteen.path, mem_filter, mem_univ, true_and, Prod.mk.injEq,
        Fin.ext_iff, Fourteen.lower, Fourteen.upper, i]
      omega
    rw [hs, he] at next
    exact next

private theorem fourteen_mst : MST Fourteen.w (Fourteen.path 13) := by
  have h := fourteen_trace 13 (by decide)
  have hu : Fourteen.initial 13 = (univ : Finset Fourteen.V) := by decide
  rw [hu] at h
  exact prim_optimal (fun a b => by simp [Fourteen.w, Fourteen.d, Nat.dist_comm]) h

private theorem fourteen_degree :
    ∀ v : Fourteen.V, (Finset.univ.filter (fun u : Fourteen.V =>
      (v,u) ∈ Fourteen.path 13 ∨ (u,v) ∈ Fourteen.path 13)).card ≤ 2 := by
  decide

private theorem fourteen_nearest : Nearest Fourteen.d 6 Fourteen.six := by
  change ∀ x : Fourteen.V, x ∉ Fourteen.six x ∧ (Fourteen.six x).card = 6 ∧
    ∀ y ∈ Fourteen.six x, ∀ z, z ≠ x → z ∉ Fourteen.six x → Fourteen.d x y ≤ Fourteen.d x z
  decide

private theorem fourteen_disconnected :
    ¬∃ E : Finset (Fourteen.V × Fourteen.V), Spans E ∧
      ∀ e ∈ E, Kept Fourteen.six e.1 e.2 := by
  rintro ⟨E, spans, kept⟩
  have cl : Closed E (fun v : Fourteen.V => v.val < 7) := by
    intro u v huv
    rcases kept (u,v) huv with a | b
    · exact (mem_filter.mp a).2.2
    · exact (mem_filter.mp b).2.2.symm
  have h := spans 0 7 _ cl
  exact (by decide : ¬((0 : Fourteen.V).val < 7 ↔ (7 : Fourteen.V).val < 7)) h

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_334613.main := by
  refine ⟨first_two.1, first_two.2, ?_, fourteen_mst,
    fourteen_degree, fourteen_nearest, fourteen_disconnected⟩
  intro k l r hl hr
  exact ⟨line_inj, fun N hN => cloud_obstruction k l r hl hr N hN⟩
