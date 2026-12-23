import OMAReductions.R_mse_23945_R1_H2_R1
import Mathlib

namespace Bondy1969

open Classical

abbrev SameDeck' {V : Type} (G H : SimpleGraph V) : Prop :=
  ∃ σ : V ≃ V, ∀ v : V,
    Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v}))

-- Section 1: Basic Graph, Induced Subgraph, Rooted Iso & Walk Helpers

def RootedIso {α β : Type} (G : SimpleGraph α) (r : α) (H : SimpleGraph β) (s : β) : Prop :=
  ∃ φ : G ≃g H, φ r = s

lemma RootedIso.refl {α : Type} (G : SimpleGraph α) (r : α) : RootedIso G r G r :=
  ⟨SimpleGraph.Iso.refl, rfl⟩

lemma RootedIso.symm {α β : Type} {G : SimpleGraph α} {r : α} {H : SimpleGraph β} {s : β}
    (h : RootedIso G r H s) : RootedIso H s G r := by
  obtain ⟨φ, hr⟩ := h
  exact ⟨φ.symm, by rw [← hr, φ.symm_apply_apply]⟩

lemma RootedIso.trans {α β γ : Type} {G : SimpleGraph α} {r : α} {H : SimpleGraph β} {s : β}
    {K : SimpleGraph γ} {t : γ}
    (h₁ : RootedIso G r H s) (h₂ : RootedIso H s K t) : RootedIso G r K t := by
  obtain ⟨φ₁, hr₁⟩ := h₁
  obtain ⟨φ₂, hr₂⟩ := h₂
  exact ⟨φ₁.trans φ₂, by simp [hr₁, hr₂]⟩

def induceImageIso {α β : Type} [DecidableEq β] {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) (S : Finset α) :
    (G.induce (S : Set α)) ≃g (H.induce ((S.image φ : Finset β) : Set β)) where
  toFun x := ⟨φ x.1, Finset.mem_image_of_mem φ x.2⟩
  invFun y := ⟨φ.symm y.1, by
    obtain ⟨a, ha, hay⟩ := Finset.mem_image.mp y.2
    rw [← hay, φ.symm_apply_apply]; exact ha⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
  map_rel_iff' := by
    intro a b
    exact φ.map_adj_iff

lemma rootedIso_induce_image {α β : Type} [DecidableEq β] {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) (S : Finset α) (c : α) (hc : c ∈ S) :
    RootedIso (G.induce (S : Set α)) ⟨c, hc⟩
      (H.induce ((S.image φ : Finset β) : Set β)) ⟨φ c, Finset.mem_image_of_mem φ hc⟩ :=
  ⟨induceImageIso φ S, rfl⟩

lemma rootedIso_induce_congr {W : Type} (G : SimpleGraph W) {S₁ S₂ : Finset W}
    (hS : S₁ = S₂) (c₁ c₂ : W) (hc₁ : c₁ ∈ S₁) (hc₂ : c₂ ∈ S₂) (hc : c₁ = c₂) :
    RootedIso (G.induce (S₁ : Set W)) ⟨c₁, hc₁⟩ (G.induce (S₂ : Set W)) ⟨c₂, hc₂⟩ := by
  subst hS; subst hc; exact RootedIso.refl _ _

noncomputable def induceSetIso {α : Type} (T : Set α) (G : SimpleGraph α)
    (S : Finset T) :
    ((G.induce T).induce (S : Set T)) ≃g
      (G.induce ((S.image Subtype.val : Finset α) : Set α)) where
  toFun x := ⟨x.1.1, Finset.mem_image_of_mem Subtype.val x.2⟩
  invFun y := by
    have hy : ∃ a ∈ S, a.1 = y.1 := Finset.mem_image.mp y.2
    exact ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    exact (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem Subtype.val x.2))).2
  right_inv y := by
    apply Subtype.ext
    exact (Classical.choose_spec (Finset.mem_image.mp y.2)).2
  map_rel_iff' := by
    intro a b
    rfl

lemma rootedIso_induce_set {α : Type} (T : Set α) (G : SimpleGraph α)
    (S : Finset T) (c : T) (hc : c ∈ S) :
    RootedIso ((G.induce T).induce (S : Set T)) ⟨c, hc⟩
      (G.induce ((S.image Subtype.val : Finset α) : Set α))
      ⟨c.1, Finset.mem_image_of_mem Subtype.val hc⟩ :=
  ⟨induceSetIso T G S, rfl⟩

lemma connected_of_iso {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) (hG : G.Connected) : H.Connected := by
  have : Nonempty β := ⟨φ (Classical.choice hG.nonempty)⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨p⟩ := hG.preconnected (φ.symm a) (φ.symm b)
  have q : H.Walk (φ (φ.symm a)) (φ (φ.symm b)) := p.map φ.toHom
  rw [φ.apply_symm_apply, φ.apply_symm_apply] at q
  exact ⟨q⟩

lemma connected_iff_of_iso {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) : G.Connected ↔ H.Connected :=
  ⟨connected_of_iso φ, connected_of_iso φ.symm⟩

def CutVertex {W : Type} (G : SimpleGraph W) (v : W) : Prop :=
  ¬ (G.induce {u : W | u ≠ v}).Connected

def delIso {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) (v : α) :
    (G.induce {u : α | u ≠ v}) ≃g (H.induce {u : β | u ≠ φ v}) where
  toFun x := ⟨φ x.1, fun h => x.2 (φ.injective h)⟩
  invFun y := ⟨φ.symm y.1, fun h => y.2 (by rw [← φ.apply_symm_apply y.1, h])⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
  map_rel_iff' := by intro a b; exact φ.map_adj_iff

lemma cutVertex_iff_of_iso {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) (v : α) : CutVertex G v ↔ CutVertex H (φ v) := by
  simp only [CutVertex, connected_iff_of_iso (delIso φ v)]

noncomputable def delComp {W : Type} [Fintype W] (G : SimpleGraph W) (v u : W) (huv : u ≠ v) :
    Finset W :=
  (Finset.univ.filter fun w : {z : W | z ≠ v} =>
    (G.induce {z : W | z ≠ v}).Reachable ⟨u, huv⟩ w).image Subtype.val

lemma mem_delComp {W : Type} [Fintype W] (G : SimpleGraph W) (v u : W) (huv : u ≠ v) (w : W) :
    w ∈ delComp G v u huv ↔
      ∃ hw : w ≠ v, (G.induce {z : W | z ≠ v}).Reachable ⟨u, huv⟩ ⟨w, hw⟩ := by
  simp only [delComp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Subtype.exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, hr, rfl⟩; exact ⟨ha, hr⟩
  · rintro ⟨hw, hr⟩; exact ⟨w, hw, hr, rfl⟩

lemma self_mem_delComp {W : Type} [Fintype W] (G : SimpleGraph W) (v u : W) (huv : u ≠ v) :
    u ∈ delComp G v u huv :=
  (mem_delComp G v u huv u).mpr ⟨huv, SimpleGraph.Reachable.refl _⟩

lemma not_mem_delComp_self {W : Type} [Fintype W] (G : SimpleGraph W) (v u : W) (huv : u ≠ v) :
    v ∉ delComp G v u huv := by
  intro hv
  obtain ⟨hne, _⟩ := (mem_delComp G v u huv v).mp hv
  exact hne rfl

lemma ne_of_mem_delComp {W : Type} [Fintype W] {G : SimpleGraph W} {v u z : W} {huv : u ≠ v}
    (hz : z ∈ delComp G v u huv) : z ≠ v :=
  ((mem_delComp G v u huv z).mp hz).1

lemma delComp_closed {W : Type} [Fintype W] (G : SimpleGraph W) (v u : W) (huv : u ≠ v)
    {a b : W} (ha : a ∈ delComp G v u huv) (hab : G.Adj a b) (hbv : b ≠ v) :
    b ∈ delComp G v u huv := by
  obtain ⟨hav, hra⟩ := (mem_delComp G v u huv a).mp ha
  exact (mem_delComp G v u huv b).mpr
    ⟨hbv, hra.trans (SimpleGraph.Adj.reachable (show (G.induce {z : W | z ≠ v}).Adj ⟨a, hav⟩ ⟨b, hbv⟩ from hab))⟩

lemma delComp_eq_of_mem {W : Type} [Fintype W] (G : SimpleGraph W) (v u w : W)
    (huv : u ≠ v) (hwv : w ≠ v) (hw : w ∈ delComp G v u huv) :
    delComp G v w hwv = delComp G v u huv := by
  obtain ⟨_, hr⟩ := (mem_delComp G v u huv w).mp hw
  ext z
  simp only [mem_delComp]
  exact ⟨fun ⟨hz, hrz⟩ => ⟨hz, hr.trans hrz⟩, fun ⟨hz, hrz⟩ => ⟨hz, hr.symm.trans hrz⟩⟩

lemma delComp_connected {W : Type} [Fintype W] (G : SimpleGraph W) (v u : W) (huv : u ≠ v) :
    (G.induce (delComp G v u huv : Set W)).Connected := by
  have hne : Nonempty (delComp G v u huv : Set W) := ⟨⟨u, self_mem_delComp G v u huv⟩⟩
  refine ⟨fun a b => ?_⟩
  have hto : ∀ z : (delComp G v u huv : Set W),
      (G.induce (delComp G v u huv : Set W)).Reachable ⟨u, self_mem_delComp G v u huv⟩ z := by
    intro ⟨z, hz⟩
    obtain ⟨hzv, ⟨p⟩⟩ := (mem_delComp G v u huv z).mp hz
    have hlift : ∀ {x y : {t : W | t ≠ v}} (q : (G.induce {t : W | t ≠ v}).Walk x y)
        (hx : x.1 ∈ delComp G v u huv),
        (G.induce (delComp G v u huv : Set W)).Reachable
          ⟨x.1, hx⟩ ⟨y.1, by
            obtain ⟨_, hrx⟩ := (mem_delComp G v u huv x.1).mp hx
            exact (mem_delComp G v u huv y.1).mpr ⟨y.2, hrx.trans ⟨q⟩⟩⟩ := by
      intro x y q
      induction q with
      | nil => intro hx; exact SimpleGraph.Reachable.refl _
      | @cons a₁ b₁ c₁ hadj q' ih =>
        intro ha₁
        have hb₁ : b₁.1 ∈ delComp G v u huv := delComp_closed G v u huv ha₁ hadj b₁.2
        have hstep : (G.induce (delComp G v u huv : Set W)).Adj ⟨a₁.1, ha₁⟩ ⟨b₁.1, hb₁⟩ := hadj
        exact hstep.reachable.trans (ih hb₁)
    exact hlift p (self_mem_delComp G v u huv)
  exact (hto a).symm.trans (hto b)

lemma delComp_image_iso {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H) (v u : α) (huv : u ≠ v) :
    (delComp G v u huv).image φ =
      delComp H (φ v) (φ u) (fun h => huv (φ.injective h)) := by
  ext y
  simp only [Finset.mem_image, mem_delComp]
  constructor
  · rintro ⟨w, ⟨hwv, ⟨p⟩⟩, rfl⟩
    refine ⟨fun h => hwv (φ.injective h), ?_⟩
    exact ⟨p.map (delIso φ v).toHom⟩
  · rintro ⟨hyv, ⟨q⟩⟩
    refine ⟨φ.symm y, ⟨fun h => hyv (by rw [← h, φ.apply_symm_apply]), ?_⟩, φ.apply_symm_apply y⟩
    have q' := q.map (delIso φ v).symm.toHom
    have h1 : (delIso φ v).symm.toHom ⟨φ u, fun h => huv (φ.injective h)⟩ = ⟨u, huv⟩ :=
      Subtype.ext (φ.symm_apply_apply u)
    have h2 : (delIso φ v).symm.toHom ⟨y, hyv⟩ =
        ⟨φ.symm y, fun h => hyv (by rw [← φ.apply_symm_apply y, h])⟩ := rfl
    rw [h1, h2] at q'
    exact ⟨q'⟩

lemma walk_crosses {W : Type} {G : SimpleGraph W} (S : Set W) :
    ∀ {a b : W}, G.Walk a b → a ∈ S → b ∉ S → ∃ s ∈ S, ∃ w ∉ S, G.Adj s w
  | _, _, .nil, ha, hb => absurd ha hb
  | a, _, @SimpleGraph.Walk.cons _ _ _ v' _ h p, ha, hb => by
    by_cases hv : v' ∈ S
    · exact walk_crosses S p hv hb
    · exact ⟨a, ha, v', hv, h⟩

lemma walk_first_hit {W : Type} {G : SimpleGraph W} (S : Set W) :
    ∀ {a b : W} (p : G.Walk a b) (ha : a ∉ S), b ∈ S →
      ∃ (prev : W) (hprev : prev ∉ S) (w : W) (_ : w ∈ S) (q : G.Walk w b),
        G.Adj prev w ∧ q.length < p.length ∧
        (G.induce {x : W | x ∉ S}).Reachable ⟨a, ha⟩ ⟨prev, hprev⟩
  | _, _, .nil, ha, hb => absurd hb ha
  | a, b, @SimpleGraph.Walk.cons _ _ _ v' _ h p, ha, hb => by
    by_cases hv : v' ∈ S
    · exact ⟨a, ha, v', hv, p, h, Nat.lt_succ_self _, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨prev, hprev, w, hw, q, hadj, hlen, hreach⟩ := walk_first_hit S p hv hb
      have hstep : (G.induce {x : W | x ∉ S}).Adj ⟨a, ha⟩ ⟨v', hv⟩ := h
      exact ⟨prev, hprev, w, hw, q, hadj, Nat.lt_succ_of_lt hlen, hstep.reachable.trans hreach⟩

lemma walk_shortcut {W : Type} {G : SimpleGraph W} (T : Set W) (c : W)
    (hbd : ∀ u ∈ T, ∀ v ∉ T, G.Adj u v → u = c) :
    ∀ (n : ℕ) {a b : W} (p : G.Walk a b), p.length ≤ n →
      ∀ (ha : a ∈ T) (hb : b ∈ T), (G.induce T).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | _, a, _, .nil, _, ha, _ => SimpleGraph.Reachable.refl (⟨a, ha⟩ : T)
  | 0, _, _, .cons _ _, hlen, _, _ => by simp at hlen
  | n + 1, a, b, @SimpleGraph.Walk.cons _ _ _ v' _ h p, hlen, ha, hb => by
    simp only [SimpleGraph.Walk.length_cons] at hlen
    by_cases hv : v' ∈ T
    · have hstep : (G.induce T).Adj ⟨a, ha⟩ ⟨v', hv⟩ := h
      exact hstep.reachable.trans (walk_shortcut T c hbd n p (by omega) hv hb)
    · have hac : a = c := hbd a ha v' hv h
      obtain ⟨prev, hprev, w, hw, q, hadj, hqlen, _⟩ := walk_first_hit T p hv hb
      have hwc : w = c := hbd w hw prev hprev hadj.symm
      have haw : (⟨a, ha⟩ : T) = ⟨w, hw⟩ := Subtype.ext (hac.trans hwc.symm)
      rw [haw]
      exact walk_shortcut T c hbd n q (by omega) hw hb

lemma reachable_induce_of_boundary {W : Type} {G : SimpleGraph W} (T : Set W) (c : W)
    (hbd : ∀ u ∈ T, ∀ v ∉ T, G.Adj u v → u = c) {a b : W} (ha : a ∈ T) (hb : b ∈ T)
    (hr : G.Reachable a b) : (G.induce T).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨p⟩ := hr
  exact walk_shortcut T c hbd p.length p le_rfl ha hb

lemma connected_exists_non_cut_ne {W : Type} [Fintype W]
    {G : SimpleGraph W} (hconn : G.Connected) (hW : 2 ≤ Fintype.card W) (v₀ : W) :
    ∃ u : W, u ≠ v₀ ∧ (G.induce {x : W | x ≠ u}).Connected := by
  let C : Finset (Finset W) := Finset.univ.filter fun S : Finset W =>
    v₀ ∈ S ∧ S.card < Fintype.card W ∧ (G.induce (S : Set W)).Connected
  have hCne : C.Nonempty := by
    refine ⟨{v₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _, ?_, ?_⟩⟩
    · rw [Finset.card_singleton]; omega
    · have : Nonempty (({v₀} : Finset W) : Set W) := ⟨⟨v₀, Finset.mem_singleton_self v₀⟩⟩
      refine ⟨fun x y => ?_⟩
      have hxy : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
      subst hxy; exact SimpleGraph.Reachable.refl _
  obtain ⟨S, hSC, hSmax⟩ := Finset.exists_max_image C Finset.card hCne
  have hSprop := (Finset.mem_filter.mp hSC).2
  have hv₀S : v₀ ∈ S := hSprop.1
  have hSlt : S.card < Fintype.card W := hSprop.2.1
  have hSconn : (G.induce (S : Set W)).Connected := hSprop.2.2
  have hScard : S.card + 1 = Fintype.card W := by
    by_contra hne
    have hcomp_ne : (Finset.univ \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      simp at this; omega
    obtain ⟨y, hy⟩ := hcomp_ne
    have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
    obtain ⟨p⟩ := hconn.preconnected v₀ y
    obtain ⟨s, hsS, w, hwS, hadj⟩ := walk_crosses (S : Set W) p hv₀S hyS
    have hS'conn : (G.induce ((insert w S : Finset W) : Set W)).Connected := by
      have : Nonempty ((insert w S : Finset W) : Set W) := ⟨⟨s, Finset.mem_insert_of_mem hsS⟩⟩
      refine ⟨fun x y => ?_⟩
      have hto_s : ∀ z : ((insert w S : Finset W) : Set W),
          (G.induce ((insert w S : Finset W) : Set W)).Reachable z
            ⟨s, Finset.mem_insert_of_mem hsS⟩ := by
        intro ⟨z, hz⟩
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact SimpleGraph.Adj.reachable (show G.Adj z s from hadj.symm)
        · obtain ⟨q⟩ := hSconn.preconnected ⟨z, hzS⟩ ⟨s, hsS⟩
          let emb : (G.induce (S : Set W)) →g (G.induce ((insert w S : Finset W) : Set W)) :=
            ⟨fun t => ⟨t.1, Finset.mem_insert_of_mem t.2⟩, fun h => h⟩
          exact ⟨q.map emb⟩
      exact (hto_s x).trans (hto_s y).symm
    have hS'mem : insert w S ∈ C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hv₀S, ?_, hS'conn⟩
      rw [Finset.card_insert_of_notMem hwS]; omega
    have hle := hSmax (insert w S) hS'mem
    rw [Finset.card_insert_of_notMem hwS] at hle
    omega
  have hcomp_card : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]; omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcomp_card
  have hu_not_S : u ∉ S := (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).2
  have huv₀ : u ≠ v₀ := fun h => hu_not_S (h ▸ hv₀S)
  have hSeq : (S : Set W) = {x : W | x ≠ u} := by
    ext x
    simp only [Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro hxS hxu; exact hu_not_S (hxu ▸ hxS)
    · intro hxu
      by_contra hxS
      have hx : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩
      rw [hu, Finset.mem_singleton] at hx
      exact hxu hx
  refine ⟨u, huv₀, ?_⟩
  rw [← hSeq]
  exact hSconn

-- Section 2: Degree Equality, Cut-Vertex Preservation, and Kelly's Lemma

noncomputable def doubleEdgeCount {W : Type} [Fintype W] (G : SimpleGraph W) : ℕ :=
  (Finset.univ.filter fun p : W × W => G.Adj p.1 p.2).card

lemma doubleEdgeCount_eq_of_iso {α β : Type} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H) :
    doubleEdgeCount G = doubleEdgeCount H := by
  unfold doubleEdgeCount
  apply Finset.card_bij (fun p _ => (φ p.1, φ p.2))
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.map_adj_iff.mpr (Finset.mem_filter.mp hp).2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (φ.injective (Prod.mk.inj h).1) (φ.injective (Prod.mk.inj h).2)
  · intro q hq
    refine ⟨(φ.symm q.1, φ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have h := (Finset.mem_filter.mp hq).2
      have := φ.symm.map_adj_iff.mpr h
      exact this
    · exact Prod.ext (φ.apply_symm_apply q.1) (φ.apply_symm_apply q.2)

lemma doubleEdgeCount_del_add {W : Type} [Fintype W] (G : SimpleGraph W) (v : W) :
    doubleEdgeCount (G.induce {u : W | u ≠ v}) + 2 * (G.neighborSet v).ncard =
      doubleEdgeCount G := by
  let A := Finset.univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v
  let B := Finset.univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ p.1 = v
  let C := Finset.univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ p.2 = v
  have hA : doubleEdgeCount (G.induce {u : W | u ≠ v}) = A.card := by
    unfold doubleEdgeCount
    apply Finset.card_bij (fun p _ => (p.1.1, p.2.1))
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2, p.1.2, p.2.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
    · intro q hq
      obtain ⟨hadj, h1, h2⟩ := (Finset.mem_filter.mp hq).2
      exact ⟨(⟨q.1, h1⟩, ⟨q.2, h2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  have hB : B.card = (G.neighborSet v).ncard := by
    have hnc : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
      simpa [SimpleGraph.coe_neighborFinset] using Set.ncard_coe_finset (G.neighborFinset v)
    rw [hnc]
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      obtain ⟨hadj, h1⟩ := (Finset.mem_filter.mp hp).2
      exact (SimpleGraph.mem_neighborFinset G v p.2).mpr (h1 ▸ hadj)
    · intro p₁ hp₁ p₂ hp₂ h
      exact Prod.ext ((Finset.mem_filter.mp hp₁).2.2.trans (Finset.mem_filter.mp hp₂).2.2.symm) h
    · intro w hw
      exact ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (SimpleGraph.mem_neighborFinset G v w).mp hw, rfl⟩, rfl⟩
  have hC : C.card = (G.neighborSet v).ncard := by
    rw [← hB]
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      obtain ⟨hadj, h2⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, h2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro q hq
      obtain ⟨hadj, h1⟩ := (Finset.mem_filter.mp hq).2
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, h1⟩, rfl⟩
  have hunion : Finset.univ.filter (fun p : W × W => G.Adj p.1 p.2) = A ∪ (B ∪ C) := by
    ext ⟨a, b⟩
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_cases ha : a = v
      · exact Or.inr (Or.inl ⟨h, ha⟩)
      · by_cases hb : b = v
        · exact Or.inr (Or.inr ⟨h, hb⟩)
        · exact Or.inl ⟨h, ha, hb⟩
    · rintro (⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisjBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro p hpB hpC
    obtain ⟨hadj, h1⟩ := (Finset.mem_filter.mp hpB).2
    have h2 := (Finset.mem_filter.mp hpC).2.2
    exact G.ne_of_adj hadj (h1.trans h2.symm)
  have hdisjA : Disjoint A (B ∪ C) := by
    rw [Finset.disjoint_left]
    intro p hpA hpBC
    obtain ⟨_, h1, h2⟩ := (Finset.mem_filter.mp hpA).2
    rcases Finset.mem_union.mp hpBC with hpB | hpC
    · exact h1 (Finset.mem_filter.mp hpB).2.2
    · exact h2 (Finset.mem_filter.mp hpC).2.2
  rw [hA, doubleEdgeCount, hunion, Finset.card_union_of_disjoint hdisjA,
      Finset.card_union_of_disjoint hdisjBC, hB, hC]
  omega

lemma sum_deg_eq_doubleEdgeCount {W : Type} [Fintype W] (G : SimpleGraph W) :
    ∑ v : W, (G.neighborSet v).ncard = doubleEdgeCount G := by
  have h1 : ∀ v : W, (G.neighborSet v).ncard = (Finset.univ.filter fun w : W => G.Adj v w).card := by
    intro v
    have hnc : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
      simpa [SimpleGraph.coe_neighborFinset] using Set.ncard_coe_finset (G.neighborFinset v)
    rw [hnc]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  simp_rw [h1, Finset.card_filter]
  rw [doubleEdgeCount, Finset.card_filter, Fintype.sum_prod_type]

lemma deg_eq_of_sameDeck {V : Type} [Fintype V] (hV : 3 ≤ Fintype.card V)
    (G H : SimpleGraph V) (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v}))) :
    ∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard := by
  have hsum : ∀ (K : SimpleGraph V),
      (∑ v : V, doubleEdgeCount (K.induce {u : V | u ≠ v})) + 2 * doubleEdgeCount K =
        Fintype.card V * doubleEdgeCount K := by
    intro K
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => doubleEdgeCount_del_add K v)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_deg_eq_doubleEdgeCount K,
        Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    exact h
  have hcard_eq : ∑ v : V, doubleEdgeCount (G.induce {u : V | u ≠ v}) =
      ∑ v : V, doubleEdgeCount (H.induce {u : V | u ≠ v}) := by
    calc
      ∑ v : V, doubleEdgeCount (G.induce {u : V | u ≠ v})
          = ∑ v : V, doubleEdgeCount (H.induce {u : V | u ≠ σ v}) := by
            apply Finset.sum_congr rfl; intro v _
            obtain ⟨φ⟩ := hσ v
            exact doubleEdgeCount_eq_of_iso φ
      _ = ∑ w : V, doubleEdgeCount (H.induce {u : V | u ≠ w}) :=
            Equiv.sum_comp σ (fun w => doubleEdgeCount (H.induce {u : V | u ≠ w}))
  have hG := hsum G
  have hH := hsum H
  have hedge : doubleEdgeCount G = doubleEdgeCount H := by
    have h1 : (Fintype.card V - 2) * doubleEdgeCount G =
        ∑ v : V, doubleEdgeCount (G.induce {u : V | u ≠ v}) := by
      have : Fintype.card V * doubleEdgeCount G =
          (Fintype.card V - 2) * doubleEdgeCount G + 2 * doubleEdgeCount G := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have h2 : (Fintype.card V - 2) * doubleEdgeCount H =
        ∑ v : V, doubleEdgeCount (H.induce {u : V | u ≠ v}) := by
      have : Fintype.card V * doubleEdgeCount H =
          (Fintype.card V - 2) * doubleEdgeCount H + 2 * doubleEdgeCount H := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card V - 2)
      (h1.trans (hcard_eq.trans h2.symm))
  intro v
  obtain ⟨φ⟩ := hσ v
  have h1 := doubleEdgeCount_del_add G v
  have h2 := doubleEdgeCount_del_add H (σ v)
  have h3 := doubleEdgeCount_eq_of_iso φ
  omega

lemma cutVertex_iff_of_sameDeck {V : Type}
    {G H : SimpleGraph V} (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    (v : V) : CutVertex G v ↔ CutVertex H (σ v) := by
  obtain ⟨φ⟩ := hσ v
  exact not_congr (connected_iff_of_iso φ)

lemma induce_iso_card_eq {V U : Type} [Fintype U]
    {G : SimpleGraph V} {F : SimpleGraph U} {S : Finset V}
    (h : Nonempty ((G.induce (S : Set V)) ≃g F)) : S.card = Fintype.card U := by
  obtain ⟨e⟩ := h
  simpa using Fintype.card_congr e.toEquiv

lemma kelly_induced_count {V U : Type} [Fintype V] [Fintype U]
    (G H : SimpleGraph V) (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    (F : SimpleGraph U) (hU : Fintype.card U < Fintype.card V) :
    (Finset.univ.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card =
    (Finset.univ.filter fun S : Finset V => Nonempty ((H.induce (S : Set V)) ≃g F)).card := by
  have hcount : ∀ (K : SimpleGraph V),
      (Fintype.card V - Fintype.card U) *
        (Finset.univ.filter fun S : Finset V => Nonempty ((K.induce (S : Set V)) ≃g F)).card =
      ∑ v : V, (Finset.univ.filter fun S : Finset V =>
        v ∉ S ∧ Nonempty ((K.induce (S : Set V)) ≃g F)).card := by
    intro K
    let A := Finset.univ.filter fun S : Finset V => Nonempty ((K.induce (S : Set V)) ≃g F)
    calc
      (Fintype.card V - Fintype.card U) * A.card
          = ∑ _S ∈ A, (Fintype.card V - Fintype.card U) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ S ∈ A, (Finset.univ.filter fun v : V => v ∉ S).card := by
            apply Finset.sum_congr rfl
            intro S hS
            have hSc : S.card = Fintype.card U := induce_iso_card_eq (Finset.mem_filter.mp hS).2
            have heq : Finset.univ.filter (fun v : V => v ∉ S) = Finset.univ \ S := by ext v; simp
            rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hSc]
      _ = ∑ S ∈ A, ∑ v : V, if v ∉ S then 1 else 0 := by
            apply Finset.sum_congr rfl; intro S _; rw [Finset.card_filter]
      _ = ∑ S : Finset V, ∑ v : V,
            if v ∉ S ∧ Nonempty ((K.induce (S : Set V)) ≃g F) then 1 else 0 := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro S _
            by_cases hS : Nonempty ((K.induce (S : Set V)) ≃g F) <;> simp [hS]
      _ = ∑ v : V, ∑ S : Finset V,
            if v ∉ S ∧ Nonempty ((K.induce (S : Set V)) ≃g F) then 1 else 0 := Finset.sum_comm
      _ = ∑ v : V, (Finset.univ.filter fun S : Finset V =>
            v ∉ S ∧ Nonempty ((K.induce (S : Set V)) ≃g F)).card := by
            apply Finset.sum_congr rfl; intro v _; rw [Finset.card_filter]
  have hterm : ∀ v : V,
      (Finset.univ.filter fun S : Finset V =>
        v ∉ S ∧ Nonempty ((G.induce (S : Set V)) ≃g F)).card =
      (Finset.univ.filter fun T : Finset V =>
        σ v ∉ T ∧ Nonempty ((H.induce (T : Set V)) ≃g F)).card := by
    intro v
    obtain ⟨φ⟩ := hσ v
    let π : V ≃ V :=
      { toFun := fun x => if hx : x = v then σ v else (φ ⟨x, hx⟩).1
        invFun := fun y => if hy : y = σ v then v else (φ.symm ⟨y, hy⟩).1
        left_inv := fun x => by
          by_cases hx : x = v
          · subst hx; simp
          · simp only [dif_neg hx]
            simp [dif_neg (φ ⟨x, hx⟩).2]
        right_inv := fun y => by
          by_cases hy : y = σ v
          · subst hy; simp
          · simp only [dif_neg hy]
            simp [dif_neg (φ.symm ⟨y, hy⟩).2] }
    have hπv : π v = σ v := dif_pos rfl
    have hπ_adj : ∀ x y : V, x ≠ v → y ≠ v → (G.Adj x y ↔ H.Adj (π x) (π y)) := by
      intro x y hx hy
      rw [show π x = (φ ⟨x, hx⟩).1 from dif_neg hx, show π y = (φ ⟨y, hy⟩).1 from dif_neg hy]
      exact (φ.map_adj_iff (v := ⟨x, hx⟩) (w := ⟨y, hy⟩)).symm
    apply Finset.card_bij (fun S _ => S.image π)
    · intro S hS
      rcases (Finset.mem_filter.mp hS).2 with ⟨hvS, ⟨e⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro hmem
        obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp hmem
        exact hvS ((π.injective (hx.trans hπv.symm)) ▸ hxS)
      · refine ⟨?_⟩
        let eS : (H.induce ((S.image π : Finset V) : Set V)) ≃g (G.induce (S : Set V)) :=
          { toFun := fun y => ⟨π.symm y.1, by
              obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp y.2
              rw [← hx, π.symm_apply_apply]; exact hxS⟩
            invFun := fun x => ⟨π x.1, Finset.mem_image_of_mem π x.2⟩
            left_inv := fun y => Subtype.ext (π.apply_symm_apply y.1)
            right_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
            map_rel_iff' := by
              intro a b
              show G.Adj (π.symm a.1) (π.symm b.1) ↔ H.Adj a.1 b.1
              have haS : π.symm a.1 ∈ S := by
                obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp a.2
                rw [← hx, π.symm_apply_apply]; exact hxS
              have hbS : π.symm b.1 ∈ S := by
                obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp b.2
                rw [← hx, π.symm_apply_apply]; exact hxS
              have h := hπ_adj (π.symm a.1) (π.symm b.1) (fun h => hvS (h ▸ haS)) (fun h => hvS (h ▸ hbS))
              rwa [π.apply_symm_apply, π.apply_symm_apply] at h }
        exact eS.trans e
    · intro S₁ _ S₂ _ h
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem π hx)
        exact π.injective hyx ▸ hy
      · intro hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem π hx)
        exact π.injective hyx ▸ hy
    · intro T hT
      rcases (Finset.mem_filter.mp hT).2 with ⟨hσT, ⟨e⟩⟩
      refine ⟨T.image π.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · intro hmem
        obtain ⟨y, hyT, hy⟩ := Finset.mem_image.mp hmem
        have : y = σ v := by have := congrArg π hy; rwa [π.apply_symm_apply, hπv] at this
        exact hσT (this ▸ hyT)
      · refine ⟨?_⟩
        let eT : (G.induce ((T.image π.symm : Finset V) : Set V)) ≃g (H.induce (T : Set V)) :=
          { toFun := fun x => ⟨π x.1, by
              obtain ⟨y, hyT, hy⟩ := Finset.mem_image.mp x.2
              rw [← hy, π.apply_symm_apply]; exact hyT⟩
            invFun := fun y => ⟨π.symm y.1, Finset.mem_image_of_mem π.symm y.2⟩
            left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
            right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1)
            map_rel_iff' := by
              intro a b
              show H.Adj (π a.1) (π b.1) ↔ G.Adj a.1 b.1
              have haT : π a.1 ∈ T := by
                obtain ⟨y, hyT, hy⟩ := Finset.mem_image.mp a.2
                rw [← hy, π.apply_symm_apply]; exact hyT
              have hbT : π b.1 ∈ T := by
                obtain ⟨y, hyT, hy⟩ := Finset.mem_image.mp b.2
                rw [← hy, π.apply_symm_apply]; exact hyT
              exact (hπ_adj a.1 b.1
                (fun h => hσT (by rw [← hπv, ← h]; exact haT))
                (fun h => hσT (by rw [← hπv, ← h]; exact hbT))).symm }
        exact eT.trans e
      · ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hy; exact ⟨π.symm y, ⟨y, hy, rfl⟩, π.apply_symm_apply y⟩
  have hmul : (Fintype.card V - Fintype.card U) *
      (Finset.univ.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card =
      (Fintype.card V - Fintype.card U) *
      (Finset.univ.filter fun S : Finset V => Nonempty ((H.induce (S : Set V)) ≃g F)).card := by
    rw [hcount G, hcount H]
    calc
      ∑ v : V, (Finset.univ.filter fun S : Finset V =>
          v ∉ S ∧ Nonempty ((G.induce (S : Set V)) ≃g F)).card
          = ∑ v : V, (Finset.univ.filter fun T : Finset V =>
              σ v ∉ T ∧ Nonempty ((H.induce (T : Set V)) ≃g F)).card :=
            Finset.sum_congr rfl (fun v _ => hterm v)
      _ = ∑ w : V, (Finset.univ.filter fun T : Finset V =>
            w ∉ T ∧ Nonempty ((H.induce (T : Set V)) ≃g F)).card :=
            Equiv.sum_comp σ (fun w => (Finset.univ.filter fun T : Finset V =>
              w ∉ T ∧ Nonempty ((H.induce (T : Set V)) ≃g F)).card)
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

lemma exists_iso_equiv_finset {V : Type} (G H : SimpleGraph V) :
    ∀ n : ℕ, ∀ (P Q : Finset (Finset V)), P.card = n →
      (∀ C₀ ∈ P, (P.filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (G.induce (C₀ : Set V)))).card =
        (Q.filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₀ : Set V)))).card) →
      (∀ D₀ ∈ Q, (P.filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (H.induce (D₀ : Set V)))).card =
        (Q.filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₀ : Set V)))).card) →
      ∃ e : {C : Finset V // C ∈ P} ≃ {D : Finset V // D ∈ Q},
        ∀ C, Nonempty ((G.induce (C.1 : Set V)) ≃g (H.induce ((e C).1 : Set V)))
  | 0, P, Q, hP0, _, hQ => by
      have hPe : P = ∅ := Finset.card_eq_zero.mp hP0
      have hQe : Q = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro D₀ hD₀
        have h1 := hQ D₀ hD₀
        rw [hPe, Finset.filter_empty, Finset.card_empty] at h1
        have hpos : 0 < (Q.filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₀ : Set V)))).card :=
          Finset.card_pos.mpr ⟨D₀, Finset.mem_filter.mpr ⟨hD₀, ⟨SimpleGraph.Iso.refl⟩⟩⟩
        omega
      subst hPe hQe
      refine ⟨⟨fun C => absurd C.2 (Finset.notMem_empty _),
               fun D => absurd D.2 (Finset.notMem_empty _),
               fun C => absurd C.2 (Finset.notMem_empty _),
               fun D => absurd D.2 (Finset.notMem_empty _)⟩,
              fun C => absurd C.2 (Finset.notMem_empty _)⟩
  | n + 1, P, Q, hPn, hP, hQ => by
      obtain ⟨C₀, hC₀P⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
      have hposQ : 0 < (Q.filter fun D : Finset V =>
          Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₀ : Set V)))).card := by
        rw [← hP C₀ hC₀P]
        exact Finset.card_pos.mpr ⟨C₀, Finset.mem_filter.mpr ⟨hC₀P, ⟨SimpleGraph.Iso.refl⟩⟩⟩
      obtain ⟨D₀, hD₀f⟩ := Finset.card_pos.mp hposQ
      have hD₀Q : D₀ ∈ Q := (Finset.mem_filter.mp hD₀f).1
      obtain ⟨e₀⟩ := (Finset.mem_filter.mp hD₀f).2
      have hP'card : (P.erase C₀).card = n := by rw [Finset.card_erase_of_mem hC₀P]; omega
      have hP' : ∀ C₁ ∈ P.erase C₀,
          ((P.erase C₀).filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (G.induce (C₁ : Set V)))).card =
          ((Q.erase D₀).filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₁ : Set V)))).card := by
        intro C₁ hC₁
        have hC₁P : C₁ ∈ P := Finset.mem_of_mem_erase hC₁
        have heq := hP C₁ hC₁P
        by_cases hiso : Nonempty ((G.induce (C₀ : Set V)) ≃g (G.induce (C₁ : Set V)))
        · obtain ⟨e1⟩ := hiso
          have h1 : (P.erase C₀).filter (fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (G.induce (C₁ : Set V)))) =
              (P.filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (G.induce (C₁ : Set V)))).erase C₀ := by
            ext C; simp; tauto
          have h2 : (Q.erase D₀).filter (fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₁ : Set V)))) =
              (Q.filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₁ : Set V)))).erase D₀ := by
            ext D; simp; tauto
          rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hC₀P, ⟨e1⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hD₀Q, ⟨e₀.trans e1⟩⟩), heq]
        · have h1 : (P.erase C₀).filter (fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (G.induce (C₁ : Set V)))) =
              P.filter (fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (G.induce (C₁ : Set V)))) := by
            ext C; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hCP⟩, h⟩ => ⟨hCP, h⟩, fun ⟨hCP, h⟩ => ⟨⟨fun hC => hiso (hC ▸ h), hCP⟩, h⟩⟩
          have h2 : (Q.erase D₀).filter (fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₁ : Set V)))) =
              Q.filter (fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₁ : Set V)))) := by
            ext D; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hDQ⟩, h⟩ => ⟨hDQ, h⟩,
              fun ⟨hDQ, ⟨eD⟩⟩ => ⟨⟨fun hD => hiso ⟨e₀.symm.trans (hD ▸ eD)⟩, hDQ⟩, ⟨eD⟩⟩⟩
          rw [h1, h2, heq]
      have hQ' : ∀ D₁ ∈ Q.erase D₀,
          ((P.erase C₀).filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (H.induce (D₁ : Set V)))).card =
          ((Q.erase D₀).filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₁ : Set V)))).card := by
        intro D₁ hD₁
        have hD₁Q : D₁ ∈ Q := Finset.mem_of_mem_erase hD₁
        have heq := hQ D₁ hD₁Q
        by_cases hiso : Nonempty ((H.induce (D₀ : Set V)) ≃g (H.induce (D₁ : Set V)))
        · obtain ⟨e1⟩ := hiso
          have h1 : (P.erase C₀).filter (fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (H.induce (D₁ : Set V)))) =
              (P.filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (H.induce (D₁ : Set V)))).erase C₀ := by
            ext C; simp; tauto
          have h2 : (Q.erase D₀).filter (fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₁ : Set V)))) =
              (Q.filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₁ : Set V)))).erase D₀ := by
            ext D; simp; tauto
          rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hC₀P, ⟨e₀.symm.trans e1⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hD₀Q, ⟨e1⟩⟩), heq]
        · have h1 : (P.erase C₀).filter (fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (H.induce (D₁ : Set V)))) =
              P.filter (fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (H.induce (D₁ : Set V)))) := by
            ext C; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hCP⟩, h⟩ => ⟨hCP, h⟩,
              fun ⟨hCP, ⟨eC⟩⟩ => ⟨⟨fun hC => hiso ⟨e₀.trans (hC ▸ eC)⟩, hCP⟩, ⟨eC⟩⟩⟩
          have h2 : (Q.erase D₀).filter (fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₁ : Set V)))) =
              Q.filter (fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₁ : Set V)))) := by
            ext D; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hDQ⟩, h⟩ => ⟨hDQ, h⟩, fun ⟨hDQ, h⟩ => ⟨⟨fun hD => hiso (hD ▸ h), hDQ⟩, h⟩⟩
          rw [h1, h2, heq]
      obtain ⟨e', he'⟩ := exists_iso_equiv_finset G H n (P.erase C₀) (Q.erase D₀) hP'card hP' hQ'
      let e : {C : Finset V // C ∈ P} ≃ {D : Finset V // D ∈ Q} :=
        { toFun := fun C =>
            if hC : C.1 = C₀ then ⟨D₀, hD₀Q⟩
            else ⟨(e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩).1,
                  Finset.mem_of_mem_erase (e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩).2⟩
          invFun := fun D =>
            if hD : D.1 = D₀ then ⟨C₀, hC₀P⟩
            else ⟨(e'.symm ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩).1,
                  Finset.mem_of_mem_erase (e'.symm ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩).2⟩
          left_inv := fun C => by
            by_cases hC : C.1 = C₀
            · exact Subtype.ext (by simp [hC])
            · simp only [dif_neg hC]
              have hne : (e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩).1 ≠ D₀ :=
                (Finset.mem_erase.mp (e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩).2).1
              simp only [dif_neg hne]
              apply Subtype.ext; dsimp only
              have hsub : (⟨(e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩).1,
                  Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩).2⟩⟩ :
                  {D : Finset V // D ∈ Q.erase D₀}) = e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩ := Subtype.ext rfl
              rw [hsub]
              exact congrArg Subtype.val (e'.symm_apply_apply ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩)
          right_inv := fun D => by
            by_cases hD : D.1 = D₀
            · exact Subtype.ext (by simp [hD])
            · simp only [dif_neg hD]
              have hne : (e'.symm ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩).1 ≠ C₀ :=
                (Finset.mem_erase.mp (e'.symm ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩).2).1
              simp only [dif_neg hne]
              apply Subtype.ext; dsimp only
              have hsub : (⟨(e'.symm ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩).1,
                  Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (e'.symm ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩).2⟩⟩ :
                  {C : Finset V // C ∈ P.erase C₀}) = e'.symm ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩ := Subtype.ext rfl
              rw [hsub]
              exact congrArg Subtype.val (e'.apply_symm_apply ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩) }
      refine ⟨e, fun C => ?_⟩
      by_cases hC : C.1 = C₀
      · show Nonempty ((G.induce (C.1 : Set V)) ≃g (H.induce ((e C).1 : Set V)))
        have heC : (e C).1 = D₀ := by simp [e, hC]
        rw [hC, heC]; exact ⟨e₀.symm⟩
      · show Nonempty ((G.induce (C.1 : Set V)) ≃g (H.induce ((e C).1 : Set V)))
        have heC : (e C).1 = (e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩).1 := by simp [e, hC]
        rw [heC]; exact he' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩

lemma induced_count_eq_of_iso {V U : Type} [Fintype U]
    {G H : SimpleGraph V} {F : SimpleGraph U} {C D : Finset V}
    (φ : (G.induce (C : Set V)) ≃g (H.induce (D : Set V))) :
    (C.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card =
    (D.powerset.filter fun T : Finset V => Nonempty ((H.induce (T : Set V)) ≃g F)).card := by
  apply Finset.card_bij (fun S hS =>
    (S.attach.image fun x => (φ ⟨x.1, Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 x.2⟩).1))
  · intro S hS
    have hSC : S ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    obtain ⟨e⟩ := (Finset.mem_filter.mp hS).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro y hy; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy; exact (φ ⟨x.1, hSC x.2⟩).2
    · refine ⟨?_⟩
      let T : Finset V := S.attach.image fun x => (φ ⟨x.1, hSC x.2⟩).1
      have hTD : T ⊆ D := by
        intro y hy; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy; exact (φ ⟨x.1, hSC x.2⟩).2
      have hinvS : ∀ y : (T : Set V), (φ.symm ⟨y.1, hTD y.2⟩).1 ∈ S := by
        intro y
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.2
        have heq : (⟨y.1, hTD y.2⟩ : (D : Set V)) = φ ⟨x.1, hSC x.2⟩ := Subtype.ext hx.symm
        rw [heq, φ.symm_apply_apply]; exact x.2
      let eST : (G.induce (S : Set V)) ≃g (H.induce (T : Set V)) :=
        { toFun := fun x => ⟨(φ ⟨x.1, hSC x.2⟩).1,
            Finset.mem_image.mpr ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩⟩
          invFun := fun y => ⟨(φ.symm ⟨y.1, hTD y.2⟩).1, hinvS y⟩
          left_inv := fun x => Subtype.ext (by
            dsimp only
            have h1 : (⟨(φ ⟨x.1, hSC x.2⟩).1,
                hTD (Finset.mem_image.mpr ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩)⟩ : (D : Set V)) =
                φ ⟨x.1, hSC x.2⟩ := Subtype.ext rfl
            rw [h1]; exact congrArg Subtype.val (φ.symm_apply_apply ⟨x.1, hSC x.2⟩))
          right_inv := fun y => Subtype.ext (by
            dsimp only
            have h1 : (⟨(φ.symm ⟨y.1, hTD y.2⟩).1, hSC (hinvS y)⟩ : (C : Set V)) =
                φ.symm ⟨y.1, hTD y.2⟩ := Subtype.ext rfl
            rw [h1]; exact congrArg Subtype.val (φ.apply_symm_apply ⟨y.1, hTD y.2⟩))
          map_rel_iff' := fun {a b} =>
            φ.map_adj_iff (v := ⟨a.1, hSC a.2⟩) (w := ⟨b.1, hSC b.2⟩) }
      exact eST.symm.trans e
  · intro S₁ hS₁ S₂ hS₂ heq
    have hS₁C : S₁ ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
    have hS₂C : S₂ ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
    ext x
    constructor
    · intro hx
      have hmem : (φ ⟨x, hS₁C hx⟩).1 ∈ S₂.attach.image (fun y => (φ ⟨y.1, hS₂C y.2⟩).1) :=
        heq ▸ Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
      have hval : y.1 = x := congrArg Subtype.val (φ.injective (Subtype.ext hy))
      exact hval ▸ y.2
    · intro hx
      have hmem : (φ ⟨x, hS₂C hx⟩).1 ∈ S₁.attach.image (fun y => (φ ⟨y.1, hS₁C y.2⟩).1) :=
        heq.symm ▸ Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
      have hval : y.1 = x := congrArg Subtype.val (φ.injective (Subtype.ext hy))
      exact hval ▸ y.2
  · intro T hT
    have hTD : T ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    obtain ⟨e⟩ := (Finset.mem_filter.mp hT).2
    let S : Finset V := T.attach.image fun y => (φ.symm ⟨y.1, hTD y.2⟩).1
    have hSC : S ⊆ C := by
      intro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact (φ.symm ⟨y.1, hTD y.2⟩).2
    have hinvT : ∀ x : (S : Set V), (φ ⟨x.1, hSC x.2⟩).1 ∈ T := by
      intro x
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp x.2
      have heq : (⟨x.1, hSC x.2⟩ : (C : Set V)) = φ.symm ⟨y.1, hTD y.2⟩ := Subtype.ext hy.symm
      rw [heq, φ.apply_symm_apply]; exact y.2
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSC, ?_⟩, ?_⟩
    · refine ⟨?_⟩
      let eTS : (H.induce (T : Set V)) ≃g (G.induce (S : Set V)) :=
        { toFun := fun y => ⟨(φ.symm ⟨y.1, hTD y.2⟩).1,
            Finset.mem_image.mpr ⟨⟨y.1, y.2⟩, Finset.mem_attach _ _, rfl⟩⟩
          invFun := fun x => ⟨(φ ⟨x.1, hSC x.2⟩).1, hinvT x⟩
          left_inv := fun y => Subtype.ext (by
            dsimp only
            have h1 : (⟨(φ.symm ⟨y.1, hTD y.2⟩).1,
                hSC (Finset.mem_image.mpr ⟨⟨y.1, y.2⟩, Finset.mem_attach _ _, rfl⟩)⟩ : (C : Set V)) =
                φ.symm ⟨y.1, hTD y.2⟩ := Subtype.ext rfl
            rw [h1]; exact congrArg Subtype.val (φ.apply_symm_apply ⟨y.1, hTD y.2⟩))
          right_inv := fun x => Subtype.ext (by
            dsimp only
            have h1 : (⟨(φ ⟨x.1, hSC x.2⟩).1, hTD (hinvT x)⟩ : (D : Set V)) = φ ⟨x.1, hSC x.2⟩ := Subtype.ext rfl
            rw [h1]; exact congrArg Subtype.val (φ.symm_apply_apply ⟨x.1, hSC x.2⟩))
          map_rel_iff' := fun {a b} =>
            φ.symm.map_adj_iff (v := ⟨a.1, hTD a.2⟩) (w := ⟨b.1, hTD b.2⟩) }
      exact eTS.symm.trans e
    · ext y
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨x, hxS, rfl⟩
        obtain ⟨z, hzT, hzx⟩ := Finset.mem_image.mp hxS
        have heq : (⟨x, hSC hxS⟩ : (C : Set V)) = φ.symm ⟨z.1, hTD z.2⟩ := Subtype.ext hzx.symm
        rw [heq, φ.apply_symm_apply]; exact z.2
      · intro hyT
        refine ⟨(φ.symm ⟨y, hTD hyT⟩).1,
          Finset.mem_image.mpr ⟨⟨y, hyT⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
        have h1 : (⟨(φ.symm ⟨y, hTD hyT⟩).1, _⟩ : (C : Set V)) = φ.symm ⟨y, hTD hyT⟩ := Subtype.ext rfl
        rw [h1, φ.apply_symm_apply]

-- Section 3: Block Theory (Non-Separable Subsets, Blocks, End-Blocks)

def IsNonSep {W : Type} (G : SimpleGraph W) (B : Finset W) : Prop :=
  2 ≤ B.card ∧ (G.induce (B : Set W)).Connected ∧
    ∀ x ∈ B, (G.induce ((B.erase x : Finset W) : Set W)).Connected

def IsBlock {W : Type} (G : SimpleGraph W) (B : Finset W) : Prop :=
  IsNonSep G B ∧ ∀ B' : Finset W, B ⊆ B' → IsNonSep G B' → B' = B

def IsEndBlock {W : Type} (G : SimpleGraph W) (B : Finset W) (c : W) : Prop :=
  IsBlock G B ∧ c ∈ B ∧ CutVertex G c ∧ ∀ x ∈ B, CutVertex G x → x = c

lemma induce_reachable_mono {W : Type} {G : SimpleGraph W} {S T : Finset W} (hST : S ⊆ T)
    {a b : W} (ha : a ∈ S) (hb : b ∈ S)
    (hr : (G.induce (S : Set W)).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    (G.induce (T : Set W)).Reachable ⟨a, hST ha⟩ ⟨b, hST hb⟩ := by
  obtain ⟨p⟩ := hr
  let emb : (G.induce (S : Set W)) →g (G.induce (T : Set W)) := ⟨fun x => ⟨x.1, hST x.2⟩, fun h => h⟩
  exact ⟨p.map emb⟩

lemma connected_induce_congr {W : Type} {G : SimpleGraph W} {S₁ S₂ : Set W}
    (h : S₁ = S₂) (hc : (G.induce S₁).Connected) : (G.induce S₂).Connected :=
  h ▸ hc

lemma isNonSep_image_of_iso {α β : Type} [DecidableEq β] {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) {B : Finset α} :
    IsNonSep G B ↔ IsNonSep H (B.image φ) := by
  constructor
  · rintro ⟨hcard, hconn, hdel⟩
    refine ⟨by rwa [Finset.card_image_of_injective _ φ.injective],
      connected_of_iso (induceImageIso φ B) hconn, ?_⟩
    intro y hy
    obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hy
    have hconn' := connected_of_iso (induceImageIso φ (B.erase x)) (hdel x hxB)
    apply connected_induce_congr _ hconn'
    ext z; simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨a, ⟨hax, haB⟩, rfl⟩; exact ⟨fun h => hax (φ.injective h), a, haB, rfl⟩
    · rintro ⟨hz, a, haB, rfl⟩; exact ⟨a, ⟨fun h => hz (congrArg φ h), haB⟩, rfl⟩
  · intro h
    have hback : (B.image φ).image φ.symm = B := by
      ext x; simp only [Finset.mem_image]
      exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
        fun hx => ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩⟩
    rw [← hback]
    rcases h with ⟨hcard, hconn, hdel⟩
    refine ⟨by rwa [Finset.card_image_of_injective _ φ.symm.injective],
      connected_of_iso (induceImageIso φ.symm (B.image φ)) hconn, ?_⟩
    intro x hx
    obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hx
    have hdel' : (H.induce (((B.image φ).erase y : Finset β) : Set β)).Connected := by
      convert hdel y hyB
    have hconn' := connected_of_iso (induceImageIso φ.symm ((B.image φ).erase y)) hdel'
    apply connected_induce_congr _ hconn'
    ext z; simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨a, ⟨hay, haB⟩, rfl⟩; exact ⟨fun h => hay (φ.symm.injective h), a, haB, rfl⟩
    · rintro ⟨hz, a, haB, rfl⟩; exact ⟨a, ⟨fun h => hz (congrArg φ.symm h), haB⟩, rfl⟩

lemma isBlock_image_of_iso {α β : Type} [DecidableEq β] {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) {B : Finset α} :
    IsBlock G B ↔ IsBlock H (B.image φ) := by
  constructor
  · rintro ⟨hns, hmax⟩
    refine ⟨(isNonSep_image_of_iso φ).mp hns, ?_⟩
    intro B' hsub hns'
    have hsub' : B ⊆ B'.image φ.symm := by
      intro x hx
      exact Finset.mem_image.mpr ⟨φ x, hsub (Finset.mem_image_of_mem φ hx), φ.symm_apply_apply x⟩
    have hns'' : IsNonSep G (B'.image φ.symm) := (isNonSep_image_of_iso φ.symm).mp hns'
    have heq := hmax (B'.image φ.symm) hsub' hns''
    ext y
    simp only [Finset.mem_image]
    constructor
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      rw [← heq]; exact Finset.mem_image_of_mem φ.symm hy
    · rintro ⟨x, hx, rfl⟩
      exact hsub (Finset.mem_image_of_mem φ hx)
  · rintro ⟨hns, hmax⟩
    refine ⟨(isNonSep_image_of_iso φ).mpr hns, ?_⟩
    intro B' hsub hns'
    have hsub' : B.image φ ⊆ B'.image φ := Finset.image_subset_image hsub
    have heq := hmax (B'.image φ) hsub' ((isNonSep_image_of_iso φ).mp hns')
    ext x
    constructor
    · intro hx
      have : φ x ∈ B.image φ := heq ▸ Finset.mem_image_of_mem φ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      exact φ.injective hyx ▸ hy
    · intro hx; exact hsub hx

lemma isEndBlock_image_of_iso {α β : Type} [DecidableEq β] {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) {B : Finset α} {c : α} :
    IsEndBlock G B c ↔ IsEndBlock H (B.image φ) (φ c) := by
  constructor
  · rintro ⟨hb, hc, hcut, huniq⟩
    refine ⟨(isBlock_image_of_iso φ).mp hb, Finset.mem_image_of_mem φ hc,
      (cutVertex_iff_of_iso φ c).mp hcut, ?_⟩
    intro y hy hcuty
    obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg φ (huniq x hxB ((cutVertex_iff_of_iso φ x).mpr hcuty))
  · rintro ⟨hb, hc, hcut, huniq⟩
    refine ⟨(isBlock_image_of_iso φ).mpr hb, ?_, (cutVertex_iff_of_iso φ c).mpr hcut, ?_⟩
    · obtain ⟨x, hxB, hxc⟩ := Finset.mem_image.mp hc
      exact φ.injective hxc ▸ hxB
    · intro x hxB hcutx
      exact φ.injective (huniq (φ x) (Finset.mem_image_of_mem φ hxB) ((cutVertex_iff_of_iso φ x).mp hcutx))

lemma isNonSep_pair {W : Type} {G : SimpleGraph W} {u v : W} (huv : G.Adj u v) :
    IsNonSep G {u, v} := by
  have hne : u ≠ v := G.ne_of_adj huv
  refine ⟨by rw [Finset.card_pair hne], ?_, ?_⟩
  · have : Nonempty (({u, v} : Finset W) : Set W) := ⟨⟨u, Finset.mem_insert_self _ _⟩⟩
    refine ⟨fun a b => ?_⟩
    have hto : ∀ z : (({u, v} : Finset W) : Set W),
        (G.induce (({u, v} : Finset W) : Set W)).Reachable ⟨u, Finset.mem_insert_self _ _⟩ z := by
      intro ⟨z, hz⟩
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact SimpleGraph.Reachable.refl _
      · have hzv : z = v := Finset.mem_singleton.mp hz'
        subst hzv
        exact SimpleGraph.Adj.reachable huv
    exact (hto a).symm.trans (hto b)
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · have her : ({x, v} : Finset W).erase x = {v} := by
        ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzx, rfl | rfl⟩
          · exact absurd rfl hzx
          · rfl
        · rintro rfl; exact ⟨hne.symm, Or.inr rfl⟩
      rw [her]
      have : Nonempty (({v} : Finset W) : Set W) := ⟨⟨v, Finset.mem_singleton_self _⟩⟩
      refine ⟨fun a b => ?_⟩
      have h : a = b := Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)
      subst h; exact SimpleGraph.Reachable.refl _
    · have hxv : x = v := Finset.mem_singleton.mp hx'
      subst hxv
      have her : ({u, x} : Finset W).erase x = {u} := by
        ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzx, rfl | rfl⟩
          · rfl
          · exact absurd rfl hzx
        · rintro rfl; exact ⟨hne, Or.inl rfl⟩
      rw [her]
      have : Nonempty (({u} : Finset W) : Set W) := ⟨⟨u, Finset.mem_singleton_self _⟩⟩
      refine ⟨fun a b => ?_⟩
      have h : a = b := Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)
      subst h; exact SimpleGraph.Reachable.refl _

lemma isNonSep_of_iso_graph {α β : Type} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H) :
    IsNonSep G Finset.univ ↔ IsNonSep H Finset.univ := by
  have himg : (Finset.univ : Finset α).image φ = Finset.univ := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨φ.symm y, φ.apply_symm_apply y⟩
  rw [← himg]
  exact isNonSep_image_of_iso φ

lemma isNonSep_induce_iff {W : Type} {G : SimpleGraph W} {B : Finset W} :
    IsNonSep G B ↔ IsNonSep (G.induce (B : Set W)) Finset.univ := by
  have huniv : ((Finset.univ : Finset (B : Set W)).image Subtype.val) = B := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, Finset.mem_coe]
    exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩
  constructor
  · rintro ⟨hcard, hconn, hdel⟩
    refine ⟨by simpa using hcard, ?_, ?_⟩
    · have e := induceSetIso (B : Set W) G (Finset.univ : Finset (B : Set W))
      rw [huniv] at e
      exact connected_of_iso e.symm hconn
    · intro x _
      have himg : ((Finset.univ : Finset (B : Set W)).erase x).image Subtype.val = B.erase x.1 := by
        ext y; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
          Subtype.exists, Finset.mem_coe]
        constructor
        · rintro ⟨a, haB, hne, rfl⟩
          exact ⟨fun h => hne (Subtype.ext h), haB⟩
        · rintro ⟨hne, hyB⟩
          exact ⟨y, hyB, fun h => hne (congrArg Subtype.val h), rfl⟩
      have e := induceSetIso (B : Set W) G ((Finset.univ : Finset (B : Set W)).erase x)
      rw [himg] at e
      convert connected_of_iso e.symm (hdel x.1 x.2)
  · rintro ⟨hcard, hconn, hdel⟩
    refine ⟨by simpa using hcard, ?_, ?_⟩
    · have e := induceSetIso (B : Set W) G (Finset.univ : Finset (B : Set W))
      rw [huniv] at e
      exact connected_of_iso e hconn
    · intro x hx
      have himg : ((Finset.univ : Finset (B : Set W)).erase ⟨x, hx⟩).image Subtype.val = B.erase x := by
        ext y; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
          Subtype.exists, Finset.mem_coe]
        constructor
        · rintro ⟨a, haB, hne, rfl⟩; exact ⟨fun h => hne (Subtype.ext h), haB⟩
        · rintro ⟨hne, hyB⟩; exact ⟨y, hyB, fun h => hne (congrArg Subtype.val h), rfl⟩
      have e := induceSetIso (B : Set W) G ((Finset.univ : Finset (B : Set W)).erase ⟨x, hx⟩)
      rw [himg] at e
      have hdel' : (SimpleGraph.induce (((Finset.univ : Finset (B : Set W)).erase ⟨x, hx⟩ : Finset (B : Set W)) : Set (B : Set W))
          (G.induce (B : Set W))).Connected := by
        convert hdel ⟨x, hx⟩ (Finset.mem_univ _)
      exact connected_of_iso e hdel'

lemma isNonSep_of_induce_iso {α β : Type} [Fintype β]
    {G : SimpleGraph α} {F : SimpleGraph β} {B : Finset α}
    (φ : (G.induce (B : Set α)) ≃g F) :
    IsNonSep G B ↔ IsNonSep F Finset.univ :=
  isNonSep_induce_iff.trans (isNonSep_of_iso_graph φ)

-- Lemma B1
lemma isNonSep_union {W : Type} {G : SimpleGraph W} {A B : Finset W}
    (hA : IsNonSep G A) (hB : IsNonSep G B) (hinter : 2 ≤ (A ∩ B).card) :
    IsNonSep G (A ∪ B) := by
  refine ⟨le_trans hA.1 (Finset.card_le_card Finset.subset_union_left), ?_, ?_⟩
  · obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ B).card)
    have hyA : y ∈ A := (Finset.mem_inter.mp hy).1
    have hyB : y ∈ B := (Finset.mem_inter.mp hy).2
    have : Nonempty ((A ∪ B : Finset W) : Set W) := ⟨⟨y, Finset.mem_union_left B hyA⟩⟩
    refine ⟨fun a b => ?_⟩
    have hto : ∀ z : ((A ∪ B : Finset W) : Set W),
        (G.induce ((A ∪ B : Finset W) : Set W)).Reachable z ⟨y, Finset.mem_union_left B hyA⟩ := by
      intro ⟨z, hz⟩
      rcases Finset.mem_union.mp hz with hzA | hzB
      · exact induce_reachable_mono Finset.subset_union_left hzA hyA
          (hA.2.1.preconnected ⟨z, hzA⟩ ⟨y, hyA⟩)
      · exact induce_reachable_mono Finset.subset_union_right hzB hyB
          (hB.2.1.preconnected ⟨z, hzB⟩ ⟨y, hyB⟩)
    exact (hto a).trans (hto b).symm
  · intro x _
    have hpos : 0 < ((A ∩ B).erase x).card := by
      have := Finset.card_erase_le (s := A ∩ B) (a := x)
      by_cases hx : x ∈ A ∩ B
      · rw [Finset.card_erase_of_mem hx]; omega
      · rw [Finset.erase_eq_of_notMem hx]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyA : y ∈ A := (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).1
    have hyB : y ∈ B := (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).2
    have hyU : y ∈ (A ∪ B).erase x := Finset.mem_erase.mpr ⟨hyne, Finset.mem_union_left B hyA⟩
    have : Nonempty (((A ∪ B).erase x : Finset W) : Set W) := ⟨⟨y, hyU⟩⟩
    refine ⟨fun a b => ?_⟩
    have hto : ∀ z : (((A ∪ B).erase x : Finset W) : Set W),
        (G.induce (((A ∪ B).erase x : Finset W) : Set W)).Reachable z ⟨y, hyU⟩ := by
      intro ⟨z, hz⟩
      have hzne : z ≠ x := (Finset.mem_erase.mp hz).1
      rcases Finset.mem_union.mp (Finset.mem_erase.mp hz).2 with hzA | hzB
      · have hsub : A.erase x ⊆ (A ∪ B).erase x :=
          Finset.erase_subset_erase x Finset.subset_union_left
        have hconnA : (G.induce ((A.erase x : Finset W) : Set W)).Connected := by
          by_cases hxA : x ∈ A
          · exact hA.2.2 x hxA
          · rw [Finset.erase_eq_of_notMem hxA]; exact hA.2.1
        exact induce_reachable_mono hsub (Finset.mem_erase.mpr ⟨hzne, hzA⟩)
          (Finset.mem_erase.mpr ⟨hyne, hyA⟩)
          (hconnA.preconnected ⟨z, Finset.mem_erase.mpr ⟨hzne, hzA⟩⟩
            ⟨y, Finset.mem_erase.mpr ⟨hyne, hyA⟩⟩)
      · have hsub : B.erase x ⊆ (A ∪ B).erase x :=
          Finset.erase_subset_erase x Finset.subset_union_right
        have hconnB : (G.induce ((B.erase x : Finset W) : Set W)).Connected := by
          by_cases hxB : x ∈ B
          · exact hB.2.2 x hxB
          · rw [Finset.erase_eq_of_notMem hxB]; exact hB.2.1
        exact induce_reachable_mono hsub (Finset.mem_erase.mpr ⟨hzne, hzB⟩)
          (Finset.mem_erase.mpr ⟨hyne, hyB⟩)
          (hconnB.preconnected ⟨z, Finset.mem_erase.mpr ⟨hzne, hzB⟩⟩
            ⟨y, Finset.mem_erase.mpr ⟨hyne, hyB⟩⟩)
    exact (hto a).trans (hto b).symm

-- Lemma B2
lemma exists_unique_block_of_isNonSep {W : Type} [Fintype W] {G : SimpleGraph W}
    {S : Finset W} (hS : IsNonSep G S) :
    ∃! B : Finset W, IsBlock G B ∧ S ⊆ B := by
  let C : Finset (Finset W) := Finset.univ.filter fun B : Finset W => S ⊆ B ∧ IsNonSep G B
  have hCne : C.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hS⟩⟩
  obtain ⟨B, hBC, hBmax⟩ := Finset.exists_max_image C Finset.card hCne
  have hBprop := (Finset.mem_filter.mp hBC).2
  have hBlock : IsBlock G B := by
    refine ⟨hBprop.2, fun B' hBB' hns' => ?_⟩
    have hB'C : B' ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBprop.1.trans hBB', hns'⟩
    have hle := hBmax B' hB'C
    exact (Finset.eq_of_subset_of_card_le hBB' hle).symm
  refine ⟨B, ⟨hBlock, hBprop.1⟩, ?_⟩
  rintro B' ⟨hBlock', hSB'⟩
  have hinter : 2 ≤ (B' ∩ B).card :=
    le_trans hS.1 (Finset.card_le_card (Finset.subset_inter hSB' hBprop.1))
  have hunion : IsNonSep G (B' ∪ B) := isNonSep_union hBlock'.1 hBlock.1 hinter
  have h1 : B' ∪ B = B' := hBlock'.2 (B' ∪ B) Finset.subset_union_left hunion
  have h2 : B' ∪ B = B := hBlock.2 (B' ∪ B) Finset.subset_union_right hunion
  exact h1.symm.trans h2

lemma block_inter_card_le_one {W : Type} {G : SimpleGraph W} {B₁ B₂ : Finset W}
    (h₁ : IsBlock G B₁) (h₂ : IsBlock G B₂) (hne : B₁ ≠ B₂) :
    (B₁ ∩ B₂).card ≤ 1 := by
  by_contra hgt
  have hinter : 2 ≤ (B₁ ∩ B₂).card := by omega
  have hu := isNonSep_union h₁.1 h₂.1 hinter
  exact hne ((h₁.2 (B₁ ∪ B₂) Finset.subset_union_left hu).symm.trans
    (h₂.2 (B₁ ∪ B₂) Finset.subset_union_right hu))

-- Lemma B3
lemma block_card_lt_card {W : Type} [Fintype W] {G : SimpleGraph W}
    (hsep : ∃ c : W, CutVertex G c) {B : Finset W} (hB : IsBlock G B) :
    B.card < Fintype.card W := by
  have hle : B.card ≤ Fintype.card W := Finset.card_le_univ B
  by_contra hge
  have heq : B = Finset.univ := Finset.eq_univ_of_card B (by omega)
  obtain ⟨c, hc⟩ := hsep
  have hconn := hB.1.2.2 c (heq ▸ Finset.mem_univ c)
  have hset : ((B.erase c : Finset W) : Set W) = {u : W | u ≠ c} := by
    rw [heq]; ext x; simp
  rw [hset] at hconn
  exact hc hconn

-- Helper for lifting a subwalk avoiding x into G.induce (S.erase x)
lemma walk_lift_avoid {W : Type} {G : SimpleGraph W} {c x : W} {S : Finset W}
    {a b : {u : W | u ≠ c}} (q : (G.induce {u : W | u ≠ c}).Walk a b)
    (hsub : ∀ u ∈ q.support, u.1 ∈ S) (havoid : ∀ u ∈ q.support, u.1 ≠ x) :
    (G.induce ((S.erase x : Finset W) : Set W)).Reachable
      ⟨a.1, Finset.mem_erase.mpr ⟨havoid a q.start_mem_support, hsub a q.start_mem_support⟩⟩
      ⟨b.1, Finset.mem_erase.mpr ⟨havoid b q.end_mem_support, hsub b q.end_mem_support⟩⟩ := by
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w hadj q' ih =>
    have hu : u.1 ∈ S.erase x :=
      Finset.mem_erase.mpr ⟨havoid u (by simp), hsub u (by simp)⟩
    have hv : v.1 ∈ S.erase x :=
      Finset.mem_erase.mpr ⟨havoid v (by simp), hsub v (by simp)⟩
    have hstep : (G.induce ((S.erase x : Finset W) : Set W)).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := hadj
    exact hstep.reachable.trans
      (ih (fun z hz => hsub z (by simp [hz])) (fun z hz => havoid z (by simp [hz])))

-- Lemma B4(a) (strong form: two distinct blocks sharing c cannot reach each other in G - c)
lemma not_reachable_del_of_two_blocks {W : Type} [Fintype W] {G : SimpleGraph W}
    {B₁ B₂ : Finset W} (h₁ : IsBlock G B₁) (h₂ : IsBlock G B₂) (hne : B₁ ≠ B₂)
    {c : W} (hc₁ : c ∈ B₁) (hc₂ : c ∈ B₂)
    {a₀ b₀ : W} (ha₀ : a₀ ∈ B₁.erase c) (hb₀ : b₀ ∈ B₂.erase c) :
    ¬ (G.induce {u : W | u ≠ c}).Reachable
        ⟨a₀, (Finset.mem_erase.mp ha₀).1⟩ ⟨b₀, (Finset.mem_erase.mp hb₀).1⟩ := by
  intro hreach
  have hinter_eq : B₁ ∩ B₂ = {c} := by
    have hsub : {c} ⊆ B₁ ∩ B₂ := Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hc₁, hc₂⟩)
    have hle := block_inter_card_le_one h₁ h₂ hne
    exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hle)).symm
  let P_len : ℕ → Prop := fun k =>
    ∃ (a b : {u : W | u ≠ c}), a.1 ∈ B₁ ∧ b.1 ∈ B₂ ∧
      ∃ p : (G.induce {u : W | u ≠ c}).Walk a b, p.length = k
  have hex : ∃ k, P_len k := by
    obtain ⟨p₀⟩ := hreach
    exact ⟨p₀.length, ⟨a₀, (Finset.mem_erase.mp ha₀).1⟩, ⟨b₀, (Finset.mem_erase.mp hb₀).1⟩,
      (Finset.mem_erase.mp ha₀).2, (Finset.mem_erase.mp hb₀).2, p₀, rfl⟩
  let k₀ := Nat.find hex
  obtain ⟨a, b, haB₁, hbB₂, p₀, hp₀len⟩ := Nat.find_spec hex
  let p := p₀.bypass
  have hp_path : p.IsPath := p₀.bypass_isPath
  have hplen : p.length = k₀ := by
    have hle : p.length ≤ k₀ := le_trans (SimpleGraph.Walk.length_bypass_le_length p₀) (le_of_eq hp₀len)
    have hge : k₀ ≤ p.length := Nat.find_min' hex ⟨a, b, haB₁, hbB₂, p, rfl⟩
    omega
  have hmin : ∀ {u v : {x : W | x ≠ c}}, u.1 ∈ B₁ → v.1 ∈ B₂ →
      ∀ q : (G.induce {x : W | x ≠ c}).Walk u v, k₀ ≤ q.length :=
    fun {u v} hu hv q => Nat.find_min' hex ⟨u, v, hu, hv, q, rfl⟩
  have h_only_a : ∀ v ∈ p.support, v.1 ∈ B₁ → v = a := by
    intro v hv hvB₁
    have hsum : (p.takeUntil v hv).length + (p.dropUntil v hv).length = p.length := by
      rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
    have hge := hmin hvB₁ hbB₂ (p.dropUntil v hv)
    have h0 : (p.takeUntil v hv).length = 0 := by omega
    exact (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
  have h_only_b : ∀ v ∈ p.support, v.1 ∈ B₂ → v = b := by
    intro v hv hvB₂
    have hsum : (p.takeUntil v hv).length + (p.dropUntil v hv).length = p.length := by
      rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
    have hge := hmin haB₁ hvB₂ (p.takeUntil v hv)
    have h0 : (p.dropUntil v hv).length = 0 := by omega
    exact SimpleGraph.Walk.eq_of_length_eq_zero h0
  have hab_ne : a ≠ b := by
    intro hab
    have : a.1 ∈ B₁ ∩ B₂ := Finset.mem_inter.mpr ⟨haB₁, hab ▸ hbB₂⟩
    rw [hinter_eq, Finset.mem_singleton] at this
    exact a.2 this
  let Pset : Finset W := (p.support.map Subtype.val).toFinset
  let S : Finset W := B₁ ∪ B₂ ∪ Pset
  have hPset_sub : ∀ u ∈ p.support, u.1 ∈ S := fun u hu =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩))
  have hB₁S : B₁ ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hB₂S : B₂ ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hSconn : (G.induce (S : Set W)).Connected := by
    have : Nonempty (S : Set W) := ⟨⟨c, hB₁S hc₁⟩⟩
    refine ⟨fun u v => ?_⟩
    have hto : ∀ z : (S : Set W), (G.induce (S : Set W)).Reachable z ⟨c, hB₁S hc₁⟩ := by
      intro ⟨z, hz⟩
      rcases Finset.mem_union.mp hz with hz12 | hzP
      · rcases Finset.mem_union.mp hz12 with hz1 | hz2
        · exact induce_reachable_mono hB₁S hz1 hc₁ (h₁.1.2.1.preconnected ⟨z, hz1⟩ ⟨c, hc₁⟩)
        · exact induce_reachable_mono hB₂S hz2 hc₂ (h₂.1.2.1.preconnected ⟨z, hz2⟩ ⟨c, hc₂⟩)
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzP)
        have hwa : (G.induce (S : Set W)).Reachable ⟨a.1, hB₁S haB₁⟩ ⟨w.1, hPset_sub w hw⟩ := by
          have hlift : ∀ {u₁ v₁ : {t : W | t ≠ c}} (q' : (G.induce {t : W | t ≠ c}).Walk u₁ v₁)
              (hsub : ∀ t ∈ q'.support, t.1 ∈ S),
              (G.induce (S : Set W)).Reachable
                ⟨u₁.1, hsub u₁ q'.start_mem_support⟩
                ⟨v₁.1, hsub v₁ q'.end_mem_support⟩ := by
            intro u₁ v₁ q'
            induction q' with
            | nil => intro _; exact SimpleGraph.Reachable.refl _
            | @cons x₁ y₁ z₁ hadj q'' ih =>
              intro hsub
              have hstep : (G.induce (S : Set W)).Adj ⟨x₁.1, hsub x₁ (by simp)⟩ ⟨y₁.1, hsub y₁ (by simp)⟩ := hadj
              exact hstep.reachable.trans (ih (fun t ht => hsub t (by simp [ht])))
          exact hlift (p.takeUntil w hw)
            (fun t ht => hPset_sub t (SimpleGraph.Walk.support_takeUntil_subset_support p hw ht))
        exact hwa.symm.trans (induce_reachable_mono hB₁S haB₁ hc₁ (h₁.1.2.1.preconnected ⟨a.1, haB₁⟩ ⟨c, hc₁⟩))
    exact (hto u).trans (hto v).symm
  have hSns : IsNonSep G S := by
    refine ⟨le_trans h₁.1.1 (Finset.card_le_card hB₁S), hSconn, ?_⟩
    intro x hxS
    by_cases hxc : x = c
    · subst hxc
      have haS : a.1 ∈ S.erase x := Finset.mem_erase.mpr ⟨a.2, hB₁S haB₁⟩
      have hbS : b.1 ∈ S.erase x := Finset.mem_erase.mpr ⟨b.2, hB₂S hbB₂⟩
      have : Nonempty ((S.erase x : Finset W) : Set W) := ⟨⟨a.1, haS⟩⟩
      have hab_reach : (G.induce ((S.erase x : Finset W) : Set W)).Reachable ⟨a.1, haS⟩ ⟨b.1, hbS⟩ :=
        walk_lift_avoid p hPset_sub (fun u _ => u.2)
      refine ⟨fun u v => ?_⟩
      have hto : ∀ z : ((S.erase x : Finset W) : Set W),
          (G.induce ((S.erase x : Finset W) : Set W)).Reachable z ⟨a.1, haS⟩ := by
        intro ⟨z, hz⟩
        have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
        rcases Finset.mem_union.mp (Finset.mem_erase.mp hz).2 with hz12 | hzP
        · rcases Finset.mem_union.mp hz12 with hz1 | hz2
          · exact induce_reachable_mono (Finset.erase_subset_erase x hB₁S)
              (Finset.mem_erase.mpr ⟨hzx, hz1⟩) (Finset.mem_erase.mpr ⟨a.2, haB₁⟩)
              ((h₁.1.2.2 x hc₁).preconnected ⟨z, Finset.mem_erase.mpr ⟨hzx, hz1⟩⟩
                ⟨a.1, Finset.mem_erase.mpr ⟨a.2, haB₁⟩⟩)
          · have hzb := induce_reachable_mono (Finset.erase_subset_erase x hB₂S)
              (Finset.mem_erase.mpr ⟨hzx, hz2⟩) (Finset.mem_erase.mpr ⟨b.2, hbB₂⟩)
              ((h₂.1.2.2 x hc₂).preconnected ⟨z, Finset.mem_erase.mpr ⟨hzx, hz2⟩⟩
                ⟨b.1, Finset.mem_erase.mpr ⟨b.2, hbB₂⟩⟩)
            exact hzb.trans hab_reach.symm
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzP)
          exact (walk_lift_avoid (p.takeUntil w hw)
            (fun u hu => hPset_sub u (SimpleGraph.Walk.support_takeUntil_subset_support p hw hu))
            (fun u _ => u.2)).symm
      exact (hto u).trans (hto v).symm
    · have hcS : c ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxc, hB₁S hc₁⟩
      have : Nonempty ((S.erase x : Finset W) : Set W) := ⟨⟨c, hcS⟩⟩
      have hB₁_to_c : ∀ z (hz : z ∈ B₁.erase x),
          (G.induce ((S.erase x : Finset W) : Set W)).Reachable
            ⟨z, Finset.erase_subset_erase x hB₁S hz⟩ ⟨c, hcS⟩ := by
        intro z hz
        have hconn1 : (G.induce ((B₁.erase x : Finset W) : Set W)).Connected := by
          by_cases hx1 : x ∈ B₁
          · exact h₁.1.2.2 x hx1
          · rw [Finset.erase_eq_of_notMem hx1]; exact h₁.1.2.1
        exact induce_reachable_mono (Finset.erase_subset_erase x hB₁S) hz
          (Finset.mem_erase.mpr ⟨Ne.symm hxc, hc₁⟩)
          (hconn1.preconnected ⟨z, hz⟩ ⟨c, Finset.mem_erase.mpr ⟨Ne.symm hxc, hc₁⟩⟩)
      have hB₂_to_c : ∀ z (hz : z ∈ B₂.erase x),
          (G.induce ((S.erase x : Finset W) : Set W)).Reachable
            ⟨z, Finset.erase_subset_erase x hB₂S hz⟩ ⟨c, hcS⟩ := by
        intro z hz
        have hconn2 : (G.induce ((B₂.erase x : Finset W) : Set W)).Connected := by
          by_cases hx2 : x ∈ B₂
          · exact h₂.1.2.2 x hx2
          · rw [Finset.erase_eq_of_notMem hx2]; exact h₂.1.2.1
        exact induce_reachable_mono (Finset.erase_subset_erase x hB₂S) hz
          (Finset.mem_erase.mpr ⟨Ne.symm hxc, hc₂⟩)
          (hconn2.preconnected ⟨z, hz⟩ ⟨c, Finset.mem_erase.mpr ⟨Ne.symm hxc, hc₂⟩⟩)
      refine ⟨fun u v => ?_⟩
      have hto : ∀ z : ((S.erase x : Finset W) : Set W),
          (G.induce ((S.erase x : Finset W) : Set W)).Reachable z ⟨c, hcS⟩ := by
        intro ⟨z, hz⟩
        have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
        rcases Finset.mem_union.mp (Finset.mem_erase.mp hz).2 with hz12 | hzP
        · rcases Finset.mem_union.mp hz12 with hz1 | hz2
          · exact hB₁_to_c z (Finset.mem_erase.mpr ⟨hzx, hz1⟩)
          · exact hB₂_to_c z (Finset.mem_erase.mpr ⟨hzx, hz2⟩)
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzP)
          by_cases hleft : ∀ u ∈ (p.takeUntil w hw).support, u.1 ≠ x
          · have hwa := walk_lift_avoid (p.takeUntil w hw)
              (fun u hu => hPset_sub u (SimpleGraph.Walk.support_takeUntil_subset_support p hw hu)) hleft
            exact hwa.symm.trans (hB₁_to_c a.1 (Finset.mem_erase.mpr ⟨hleft a (p.takeUntil w hw).start_mem_support, haB₁⟩))
          · push Not at hleft
            obtain ⟨u₀, hu₀_take, hu₀x⟩ := hleft
            have hright : ∀ u ∈ (p.dropUntil w hw).support, u.1 ≠ x := by
              intro u hu hux
              have hu_eq : u = u₀ := Subtype.ext (hux.trans hu₀x.symm)
              subst hu_eq
              have hnodup : p.support.Nodup := hp_path.support_nodup
              have hspec := SimpleGraph.Walk.take_spec p hw
              have hsupp : p.support = (p.takeUntil w hw).support ++ (p.dropUntil w hw).support.tail := by
                conv_lhs => rw [← hspec]
                exact SimpleGraph.Walk.support_append _ _
              rw [hsupp, List.nodup_append] at hnodup
              have hdrop_cons : (p.dropUntil w hw).support = w :: (p.dropUntil w hw).support.tail := by
                cases hq : p.dropUntil w hw <;> simp
              rw [hdrop_cons, List.mem_cons] at hu
              rcases hu with rfl | hu_tail
              · exact hzx hu₀x
              · exact hnodup.2.2 u hu₀_take u hu_tail rfl
            have hwb := walk_lift_avoid (p.dropUntil w hw)
              (fun u hu => hPset_sub u (SimpleGraph.Walk.support_dropUntil_subset_support p hw hu)) hright
            exact hwb.trans (hB₂_to_c b.1 (Finset.mem_erase.mpr ⟨hright b (p.dropUntil w hw).end_mem_support, hbB₂⟩))
      exact (hto u).trans (hto v).symm
  have hSeq : S = B₁ := h₁.2 S hB₁S hSns
  have hbB₁ : b.1 ∈ B₁ := hSeq ▸ hB₂S hbB₂
  have hb_inter : b.1 ∈ B₁ ∩ B₂ := Finset.mem_inter.mpr ⟨hbB₁, hbB₂⟩
  rw [hinter_eq, Finset.mem_singleton] at hb_inter
  exact b.2 hb_inter

lemma cutVertex_of_mem_two_blocks {W : Type} [Fintype W] {G : SimpleGraph W}
    {B₁ B₂ : Finset W} (h₁ : IsBlock G B₁) (h₂ : IsBlock G B₂) (hne : B₁ ≠ B₂)
    {c : W} (hc₁ : c ∈ B₁) (hc₂ : c ∈ B₂) : CutVertex G c := by
  intro hconn
  have hpos1 : 0 < (B₁.erase c).card := by rw [Finset.card_erase_of_mem hc₁]; have := h₁.1.1; omega
  have hpos2 : 0 < (B₂.erase c).card := by rw [Finset.card_erase_of_mem hc₂]; have := h₂.1.1; omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hpos1
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hpos2
  exact not_reachable_del_of_two_blocks h₁ h₂ hne hc₁ hc₂ ha₀ hb₀
    (hconn.preconnected ⟨a₀, (Finset.mem_erase.mp ha₀).1⟩ ⟨b₀, (Finset.mem_erase.mp hb₀).1⟩)

-- Lemma B4(b)
lemma exists_block_in_delComp {W : Type} [Fintype W] {G : SimpleGraph W}
    (hconn : G.Connected) {c u : W} (huc : u ≠ c) :
    ∃ B : Finset W, IsBlock G B ∧ c ∈ B ∧ B.erase c ⊆ delComp G c u huc := by
  obtain ⟨p⟩ := hconn.preconnected u c
  obtain ⟨s, hs, w, hw, hadj⟩ := walk_crosses (delComp G c u huc : Set W) p
    (self_mem_delComp G c u huc) (not_mem_delComp_self G c u huc)
  have hwc : w = c := by
    by_contra hne
    exact hw (delComp_closed G c u huc hs hadj hne)
  subst hwc
  obtain ⟨B, ⟨hB, hsub⟩, _⟩ := exists_unique_block_of_isNonSep (isNonSep_pair hadj)
  have hsB : s ∈ B := hsub (Finset.mem_insert_self _ _)
  have hcB : w ∈ B := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨B, hB, hcB, ?_⟩
  intro z hz
  have hzw : z ≠ w := (Finset.mem_erase.mp hz).1
  have hsw : s ≠ w := G.ne_of_adj hadj
  obtain ⟨q⟩ := (hB.1.2.2 w hcB).preconnected ⟨s, Finset.mem_erase.mpr ⟨hsw, hsB⟩⟩ ⟨z, hz⟩
  have hreach : (G.induce {t : W | t ≠ w}).Reachable ⟨s, hsw⟩ ⟨z, hzw⟩ := by
    let emb : (G.induce ((B.erase w : Finset W) : Set W)) →g (G.induce {t : W | t ≠ w}) :=
      ⟨fun t => ⟨t.1, (Finset.mem_erase.mp t.2).1⟩, fun h => h⟩
    exact ⟨q.map emb⟩
  obtain ⟨_, hrs⟩ := (mem_delComp G w u huc s).mp hs
  exact (mem_delComp G w u huc z).mpr ⟨hzw, hrs.trans hreach⟩

lemma exists_two_blocks_of_cutVertex {W : Type} [Fintype W] {G : SimpleGraph W}
    (hconn : G.Connected) (hW : 2 ≤ Fintype.card W) {c : W} (hc : CutVertex G c) :
    ∃ B₁ B₂ : Finset W, IsBlock G B₁ ∧ IsBlock G B₂ ∧ B₁ ≠ B₂ ∧ c ∈ B₁ ∧ c ∈ B₂ := by
  have hex : ∃ u₁ u₂ : {z : W | z ≠ c}, ¬ (G.induce {z : W | z ≠ c}).Reachable u₁ u₂ := by
    by_contra hall; push Not at hall
    have hpos : 0 < (Finset.univ.erase c).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
    have : Nonempty {z : W | z ≠ c} := ⟨⟨w₀, (Finset.mem_erase.mp hw₀).1⟩⟩
    exact hc ⟨hall⟩
  obtain ⟨u₁, u₂, hnr⟩ := hex
  obtain ⟨B₁, hB₁, hc₁, hsub₁⟩ := exists_block_in_delComp hconn u₁.2
  obtain ⟨B₂, hB₂, hc₂, hsub₂⟩ := exists_block_in_delComp hconn u₂.2
  refine ⟨B₁, B₂, hB₁, hB₂, ?_, hc₁, hc₂⟩
  intro heq
  subst heq
  have hpos : 0 < (B₁.erase c).card := by rw [Finset.card_erase_of_mem hc₁]; have := hB₁.1.1; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨_, hr₁⟩ := (mem_delComp G c u₁.1 u₁.2 x).mp (hsub₁ hx)
  obtain ⟨_, hr₂⟩ := (mem_delComp G c u₂.1 u₂.2 x).mp (hsub₂ hx)
  exact hnr (hr₁.trans hr₂.symm)

-- Lemma B4(c)
lemma exists_unique_block_of_nonCut {W : Type} [Fintype W] {G : SimpleGraph W}
    (hconn : G.Connected) (hW : 2 ≤ Fintype.card W) {x : W} (hx : ¬ CutVertex G x) :
    ∃! B : Finset W, IsBlock G B ∧ x ∈ B := by
  have hpos : 0 < (Finset.univ.erase x).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  obtain ⟨p⟩ := hconn.preconnected x y
  cases p with
  | nil => exact absurd rfl (Finset.mem_erase.mp hy).1.symm
  | @cons _ z _ hxz _ =>
    obtain ⟨B, ⟨hB, hsub⟩, _⟩ := exists_unique_block_of_isNonSep (isNonSep_pair hxz)
    refine ⟨B, ⟨hB, hsub (Finset.mem_insert_self _ _)⟩, ?_⟩
    rintro B' ⟨hB', hxB'⟩
    by_contra hne
    exact hx (cutVertex_of_mem_two_blocks hB' hB hne hxB' (hsub (Finset.mem_insert_self _ _)))

lemma adj_mem_block_of_nonCut {W : Type} [Fintype W] {G : SimpleGraph W}
    {B : Finset W} (hB : IsBlock G B) {x : W} (hxB : x ∈ B) (hx : ¬ CutVertex G x)
    {y : W} (hxy : G.Adj x y) : y ∈ B := by
  obtain ⟨B', ⟨hB', hsub⟩, _⟩ := exists_unique_block_of_isNonSep (isNonSep_pair hxy)
  have hxB' : x ∈ B' := hsub (Finset.mem_insert_self _ _)
  have hyB' : y ∈ B' := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  by_cases heq : B' = B
  · exact heq ▸ hyB'
  · exact absurd (cutVertex_of_mem_two_blocks hB' hB heq hxB' hxB) hx

lemma exists_cutVertex_in_block {W : Type} [Fintype W] {G : SimpleGraph W}
    (hconn : G.Connected) (hsep : ∃ c : W, CutVertex G c) {B : Finset W} (hB : IsBlock G B) :
    ∃ c ∈ B, CutVertex G c := by
  have hlt : B.card < Fintype.card W := block_card_lt_card hsep hB
  have hcomp : (Finset.univ \ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    simp at this; omega
  obtain ⟨y, hy⟩ := hcomp
  obtain ⟨x, hxB⟩ := Finset.card_pos.mp (by have := hB.1.1; omega : 0 < B.card)
  obtain ⟨p⟩ := hconn.preconnected x y
  obtain ⟨s, hsB, w, hwB, hadj⟩ := walk_crosses (B : Set W) p hxB (Finset.mem_sdiff.mp hy).2
  refine ⟨s, hsB, ?_⟩
  by_contra hnc
  exact hwB (adj_mem_block_of_nonCut hB hsB hnc hadj)

-- Lemma B4(e)
lemma delComp_eq_of_isEndBlock {W : Type} [Fintype W] {G : SimpleGraph W}
    {B : Finset W} {c : W} (hEB : IsEndBlock G B c) {u : W} (hu : u ∈ B.erase c) :
    delComp G c u (Finset.mem_erase.mp hu).1 = B.erase c := by
  have huc : u ≠ c := (Finset.mem_erase.mp hu).1
  ext z
  constructor
  · intro hz
    by_contra hzB
    obtain ⟨hzc, ⟨p⟩⟩ := (mem_delComp G c u huc z).mp hz
    let pG : G.Walk u z := p.map (SimpleGraph.Embedding.induce _).toHom
    have hnotc : ∀ t ∈ pG.support, t ≠ c := by
      intro t ht
      have hsupp : pG.support = p.support.map Subtype.val := SimpleGraph.Walk.support_map _ p
      rw [hsupp] at ht
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp ht
      exact w.2
    have hcross : ∀ {a b : W} (q : G.Walk a b), (∀ t ∈ q.support, t ≠ c) →
        a ∈ B.erase c → b ∉ B.erase c → ∃ s ∈ B.erase c, ∃ w ∉ B.erase c, w ≠ c ∧ G.Adj s w := by
      intro a b q
      induction q with
      | nil => intro _ ha hb; exact absurd ha hb
      | @cons x y z hadj q' ih =>
        intro hnc hxB hzB'
        by_cases hy : y ∈ B.erase c
        · exact ih (fun t ht => hnc t (by simp [ht])) hy hzB'
        · exact ⟨x, hxB, y, hy, hnc y (by simp), hadj⟩
    obtain ⟨s, hs, w, hw, hwc, hadj⟩ := hcross pG hnotc hu hzB
    have hsnc : ¬ CutVertex G s := fun hcut => (Finset.mem_erase.mp hs).1 (hEB.2.2.2 s (Finset.mem_erase.mp hs).2 hcut)
    have hwB : w ∈ B := adj_mem_block_of_nonCut hEB.1 (Finset.mem_erase.mp hs).2 hsnc hadj
    exact hw (Finset.mem_erase.mpr ⟨hwc, hwB⟩)
  · intro hz
    have hzc : z ≠ c := (Finset.mem_erase.mp hz).1
    obtain ⟨q⟩ := (hEB.1.1.2.2 c hEB.2.1).preconnected ⟨u, hu⟩ ⟨z, hz⟩
    let emb : (G.induce ((B.erase c : Finset W) : Set W)) →g (G.induce {t : W | t ≠ c}) :=
      ⟨fun t => ⟨t.1, (Finset.mem_erase.mp t.2).1⟩, fun h => h⟩
    exact (mem_delComp G c u huc z).mpr ⟨hzc, ⟨q.map emb⟩⟩

lemma isEndBlock_of_delComp_no_cut {W : Type} [Fintype W] {G : SimpleGraph W}
    (hconn : G.Connected) {c u : W} (hc : CutVertex G c) (huc : u ≠ c)
    (hno : ∀ x ∈ delComp G c u huc, ¬ CutVertex G x) :
    IsEndBlock G (insert c (delComp G c u huc)) c := by
  obtain ⟨B, hB, hcB, hsub⟩ := exists_block_in_delComp hconn huc
  have hBeq : B = insert c (delComp G c u huc) := by
    apply Finset.Subset.antisymm
    · intro x hx
      by_cases hxc : x = c
      · rw [hxc]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hsub (Finset.mem_erase.mpr ⟨hxc, hx⟩))
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxc | hxK
      · exact hxc.symm ▸ hcB
      · by_contra hxB
        have hpos : 0 < (B.erase c).card := by rw [Finset.card_erase_of_mem hcB]; have := hB.1.1; omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        have haK : a ∈ delComp G c u huc := hsub ha
        obtain ⟨p⟩ := (delComp_connected G c u huc).preconnected ⟨a, haK⟩ ⟨x, hxK⟩
        have hcross : ∃ s ∈ B.erase c, ∃ w ∈ delComp G c u huc, w ∉ B ∧ G.Adj s w := by
          have : ∀ {y z : (delComp G c u huc : Set W)} (q : (G.induce (delComp G c u huc : Set W)).Walk y z),
              y.1 ∈ B → z.1 ∉ B → ∃ s ∈ B.erase c, ∃ w ∈ delComp G c u huc, w ∉ B ∧ G.Adj s w := by
            intro y z q
            induction q with
            | nil => intro hy hz; exact absurd hy hz
            | @cons x₁ y₁ z₁ hadj q' ih =>
              intro hx₁B hz₁B
              by_cases hy₁B : y₁.1 ∈ B
              · exact ih hy₁B hz₁B
              · have hx₁c : x₁.1 ≠ c := ne_of_mem_delComp x₁.2
                exact ⟨x₁.1, Finset.mem_erase.mpr ⟨hx₁c, hx₁B⟩, y₁.1, y₁.2, hy₁B, hadj⟩
          exact this p (Finset.mem_erase.mp ha).2 hxB
        obtain ⟨s, hs, w, hwK, hwB, hadj⟩ := hcross
        have hsK : s ∈ delComp G c u huc := hsub hs
        exact hwB (adj_mem_block_of_nonCut hB (Finset.mem_erase.mp hs).2 (hno s hsK) hadj)
  rw [← hBeq]
  refine ⟨hB, hcB, hc, ?_⟩
  intro x hx hcutx
  by_cases hxc : x = c
  · exact hxc
  · exact absurd hcutx (hno x (hsub (Finset.mem_erase.mpr ⟨hxc, hx⟩)))

-- Section 4: minCompSize, Block Multiset Matching, B(x) Size, SmallComps & Pruned

noncomputable def compSizes {W : Type} [Fintype W] (G : SimpleGraph W) : Finset ℕ :=
  (Finset.univ.filter fun p : W × W => CutVertex G p.1 ∧ p.2 ≠ p.1).image
    fun p => if h : p.2 ≠ p.1 then (delComp G p.1 p.2 h).card else 0

lemma mem_compSizes {W : Type} [Fintype W] (G : SimpleGraph W) (k : ℕ) :
    k ∈ compSizes G ↔
      ∃ c u : W, ∃ huc : u ≠ c, CutVertex G c ∧ (delComp G c u huc).card = k := by
  simp only [compSizes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨c, u, ⟨hc, huc⟩, hcard⟩
    rw [dif_pos huc] at hcard
    exact ⟨c, u, huc, hc, hcard⟩
  · rintro ⟨c, u, huc, hc, hcard⟩
    exact ⟨c, u, ⟨hc, huc⟩, by rw [dif_pos huc]; exact hcard⟩

lemma compSizes_nonempty {W : Type} [Fintype W] {G : SimpleGraph W}
    (hsep : ∃ c : W, CutVertex G c) (hW : 2 ≤ Fintype.card W) : (compSizes G).Nonempty := by
  obtain ⟨c, hc⟩ := hsep
  have hpos : 0 < (Finset.univ.erase c).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨_, (mem_compSizes G _).mpr ⟨c, u, (Finset.mem_erase.mp hu).1, hc, rfl⟩⟩

noncomputable def minCompSize {W : Type} [Fintype W] (G : SimpleGraph W) : ℕ :=
  if h : (compSizes G).Nonempty then (compSizes G).min' h else 0

lemma minCompSize_le {W : Type} [Fintype W] {G : SimpleGraph W}
    {c u : W} (hc : CutVertex G c) (huc : u ≠ c) :
    minCompSize G ≤ (delComp G c u huc).card := by
  have hmem : (delComp G c u huc).card ∈ compSizes G :=
    (mem_compSizes G _).mpr ⟨c, u, huc, hc, rfl⟩
  have hne : (compSizes G).Nonempty := ⟨_, hmem⟩
  simp only [minCompSize, dif_pos hne]
  exact Finset.min'_le _ _ hmem

lemma exists_delComp_eq_minCompSize {W : Type} [Fintype W] {G : SimpleGraph W}
    (hsep : ∃ c : W, CutVertex G c) (hW : 2 ≤ Fintype.card W) :
    ∃ c u : W, ∃ huc : u ≠ c, CutVertex G c ∧ (delComp G c u huc).card = minCompSize G := by
  have hne : (compSizes G).Nonempty := compSizes_nonempty hsep hW
  have hmem : minCompSize G ∈ compSizes G := by
    simp only [minCompSize, dif_pos hne]
    exact Finset.min'_mem _ hne
  exact (mem_compSizes G _).mp hmem

lemma two_le_delComp_card {W : Type} [Fintype W] {G : SimpleGraph W}
    (hdeg : ∀ v : W, 2 ≤ (G.neighborSet v).ncard) {c u : W} (huc : u ≠ c) :
    2 ≤ (delComp G c u huc).card := by
  have hpos : 0 < (delComp G c u huc).card := Finset.card_pos.mpr ⟨u, self_mem_delComp G c u huc⟩
  by_contra hlt
  have h1 : (delComp G c u huc).card = 1 := by omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
  have huz : u = z := Finset.mem_singleton.mp (hz ▸ self_mem_delComp G c u huc)
  subst huz
  have hsub : G.neighborSet u ⊆ {c} := by
    intro w hw
    by_contra hwc
    have hwK : w ∈ delComp G c u huc := delComp_closed G c u huc (self_mem_delComp G c u huc) hw hwc
    rw [hz, Finset.mem_singleton] at hwK
    exact G.ne_of_adj hw hwK.symm
  have hle : (G.neighborSet u).ncard ≤ 1 := by
    calc (G.neighborSet u).ncard ≤ ({c} : Set W).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = 1 := Set.ncard_singleton c
  have := hdeg u; omega

lemma two_le_minCompSize {W : Type} [Fintype W] {G : SimpleGraph W}
    (hsep : ∃ c : W, CutVertex G c) (hW : 2 ≤ Fintype.card W)
    (hdeg : ∀ v : W, 2 ≤ (G.neighborSet v).ncard) : 2 ≤ minCompSize G := by
  obtain ⟨c, u, huc, _, hcard⟩ := exists_delComp_eq_minCompSize hsep hW
  rw [← hcard]
  exact two_le_delComp_card hdeg huc

lemma delComp_card_eq_of_delIso {V : Type} [Fintype V] {G H : SimpleGraph V}
    {c c' : V} (φ : (G.induce {u : V | u ≠ c}) ≃g (H.induce {u : V | u ≠ c'}))
    (u : V) (huc : u ≠ c) :
    (delComp G c u huc).card = (delComp H c' (φ ⟨u, huc⟩).1 (φ ⟨u, huc⟩).2).card := by
  have h1 : (delComp G c u huc).card =
      (Finset.univ.filter fun w : {z : V | z ≠ c} =>
        (G.induce {z : V | z ≠ c}).Reachable ⟨u, huc⟩ w).card := by
    unfold delComp
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have h2 : (delComp H c' (φ ⟨u, huc⟩).1 (φ ⟨u, huc⟩).2).card =
      (Finset.univ.filter fun w : {z : V | z ≠ c'} =>
        (H.induce {z : V | z ≠ c'}).Reachable (φ ⟨u, huc⟩) w).card := by
    unfold delComp
    exact Finset.card_image_of_injective _ Subtype.val_injective
  rw [h1, h2]
  apply Finset.card_bij (fun w _ => φ w)
  · intro w hw
    obtain ⟨p⟩ := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.map φ.toHom⟩⟩
  · intro w₁ _ w₂ _ h; exact φ.injective h
  · intro w hw
    obtain ⟨q⟩ := (Finset.mem_filter.mp hw).2
    refine ⟨φ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply w⟩
    have q' := q.map φ.symm.toHom
    have hstart : φ.symm.toHom (φ ⟨u, huc⟩) = ⟨u, huc⟩ := φ.symm_apply_apply _
    rw [hstart] at q'
    exact ⟨q'⟩

lemma minCompSize_eq_of_sameDeck {V : Type} [Fintype V] {G H : SimpleGraph V}
    (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v}))) :
    minCompSize G = minCompSize H := by
  have hcs : compSizes G = compSizes H := by
    ext k
    simp only [mem_compSizes]
    constructor
    · rintro ⟨c, u, huc, hc, rfl⟩
      obtain ⟨φ⟩ := hσ c
      exact ⟨σ c, (φ ⟨u, huc⟩).1, (φ ⟨u, huc⟩).2, (cutVertex_iff_of_sameDeck σ hσ c).mp hc,
        (delComp_card_eq_of_delIso φ u huc).symm⟩
    · rintro ⟨c', u', huc', hc', rfl⟩
      obtain ⟨φ⟩ := hσ (σ.symm c')
      have hsc : σ (σ.symm c') = c' := σ.apply_symm_apply c'
      let φ' : (H.induce {u : V | u ≠ c'}) ≃g (G.induce {u : V | u ≠ σ.symm c'}) :=
        (hsc ▸ φ).symm
      exact ⟨σ.symm c', (φ' ⟨u', huc'⟩).1, (φ' ⟨u', huc'⟩).2,
        (cutVertex_iff_of_sameDeck σ hσ (σ.symm c')).mpr (hsc.symm ▸ hc'),
        (delComp_card_eq_of_delIso φ' u' huc').symm⟩
  simp only [minCompSize, hcs]

lemma isEndBlock_of_minCompSize {W : Type} [Fintype W] {G : SimpleGraph W}
    (hconn : G.Connected) {c u : W} (hc : CutVertex G c) (huc : u ≠ c)
    (hmin : (delComp G c u huc).card = minCompSize G) :
    IsEndBlock G (insert c (delComp G c u huc)) c := by
  apply isEndBlock_of_delComp_no_cut hconn hc huc
  intro c' hc'K hcut'
  have hc'c : c' ≠ c := fun h => not_mem_delComp_self G c u huc (h ▸ hc'K)
  let K := delComp G c u huc
  let R : Finset W := Finset.univ \ K
  have hcR : c ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, not_mem_delComp_self G c u huc⟩
  have hRbd : ∀ a ∈ (R : Set W), ∀ b ∉ (R : Set W), G.Adj a b → a = c := by
    intro a ha b hb hab
    by_contra hac
    have hbK : b ∈ K := by
      by_contra hnb; exact hb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb⟩)
    exact (Finset.mem_sdiff.mp ha).2 (delComp_closed G c u huc hbK hab.symm hac)
  have hRsub : R ⊆ delComp G c' c hc'c.symm := by
    intro z hzR
    have hzc' : z ≠ c' := fun h => (Finset.mem_sdiff.mp hzR).2 (h ▸ hc'K)
    obtain ⟨p⟩ := reachable_induce_of_boundary (R : Set W) c hRbd hcR hzR (hconn.preconnected c z)
    let emb : (G.induce (R : Set W)) →g (G.induce {t : W | t ≠ c'}) :=
      ⟨fun t => ⟨t.1, fun h => (Finset.mem_sdiff.mp t.2).2 (h ▸ hc'K)⟩, fun h => h⟩
    exact (mem_delComp G c' c hc'c.symm z).mpr ⟨hzc', ⟨p.map emb⟩⟩
  have hex_out : ∃ w : W, ∃ hwc' : w ≠ c', w ∉ delComp G c' c hc'c.symm := by
    by_contra hall; push Not at hall
    have : Nonempty {t : W | t ≠ c'} := ⟨⟨c, hc'c.symm⟩⟩
    apply hcut'
    refine ⟨fun a b => ?_⟩
    obtain ⟨_, hra⟩ := (mem_delComp G c' c hc'c.symm a.1).mp (hall a.1 a.2)
    obtain ⟨_, hrb⟩ := (mem_delComp G c' c hc'c.symm b.1).mp (hall b.1 b.2)
    exact hra.symm.trans hrb
  obtain ⟨w, hwc', hw_out⟩ := hex_out
  have hLsub : delComp G c' w hwc' ⊆ K.erase c' := by
    intro z hz
    have hzc' : z ≠ c' := fun h => not_mem_delComp_self G c' w hwc' (h ▸ hz)
    refine Finset.mem_erase.mpr ⟨hzc', ?_⟩
    by_contra hzK
    have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzK⟩
    have hzC : z ∈ delComp G c' c hc'c.symm := hRsub hzR
    have heq := delComp_eq_of_mem G c' c z hc'c.symm hzc' hzC
    have heq2 := delComp_eq_of_mem G c' w z hwc' hzc' hz
    exact hw_out (heq ▸ heq2 ▸ self_mem_delComp G c' w hwc')
  have hKcard : K.card = minCompSize G := hmin
  have hle1 : minCompSize G ≤ (delComp G c' w hwc').card := minCompSize_le hcut' hwc'
  have hle2 : (delComp G c' w hwc').card ≤ (K.erase c').card := Finset.card_le_card hLsub
  have hlt : (K.erase c').card < K.card := Finset.card_erase_lt_of_mem hc'K
  omega

lemma exists_minEndBlock {W : Type} [Fintype W] {G : SimpleGraph W}
    (hconn : G.Connected) (hsep : ∃ c : W, CutVertex G c) (hW : 2 ≤ Fintype.card W) :
    ∃ B : Finset W, ∃ c : W, IsEndBlock G B c ∧ B.card = minCompSize G + 1 := by
  obtain ⟨c, u, huc, hc, hcard⟩ := exists_delComp_eq_minCompSize hsep hW
  refine ⟨insert c (delComp G c u huc), c, isEndBlock_of_minCompSize hconn hc huc hcard, ?_⟩
  rw [Finset.card_insert_of_notMem (not_mem_delComp_self G c u huc), hcard]

lemma minCompSize_add_one_le_of_isEndBlock {W : Type} [Fintype W] {G : SimpleGraph W}
    {B : Finset W} {c : W} (hEB : IsEndBlock G B c) :
    minCompSize G + 1 ≤ B.card := by
  have hpos : 0 < (B.erase c).card := by rw [Finset.card_erase_of_mem hEB.2.1]; have := hEB.1.1.1; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  have hle := minCompSize_le hEB.2.2.1 (Finset.mem_erase.mp hu).1
  rw [delComp_eq_of_isEndBlock hEB hu, Finset.card_erase_of_mem hEB.2.1] at hle
  have := hEB.1.1.1; omega

-- Block Multiset Matching (Lemma M1)

noncomputable def blocksFinset {W : Type} [Fintype W] (G : SimpleGraph W) : Finset (Finset W) :=
  Finset.univ.filter fun B : Finset W => IsBlock G B

lemma induced_count_decomp_blocks {V U : Type} [Fintype V] [Fintype U]
    (G : SimpleGraph V) (F : SimpleGraph U) (hFns : IsNonSep F Finset.univ)
    (k : ℕ) (hk : Fintype.card U = k) :
    (Finset.univ.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card =
      ((blocksFinset G).filter fun B : Finset V => B.card = k ∧ Nonempty ((G.induce (B : Set V)) ≃g F)).card +
      ∑ B ∈ (blocksFinset G).filter (fun B => k < B.card),
        (B.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card := by
  have hpart :
      (Finset.univ.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)) =
      ((blocksFinset G).filter fun B : Finset V => k ≤ B.card).biUnion fun B =>
        B.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powerset, blocksFinset]
    constructor
    · rintro ⟨e⟩
      have hSns : IsNonSep G S := (isNonSep_of_induce_iso e).mpr hFns
      have hSc : S.card = k := (induce_iso_card_eq ⟨e⟩).trans hk
      obtain ⟨B, ⟨hB, hSB⟩, _⟩ := exists_unique_block_of_isNonSep hSns
      exact ⟨B, ⟨hB, hSc ▸ Finset.card_le_card hSB⟩, hSB, ⟨e⟩⟩
    · rintro ⟨_, _, _, h⟩; exact h
  have hdisj : Set.PairwiseDisjoint
      (((blocksFinset G).filter fun B : Finset V => k ≤ B.card) : Set (Finset V))
      (fun B => B.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)) := by
    intro B₁ hB₁ B₂ hB₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    obtain ⟨hSB₁, ⟨e⟩⟩ := Finset.mem_filter.mp hS₁
    obtain ⟨hSB₂, _⟩ := Finset.mem_filter.mp hS₂
    have hSns : IsNonSep G S := (isNonSep_of_induce_iso e).mpr hFns
    obtain ⟨B₀, _, huniq⟩ := exists_unique_block_of_isNonSep hSns
    have h1 : B₁ = B₀ := huniq B₁ ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hB₁).1).2, Finset.mem_powerset.mp hSB₁⟩
    have h2 : B₂ = B₀ := huniq B₂ ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hB₂).1).2, Finset.mem_powerset.mp hSB₂⟩
    exact hne (h1.trans h2.symm)
  rw [hpart, Finset.card_biUnion hdisj]
  have hsplit : (blocksFinset G).filter (fun B => k ≤ B.card) =
      ((blocksFinset G).filter fun B => B.card = k) ∪ ((blocksFinset G).filter fun B => k < B.card) := by
    ext B; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : B.card = k
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  have hdisj_s : Disjoint ((blocksFinset G).filter fun B => B.card = k)
      ((blocksFinset G).filter fun B => k < B.card) := by
    rw [Finset.disjoint_left]; intro B h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  rw [hsplit, Finset.sum_union hdisj_s]
  congr 1
  rw [Finset.card_filter]
  have hsum_eq : ∑ B ∈ (blocksFinset G).filter (fun B => B.card = k),
      (B.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card =
      ∑ B ∈ (blocksFinset G).filter (fun B => B.card = k),
        if Nonempty ((G.induce (B : Set V)) ≃g F) then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro B hB
    have hBk : B.card = k := (Finset.mem_filter.mp hB).2
    by_cases hBF : Nonempty ((G.induce (B : Set V)) ≃g F)
    · rw [if_pos hBF]
      have hsing : (B.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)) = {B} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · rintro ⟨hSB, hSF⟩
          have hSc : S.card = k := (induce_iso_card_eq hSF).trans hk
          exact Finset.eq_of_subset_of_card_le hSB (by omega)
        · rintro rfl; exact ⟨Finset.Subset.refl _, hBF⟩
      rw [hsing, Finset.card_singleton]
    · rw [if_neg hBF]
      have hemp : (B.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        obtain ⟨hSB, hSF⟩ := Finset.mem_filter.mp hS
        have hSc : S.card = k := (induce_iso_card_eq hSF).trans hk
        have hSeq : S = B := Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp hSB) (by omega)
        exact hBF (hSeq ▸ hSF)
      rw [hemp, Finset.card_empty]
  rw [hsum_eq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro B _
  by_cases h1 : B.card = k <;> by_cases h2 : Nonempty ((G.induce (B : Set V)) ≃g F) <;> simp [h1, h2]

lemma blocks_iso_equiv_ge {V : Type} [Fintype V]
    (G H : SimpleGraph V) (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    (hsepG : ∃ c : V, CutVertex G c) (hsepH : ∃ c : V, CutVertex H c) :
    ∀ d : ℕ, ∀ k : ℕ, k + d = Fintype.card V →
      (∀ (U : Type) [Fintype U] (F : SimpleGraph U), Fintype.card U = k → IsNonSep F Finset.univ →
        ((blocksFinset G).filter fun B : Finset V => B.card = k ∧ Nonempty ((G.induce (B : Set V)) ≃g F)).card =
        ((blocksFinset H).filter fun B : Finset V => B.card = k ∧ Nonempty ((H.induce (B : Set V)) ≃g F)).card) ∧
      (∃ e : {B : Finset V // B ∈ (blocksFinset G).filter (fun B : Finset V => k ≤ B.card)} ≃
             {B : Finset V // B ∈ (blocksFinset H).filter (fun B : Finset V => k ≤ B.card)},
        ∀ B, Nonempty ((G.induce (B.1 : Set V)) ≃g (H.induce ((e B).1 : Set V))))
  | 0, k, hk => by
      have hkge : Fintype.card V ≤ k := by omega
      have hGe : (blocksFinset G).filter (fun B : Finset V => k ≤ B.card) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro B hB
        have hlt := block_card_lt_card hsepG (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
        have hle := (Finset.mem_filter.mp hB).2; omega
      have hHe : (blocksFinset H).filter (fun B : Finset V => k ≤ B.card) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro B hB
        have hlt := block_card_lt_card hsepH (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
        have hle := (Finset.mem_filter.mp hB).2; omega
      refine ⟨?_, ?_⟩
      · intro U _ F _ _
        have h1 : (blocksFinset G).filter (fun B : Finset V => B.card = k ∧ Nonempty ((G.induce (B : Set V)) ≃g F)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro B hB
          have hlt := block_card_lt_card hsepG (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
          have heq := (Finset.mem_filter.mp hB).2.1; omega
        have h2 : (blocksFinset H).filter (fun B : Finset V => B.card = k ∧ Nonempty ((H.induce (B : Set V)) ≃g F)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro B hB
          have hlt := block_card_lt_card hsepH (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
          have heq := (Finset.mem_filter.mp hB).2.1; omega
        rw [h1, h2]
      · rw [hGe, hHe]
        exact ⟨⟨fun B => absurd B.2 (Finset.notMem_empty _), fun B => absurd B.2 (Finset.notMem_empty _),
          fun B => absurd B.2 (Finset.notMem_empty _), fun B => absurd B.2 (Finset.notMem_empty _)⟩,
          fun B => absurd B.2 (Finset.notMem_empty _)⟩
  | d + 1, k, hk => by
      have ih := blocks_iso_equiv_ge G H σ hσ hsepG hsepH d (k + 1) (by omega)
      obtain ⟨_, egt, hegt⟩ := ih
      have hcount_k : ∀ (U : Type) [Fintype U] (F : SimpleGraph U), Fintype.card U = k → IsNonSep F Finset.univ →
          ((blocksFinset G).filter fun B : Finset V => B.card = k ∧ Nonempty ((G.induce (B : Set V)) ≃g F)).card =
          ((blocksFinset H).filter fun B : Finset V => B.card = k ∧ Nonempty ((H.induce (B : Set V)) ≃g F)).card := by
        intro U _ F hUk hFns
        have hkelly := kelly_induced_count G H σ hσ F (by omega)
        rw [induced_count_decomp_blocks G F hFns k hUk,
            induced_count_decomp_blocks H F hFns k hUk] at hkelly
        have hgt_eq :
            (∑ B ∈ (blocksFinset G).filter (fun B : Finset V => k < B.card),
              (B.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card) =
            ∑ B ∈ (blocksFinset H).filter (fun B : Finset V => k < B.card),
              (B.powerset.filter fun S : Finset V => Nonempty ((H.induce (S : Set V)) ≃g F)).card := by
          have hGeq : (blocksFinset G).filter (fun B : Finset V => k < B.card) =
              (blocksFinset G).filter (fun B : Finset V => k + 1 ≤ B.card) := by
            ext B; simp only [Finset.mem_filter]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
          have hHeq : (blocksFinset H).filter (fun B : Finset V => k < B.card) =
              (blocksFinset H).filter (fun B : Finset V => k + 1 ≤ B.card) := by
            ext B; simp only [Finset.mem_filter]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
          rw [hGeq, hHeq, ← Finset.sum_attach ((blocksFinset G).filter (fun B : Finset V => k + 1 ≤ B.card)),
              ← Finset.sum_attach ((blocksFinset H).filter (fun B : Finset V => k + 1 ≤ B.card))]
          calc
            ∑ B : {B : Finset V // B ∈ (blocksFinset G).filter (fun B : Finset V => k + 1 ≤ B.card)},
                (B.1.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card
                = ∑ B : {B : Finset V // B ∈ (blocksFinset G).filter (fun B : Finset V => k + 1 ≤ B.card)},
                    ((egt B).1.powerset.filter fun S : Finset V => Nonempty ((H.induce (S : Set V)) ≃g F)).card := by
                  apply Finset.sum_congr rfl; intro B _
                  obtain ⟨φ⟩ := hegt B
                  exact induced_count_eq_of_iso φ
            _ = ∑ B : {B : Finset V // B ∈ (blocksFinset H).filter (fun B : Finset V => k + 1 ≤ B.card)},
                  (B.1.powerset.filter fun S : Finset V => Nonempty ((H.induce (S : Set V)) ≃g F)).card :=
                  Equiv.sum_comp egt (fun B => (B.1.powerset.filter fun S : Finset V =>
                    Nonempty ((H.induce (S : Set V)) ≃g F)).card)
        omega
      refine ⟨hcount_k, ?_⟩
      let Pk := (blocksFinset G).filter (fun B : Finset V => B.card = k)
      let Qk := (blocksFinset H).filter (fun B : Finset V => B.card = k)
      have heq_P : ∀ C₀ ∈ Pk,
          (Pk.filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (G.induce (C₀ : Set V)))).card =
          (Qk.filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₀ : Set V)))).card := by
        intro C₀ hC₀
        have hC₀b : IsBlock G C₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hC₀).1).2
        have hC₀k : C₀.card = k := (Finset.mem_filter.mp hC₀).2
        have hns : IsNonSep (G.induce (C₀ : Set V)) Finset.univ := isNonSep_induce_iff.mp hC₀b.1
        have h := hcount_k (C₀ : Set V) (G.induce (C₀ : Set V)) (by simpa using hC₀k) hns
        simpa only [Pk, Qk, Finset.filter_filter] using h
      have heq_Q : ∀ D₀ ∈ Qk,
          (Pk.filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (H.induce (D₀ : Set V)))).card =
          (Qk.filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₀ : Set V)))).card := by
        intro D₀ hD₀
        have hD₀b : IsBlock H D₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hD₀).1).2
        have hD₀k : D₀.card = k := (Finset.mem_filter.mp hD₀).2
        have hns : IsNonSep (H.induce (D₀ : Set V)) Finset.univ := isNonSep_induce_iff.mp hD₀b.1
        have h := hcount_k (D₀ : Set V) (H.induce (D₀ : Set V)) (by simpa using hD₀k) hns
        simpa only [Pk, Qk, Finset.filter_filter] using h
      obtain ⟨ek, hek⟩ := exists_iso_equiv_finset G H Pk.card Pk Qk rfl heq_P heq_Q
      let Pge := (blocksFinset G).filter (fun B : Finset V => k ≤ B.card)
      let Qge := (blocksFinset H).filter (fun B : Finset V => k ≤ B.card)
      let e : {B : Finset V // B ∈ Pge} ≃ {B : Finset V // B ∈ Qge} :=
        { toFun := fun B =>
            if hB : B.1.card = k then
              let res := ek ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hB⟩⟩
              ⟨res.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp res.2).1, by
                have := (Finset.mem_filter.mp res.2).2; omega⟩⟩
            else
              let res := egt ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, by
                have := (Finset.mem_filter.mp B.2).2; omega⟩⟩
              ⟨res.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp res.2).1, by
                have := (Finset.mem_filter.mp res.2).2; omega⟩⟩
          invFun := fun B =>
            if hB : B.1.card = k then
              let res := ek.symm ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hB⟩⟩
              ⟨res.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp res.2).1, by
                have := (Finset.mem_filter.mp res.2).2; omega⟩⟩
            else
              let res := egt.symm ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, by
                have := (Finset.mem_filter.mp B.2).2; omega⟩⟩
              ⟨res.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp res.2).1, by
                have := (Finset.mem_filter.mp res.2).2; omega⟩⟩
          left_inv := fun B => by
            by_cases hB : B.1.card = k
            · simp only [dif_pos hB]
              have hresk : (ek ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hB⟩⟩).1.card = k :=
                (Finset.mem_filter.mp (ek ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hB⟩⟩).2).2
              simp only [dif_pos hresk]
              apply Subtype.ext; dsimp only
              exact congrArg Subtype.val (ek.symm_apply_apply ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hB⟩⟩)
            · simp only [dif_neg hB]
              have hBgt : k + 1 ≤ B.1.card := by have := (Finset.mem_filter.mp B.2).2; omega
              have hresgt : (egt ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hBgt⟩⟩).1.card ≠ k := by
                have := (Finset.mem_filter.mp (egt ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hBgt⟩⟩).2).2; omega
              simp only [dif_neg hresgt]
              apply Subtype.ext; dsimp only
              exact congrArg Subtype.val (egt.symm_apply_apply ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hBgt⟩⟩)
          right_inv := fun B => by
            by_cases hB : B.1.card = k
            · simp only [dif_pos hB]
              have hresk : (ek.symm ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hB⟩⟩).1.card = k :=
                (Finset.mem_filter.mp (ek.symm ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hB⟩⟩).2).2
              simp only [dif_pos hresk]
              apply Subtype.ext; dsimp only
              exact congrArg Subtype.val (ek.apply_symm_apply ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hB⟩⟩)
            · simp only [dif_neg hB]
              have hBgt : k + 1 ≤ B.1.card := by have := (Finset.mem_filter.mp B.2).2; omega
              have hresgt : (egt.symm ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hBgt⟩⟩).1.card ≠ k := by
                have := (Finset.mem_filter.mp (egt.symm ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hBgt⟩⟩).2).2; omega
              simp only [dif_neg hresgt]
              apply Subtype.ext; dsimp only
              exact congrArg Subtype.val (egt.apply_symm_apply ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hBgt⟩⟩) }
      refine ⟨e, fun B => ?_⟩
      by_cases hB : B.1.card = k
      · show Nonempty ((G.induce (B.1 : Set V)) ≃g (H.induce ((e B).1 : Set V)))
        have heB : (e B).1 = (ek ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hB⟩⟩).1 := by
          simp [e, hB]
        rw [heB]
        exact hek ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hB⟩⟩
      · show Nonempty ((G.induce (B.1 : Set V)) ≃g (H.induce ((e B).1 : Set V)))
        have hBgt : k + 1 ≤ B.1.card := by have := (Finset.mem_filter.mp B.2).2; omega
        have heB : (e B).1 = (egt ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hBgt⟩⟩).1 := by
          simp [e, hB]
        rw [heB]
        exact hegt ⟨B.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp B.2).1, hBgt⟩⟩

lemma numBlocksOfSize_eq {V : Type} [Fintype V]
    (G H : SimpleGraph V) (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    (hsepG : ∃ c : V, CutVertex G c) (hsepH : ∃ c : V, CutVertex H c) (k : ℕ) :
    ((blocksFinset G).filter fun B => B.card = k).card =
    ((blocksFinset H).filter fun B => B.card = k).card := by
  by_cases hk : k < Fintype.card V
  · obtain ⟨hcount_k, _⟩ := blocks_iso_equiv_ge G H σ hσ hsepG hsepH (Fintype.card V - k) k (by omega)
    let Pk := (blocksFinset G).filter (fun B => B.card = k)
    let Qk := (blocksFinset H).filter (fun B => B.card = k)
    have heq_P : ∀ C₀ ∈ Pk,
        (Pk.filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (G.induce (C₀ : Set V)))).card =
        (Qk.filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₀ : Set V)))).card := by
      intro C₀ hC₀
      have hC₀b : IsBlock G C₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hC₀).1).2
      have hC₀k : C₀.card = k := (Finset.mem_filter.mp hC₀).2
      have h := hcount_k (C₀ : Set V) (G.induce (C₀ : Set V)) (by simpa using hC₀k) (isNonSep_induce_iff.mp hC₀b.1)
      simpa only [Pk, Qk, Finset.filter_filter] using h
    have heq_Q : ∀ D₀ ∈ Qk,
        (Pk.filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (H.induce (D₀ : Set V)))).card =
        (Qk.filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₀ : Set V)))).card := by
      intro D₀ hD₀
      have hD₀b : IsBlock H D₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hD₀).1).2
      have hD₀k : D₀.card = k := (Finset.mem_filter.mp hD₀).2
      have h := hcount_k (D₀ : Set V) (H.induce (D₀ : Set V)) (by simpa using hD₀k) (isNonSep_induce_iff.mp hD₀b.1)
      simpa only [Pk, Qk, Finset.filter_filter] using h
    obtain ⟨ek, _⟩ := exists_iso_equiv_finset G H Pk.card Pk Qk rfl heq_P heq_Q
    simpa [Fintype.card_coe] using Fintype.card_congr ek
  · have h1 : (blocksFinset G).filter (fun B => B.card = k) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro B hB
      have hlt := block_card_lt_card hsepG (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
      have heq := (Finset.mem_filter.mp hB).2; omega
    have h2 : (blocksFinset H).filter (fun B => B.card = k) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro B hB
      have hlt := block_card_lt_card hsepH (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
      have heq := (Finset.mem_filter.mp hB).2; omega
    rw [h1, h2]

-- Blocks of G - x and Unique Block Size B(x) (Lemmas M2 & M3)

lemma isNonSep_del_iff {W : Type} {G : SimpleGraph W} {x : W} (B' : Finset {u : W | u ≠ x}) :
    IsNonSep (G.induce {u : W | u ≠ x}) B' ↔ IsNonSep G (B'.image Subtype.val) := by
  have he := induceSetIso {u : W | u ≠ x} G B'
  rw [isNonSep_induce_iff (B := B'), isNonSep_induce_iff (B := B'.image Subtype.val)]
  exact isNonSep_of_iso_graph he

lemma blocks_del_of_nonCut {W : Type} [Fintype W] {G : SimpleGraph W}
    {x : W} (hx : ¬ CutVertex G x) {Bx : Finset W} (hBx : IsBlock G Bx) (hxBx : x ∈ Bx) :
    (∀ B : Finset W, IsBlock G B → B ≠ Bx →
      ∃ B' : Finset {u : W | u ≠ x}, B'.image Subtype.val = B ∧ IsBlock (G.induce {u : W | u ≠ x}) B') ∧
    (∀ B' : Finset {u : W | u ≠ x}, IsBlock (G.induce {u : W | u ≠ x}) B' →
      (IsBlock G (B'.image Subtype.val) ∧ B'.image Subtype.val ≠ Bx) ∨
      B'.image Subtype.val ⊆ Bx.erase x) := by
  constructor
  · intro B hB hne
    have hxnotB : x ∉ B := fun hxB => hx (cutVertex_of_mem_two_blocks hB hBx hne hxB hxBx)
    let B' : Finset {u : W | u ≠ x} := Finset.univ.filter fun u => u.1 ∈ B
    have himg : B'.image Subtype.val = B := by
      ext z; simp only [B', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨a, _, haB, h⟩ => h ▸ haB, fun hzB => ⟨z, fun h => hxnotB (h ▸ hzB), hzB, rfl⟩⟩
    refine ⟨B', himg, (isNonSep_del_iff B').mpr (himg ▸ hB.1), ?_⟩
    intro B'' hsub hns''
    have hsub_img : B ⊆ B''.image Subtype.val := himg ▸ Finset.image_subset_image hsub
    have heq_img : B''.image Subtype.val = B := hB.2 _ hsub_img ((isNonSep_del_iff B'').mp hns'')
    ext u
    simp only [B', Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hu => heq_img ▸ Finset.mem_image_of_mem Subtype.val hu,
      fun hu => by
        have : u.1 ∈ B''.image Subtype.val := heq_img.symm ▸ hu
        obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp this
        exact Subtype.ext hvu ▸ hv⟩
  · intro B' hB'
    have hnsG : IsNonSep G (B'.image Subtype.val) := (isNonSep_del_iff B').mp hB'.1
    obtain ⟨B₀, ⟨hB₀, hsub⟩, _⟩ := exists_unique_block_of_isNonSep hnsG
    by_cases h0 : B₀ = Bx
    · right
      subst h0
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_erase.mpr ⟨u.2, hsub hz⟩
    · left
      have hxnot0 : x ∉ B₀ := fun hx0 => hx (cutVertex_of_mem_two_blocks hB₀ hBx h0 hx0 hxBx)
      let B₀' : Finset {u : W | u ≠ x} := Finset.univ.filter fun u => u.1 ∈ B₀
      have himg0 : B₀'.image Subtype.val = B₀ := by
        ext z; simp only [B₀', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
        exact ⟨fun ⟨a, _, ha, h⟩ => h ▸ ha, fun hz => ⟨z, fun h => hxnot0 (h ▸ hz), hz, rfl⟩⟩
      have hB'sub : B' ⊆ B₀' := by
        intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_image_of_mem Subtype.val hu)⟩
      have heq' : B₀' = B' := hB'.2 B₀' hB'sub ((isNonSep_del_iff B₀').mpr (himg0 ▸ hB₀.1))
      have heq : B'.image Subtype.val = B₀ := by rw [← heq', himg0]
      exact ⟨heq ▸ hB₀, heq ▸ h0⟩

lemma numBlocksOfSize_del_of_nonCut {W : Type} [Fintype W] {G : SimpleGraph W}
    {x : W} (hx : ¬ CutVertex G x) {Bx : Finset W} (hBx : IsBlock G Bx) (hxBx : x ∈ Bx) :
    ((blocksFinset (G.induce {u : W | u ≠ x})).filter fun B => B.card = Bx.card).card + 1 =
      ((blocksFinset G).filter fun B => B.card = Bx.card).card ∧
    ∀ k : ℕ, k ≠ Bx.card →
      ((blocksFinset G).filter fun B => B.card = k).card ≤
      ((blocksFinset (G.induce {u : W | u ≠ x})).filter fun B => B.card = k).card := by
  obtain ⟨hkeep, hclass⟩ := blocks_del_of_nonCut hx hBx hxBx
  constructor
  · have hmem : Bx ∈ (blocksFinset G).filter (fun B => B.card = Bx.card) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBx⟩, rfl⟩
    have hcard_er : (((blocksFinset G).filter fun B => B.card = Bx.card).erase Bx).card + 1 =
        ((blocksFinset G).filter fun B => B.card = Bx.card).card :=
      Finset.card_erase_add_one hmem
    rw [← hcard_er]
    congr 1
    apply Finset.card_bij (fun B' _ => B'.image Subtype.val)
    · intro B' hB'
      have hB'b : IsBlock (G.induce {u : W | u ≠ x}) B' :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hB').1).2
      have hB'c : B'.card = Bx.card := (Finset.mem_filter.mp hB').2
      rcases hclass B' hB'b with ⟨hb, hne⟩ | hsub
      · exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
          (Finset.card_image_of_injective _ Subtype.val_injective).trans hB'c⟩⟩
      · have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem hxBx] at hle
        have := hBx.1.1; omega
    · intro B₁ _ B₂ _ h
      ext u; constructor <;> intro hu
      · have : u.1 ∈ B₂.image Subtype.val := h ▸ Finset.mem_image_of_mem Subtype.val hu
        obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp this; exact Subtype.ext hvu ▸ hv
      · have : u.1 ∈ B₁.image Subtype.val := h.symm ▸ Finset.mem_image_of_mem Subtype.val hu
        obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp this; exact Subtype.ext hvu ▸ hv
    · intro B hB
      have hne : B ≠ Bx := (Finset.mem_erase.mp hB).1
      have hBb : IsBlock G B := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hB).2).1).2
      have hBc : B.card = Bx.card := (Finset.mem_filter.mp (Finset.mem_erase.mp hB).2).2
      obtain ⟨B', himg, hB'b⟩ := hkeep B hBb hne
      refine ⟨B', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'b⟩, ?_⟩, himg⟩
      rw [← Finset.card_image_of_injective B' Subtype.val_injective, himg, hBc]
  · intro k hk
    apply Finset.card_le_card_of_injOn (fun B => Finset.univ.filter fun u : {u : W | u ≠ x} => u.1 ∈ B)
    · intro B hB
      have hBb : IsBlock G B := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
      have hBk : B.card = k := (Finset.mem_filter.mp hB).2
      have hne : B ≠ Bx := fun h => hk (hBk.symm.trans (congrArg Finset.card h))
      obtain ⟨B', himg, hB'b⟩ := hkeep B hBb hne
      have hB'eq : (Finset.univ.filter fun u : {u : W | u ≠ x} => u.1 ∈ B) = B' := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← himg]
        exact ⟨fun hu => by obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hu; exact Subtype.ext hvu ▸ hv,
          fun hu => Finset.mem_image_of_mem Subtype.val hu⟩
      dsimp only
      rw [hB'eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'b⟩,
        by rw [← Finset.card_image_of_injective B' Subtype.val_injective, himg, hBk]⟩
    · intro B₁ hB₁ B₂ hB₂ heq
      dsimp only at heq
      have hB₁b : IsBlock G B₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hB₁).1).2
      have hB₂b : IsBlock G B₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hB₂).1).2
      have hne₁ : B₁ ≠ Bx := fun h => hk ((Finset.mem_filter.mp hB₁).2.symm.trans (congrArg Finset.card h))
      have hne₂ : B₂ ≠ Bx := fun h => hk ((Finset.mem_filter.mp hB₂).2.symm.trans (congrArg Finset.card h))
      have hx₁ : x ∉ B₁ := fun h => hx (cutVertex_of_mem_two_blocks hB₁b hBx hne₁ h hxBx)
      have hx₂ : x ∉ B₂ := fun h => hx (cutVertex_of_mem_two_blocks hB₂b hBx hne₂ h hxBx)
      ext z
      by_cases hzx : z = x
      · subst hzx; exact ⟨fun h => absurd h hx₁, fun h => absurd h hx₂⟩
      · have hmem : (⟨z, hzx⟩ : {u : W | u ≠ x}) ∈
            (Finset.univ.filter fun u : {u : W | u ≠ x} => u.1 ∈ B₁) ↔
            (⟨z, hzx⟩ : {u : W | u ≠ x}) ∈
            (Finset.univ.filter fun u : {u : W | u ≠ x} => u.1 ∈ B₂) := by rw [heq]
        simpa using hmem

lemma numBlocksOfSize_eq_of_iso {α β : Type} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H) (k : ℕ) :
    ((blocksFinset G).filter fun B => B.card = k).card =
    ((blocksFinset H).filter fun B => B.card = k).card := by
  apply Finset.card_bij (fun B _ => B.image φ)
  · intro B hB
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isBlock_image_of_iso φ).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2⟩, ?_⟩
    rw [Finset.card_image_of_injective _ φ.injective]
    exact (Finset.mem_filter.mp hB).2
  · intro B₁ _ B₂ _ h
    ext x; constructor <;> intro hx
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem φ hx)
      exact φ.injective hyx ▸ hy
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem φ hx)
      exact φ.injective hyx ▸ hy
  · intro B' hB'
    refine ⟨B'.image φ.symm, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isBlock_image_of_iso φ.symm).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB').1).2⟩, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ φ.symm.injective]
      exact (Finset.mem_filter.mp hB').2
    · ext y; simp only [Finset.mem_image]
      exact ⟨by rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
        fun hy => ⟨φ.symm y, ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩⟩

-- Lemma M3
lemma block_card_eq_of_sameDeck {V : Type} [Fintype V]
    {G H : SimpleGraph V} (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    (hsepG : ∃ c : V, CutVertex G c) (hsepH : ∃ c : V, CutVertex H c)
    {x : V} (hx : ¬ CutVertex G x)
    {Bx By : Finset V} (hBx : IsBlock G Bx) (hxBx : x ∈ Bx)
    (hBy : IsBlock H By) (hyBy : σ x ∈ By) : Bx.card = By.card := by
  have hy : ¬ CutVertex H (σ x) := fun h => hx ((cutVertex_iff_of_sameDeck σ hσ x).mpr h)
  obtain ⟨hG_lt, _⟩ := numBlocksOfSize_del_of_nonCut hx hBx hxBx
  obtain ⟨_, hH_ge⟩ := numBlocksOfSize_del_of_nonCut hy hBy hyBy
  obtain ⟨φ⟩ := hσ x
  by_contra hne
  have h1 := numBlocksOfSize_eq G H σ hσ hsepG hsepH Bx.card
  have h2 := numBlocksOfSize_eq_of_iso φ Bx.card
  have h3 := hH_ge Bx.card hne
  omega

-- SmallComps & Pruned Recovery (Lemmas S1 & S2)

noncomputable def SmallComps {W : Type} [Fintype W] (C : SimpleGraph W) (m : ℕ) : Finset W :=
  Finset.univ.filter fun u : W =>
    ∃ v : W, CutVertex C v ∧ ∃ huv : u ≠ v, (delComp C v u huv).card < m

lemma mem_smallComps {W : Type} [Fintype W] (C : SimpleGraph W) (m : ℕ) (u : W) :
    u ∈ SmallComps C m ↔
      ∃ v : W, CutVertex C v ∧ ∃ huv : u ≠ v, (delComp C v u huv).card < m := by
  simp [SmallComps]

lemma smallComps_image_iso {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {C₁ : SimpleGraph α} {C₂ : SimpleGraph β} (φ : C₁ ≃g C₂) (m : ℕ) :
    (SmallComps C₁ m).image φ = SmallComps C₂ m := by
  ext y
  simp only [Finset.mem_image, mem_smallComps]
  constructor
  · rintro ⟨x, ⟨v, hv, hxv, hcard⟩, rfl⟩
    refine ⟨φ v, (cutVertex_iff_of_iso φ v).mp hv, fun h => hxv (φ.injective h), ?_⟩
    rw [← delComp_image_iso φ v x hxv, Finset.card_image_of_injective _ φ.injective]
    exact hcard
  · rintro ⟨v', hv', hyv', hcard⟩
    refine ⟨φ.symm y, ⟨φ.symm v', (cutVertex_iff_of_iso φ.symm v').mp hv',
      fun h => hyv' (φ.symm.injective h), ?_⟩, φ.apply_symm_apply y⟩
    rw [← delComp_image_iso φ.symm v' y hyv', Finset.card_image_of_injective _ φ.symm.injective]
    exact hcard

-- Shared Helper 1 & 2: For any block Bx of size m + 1 containing non-cut x,
-- every vertex in SmallComps (G - x) m lies in Bx \ {x} and is NOT a cut-vertex of G!
lemma smallComps_del_subset_nonCut_in_block {W : Type} [Fintype W] {G : SimpleGraph W}
    (hconn : G.Connected) (hsep : ∃ c : W, CutVertex G c)
    {x : W} (hx : ¬ CutVertex G x) {Bx : Finset W} (hBx : IsBlock G Bx) (hxBx : x ∈ Bx)
    (hBcard : Bx.card = minCompSize G + 1) :
    ∀ u : {z : W | z ≠ x}, u ∈ SmallComps (G.induce {z : W | z ≠ x}) (minCompSize G) →
      u.1 ∈ Bx.erase x ∧ ¬ CutVertex G u.1 := by
  let m := minCompSize G
  intro u hu
  obtain ⟨v, hvcut, huv, hcard_lt⟩ := (mem_smallComps _ _ _).mp hu
  have huv_val : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
  -- Helper: any walk in G - v (where v ∉ Bx) can be routed around x inside Bx \ {x}
  have hroute_out : ∀ (v₀ : W) (hv₀B : v₀ ∉ Bx) (a b : W) (hav : a ≠ v₀) (hbv : b ≠ v₀)
      (hax : a ≠ x) (hbx : b ≠ x),
      (G.induce {z : W | z ≠ v₀}).Reachable ⟨a, hav⟩ ⟨b, hbv⟩ →
      (G.induce {z : W | z ≠ x ∧ z ≠ v₀}).Reachable ⟨a, hax, hav⟩ ⟨b, hbx, hbv⟩ := by
    intro v₀ hv₀B a b hav hbv hax hbx hr
    obtain ⟨c₀, hc₀B, hc₀cut⟩ := exists_cutVertex_in_block hconn hsep hBx
    have hc₀x : c₀ ≠ x := fun h => hx (h ▸ hc₀cut)
    have hc₀v : c₀ ≠ v₀ := fun h => hv₀B (h ▸ hc₀B)
    have hBx_conn : ∀ z (hzB : z ∈ Bx) (hzx : z ≠ x),
        (G.induce {t : W | t ≠ x ∧ t ≠ v₀}).Reachable
          ⟨z, hzx, fun h => hv₀B (h ▸ hzB)⟩ ⟨c₀, hc₀x, hc₀v⟩ := by
      intro z hzB hzx
      obtain ⟨q⟩ := (hBx.1.2.2 x hxBx).preconnected
        ⟨z, Finset.mem_erase.mpr ⟨hzx, hzB⟩⟩ ⟨c₀, Finset.mem_erase.mpr ⟨hc₀x, hc₀B⟩⟩
      let emb : (G.induce ((Bx.erase x : Finset W) : Set W)) →g (G.induce {t : W | t ≠ x ∧ t ≠ v₀}) :=
        ⟨fun t => ⟨t.1, (Finset.mem_erase.mp t.2).1, fun h => hv₀B (h ▸ (Finset.mem_erase.mp t.2).2)⟩,
          fun h => h⟩
      exact ⟨q.map emb⟩
    obtain ⟨p⟩ := hr
    -- Check if p avoids x; if not, both a and b reach Bx \ {x}, hence both reach c₀!
    by_cases hp : ∀ t : {z : W | z ≠ v₀}, t ∈ p.support → t.1 ≠ x
    · have hlift : ∀ {y₁ y₂ : {z : W | z ≠ v₀}} (q : (G.induce {z : W | z ≠ v₀}).Walk y₁ y₂)
          (hq : ∀ t ∈ q.support, t.1 ≠ x),
          (G.induce {z : W | z ≠ x ∧ z ≠ v₀}).Reachable
            ⟨y₁.1, hq y₁ q.start_mem_support, y₁.2⟩ ⟨y₂.1, hq y₂ q.end_mem_support, y₂.2⟩ := by
        intro y₁ y₂ q
        induction q with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons a₁ b₁ c₁ hadj q' ih =>
          intro hq
          have hstep : (G.induce {z : W | z ≠ x ∧ z ≠ v₀}).Adj
              ⟨a₁.1, hq a₁ (by simp), a₁.2⟩ ⟨b₁.1, hq b₁ (by simp), b₁.2⟩ := hadj
          exact hstep.reachable.trans (ih (fun t ht => hq t (by simp [ht])))
      exact hlift p hp
    · push Not at hp
      obtain ⟨tx, htx_mem, htx_eq⟩ := hp
      -- From any y ≠ x, v₀ that reaches tx in G - v₀, y reaches c₀ in G - {x, v₀}!
      have hto_c₀ : ∀ (y : W) (hyv : y ≠ v₀) (hyx : y ≠ x),
          (G.induce {z : W | z ≠ v₀}).Reachable ⟨y, hyv⟩ tx →
          (G.induce {z : W | z ≠ x ∧ z ≠ v₀}).Reachable ⟨y, hyx, hyv⟩ ⟨c₀, hc₀x, hc₀v⟩ := by
        intro y hyv hyx hry
        by_cases hyB : y ∈ Bx
        · exact hBx_conn y hyB hyx
        · obtain ⟨q⟩ := hry
          let S : Set {z : W | z ≠ v₀} := {t | t.1 ∈ Bx}
          have htxS : tx ∈ S := show tx.1 ∈ Bx by rw [htx_eq]; exact hxBx
          obtain ⟨prev, hprev, w, hw, _, hadj, _, hreach⟩ := walk_first_hit S q hyB htxS
          have hwx : w.1 ≠ x := fun h => hprev (show prev.1 ∈ Bx from
            adj_mem_block_of_nonCut hBx (show x ∈ Bx by rw [← h]; exact hw) hx (by rw [← h]; exact hadj.symm))
          have hprev_x : prev.1 ≠ x := fun h => hprev (show prev.1 ∈ Bx by rw [h]; exact hxBx)
          have hlift_pre : (G.induce {z : W | z ≠ x ∧ z ≠ v₀}).Reachable
              ⟨y, hyx, hyv⟩ ⟨prev.1, hprev_x, prev.2⟩ := by
            obtain ⟨q'⟩ := hreach
            let emb : ((G.induce {z : W | z ≠ v₀}).induce {t | t ∉ S}) →g
                (G.induce {z : W | z ≠ x ∧ z ≠ v₀}) :=
              ⟨fun t => ⟨t.1.1, fun h => t.2 (show t.1.1 ∈ Bx by rw [h]; exact hxBx), t.1.2⟩, fun h => h⟩
            exact ⟨q'.map emb⟩
          have hstep : (G.induce {z : W | z ≠ x ∧ z ≠ v₀}).Adj
              ⟨prev.1, hprev_x, prev.2⟩ ⟨w.1, hwx, w.2⟩ := hadj
          exact (hlift_pre.trans hstep.reachable).trans (hBx_conn w.1 hw hwx)
      have ha_to : (G.induce {z : W | z ≠ x ∧ z ≠ v₀}).Reachable ⟨a, hax, hav⟩ ⟨c₀, hc₀x, hc₀v⟩ :=
        hto_c₀ a hav hax ⟨p.takeUntil tx htx_mem⟩
      have hb_to : (G.induce {z : W | z ≠ x ∧ z ≠ v₀}).Reachable ⟨b, hbx, hbv⟩ ⟨c₀, hc₀x, hc₀v⟩ :=
        hto_c₀ b hbv hbx ⟨(p.dropUntil tx htx_mem).reverse⟩
      exact ha_to.trans hb_to.symm
  -- First, rule out v.1 ∉ Bx!
  have hvB : v.1 ∈ Bx := by
    by_contra hvnotB
    -- Show CutVertex G v.1
    have hvcutG : CutVertex G v.1 := by
      intro hGv
      apply hvcut
      have : Nonempty {z : {t : W | t ≠ x} | z ≠ v} := ⟨⟨u, huv⟩⟩
      refine ⟨fun a b => ?_⟩
      have h1 := hroute_out v.1 hvnotB a.1.1 b.1.1 (fun h => a.2 (Subtype.ext h))
        (fun h => b.2 (Subtype.ext h)) a.1.2 b.1.2
        (hGv.preconnected ⟨a.1.1, fun h => a.2 (Subtype.ext h)⟩ ⟨b.1.1, fun h => b.2 (Subtype.ext h)⟩)
      obtain ⟨q⟩ := h1
      let emb : (G.induce {z : W | z ≠ x ∧ z ≠ v.1}) →g
          ((G.induce {z : W | z ≠ x}).induce {z : {t : W | t ≠ x} | z ≠ v}) :=
        ⟨fun t => ⟨⟨t.1, t.2.1⟩, fun h => t.2.2 (congrArg Subtype.val h)⟩, fun h => h⟩
      exact ⟨q.map emb⟩
    -- Show (delComp G v.1 u.1 huv_val).erase x ⊆ (delComp (G-x) v u huv).image val
    let L := delComp G v.1 u.1 huv_val
    have hsub : L.erase x ⊆ (delComp (G.induce {z : W | z ≠ x}) v u huv).image Subtype.val := by
      intro w hw
      have hwx : w ≠ x := (Finset.mem_erase.mp hw).1
      have hwL : w ∈ L := (Finset.mem_erase.mp hw).2
      obtain ⟨hwv, hruw⟩ := (mem_delComp G v.1 u.1 huv_val w).mp hwL
      have hr2 := hroute_out v.1 hvnotB u.1 w huv_val hwv u.2 hwx hruw
      obtain ⟨q⟩ := hr2
      let emb : (G.induce {z : W | z ≠ x ∧ z ≠ v.1}) →g
          ((G.induce {z : W | z ≠ x}).induce {z : {t : W | t ≠ x} | z ≠ v}) :=
        ⟨fun t => ⟨⟨t.1, t.2.1⟩, fun h => t.2.2 (congrArg Subtype.val h)⟩, fun h => h⟩
      refine Finset.mem_image.mpr ⟨⟨w, hwx⟩, ?_, rfl⟩
      exact (mem_delComp (G.induce {z : W | z ≠ x}) v u huv ⟨w, hwx⟩).mpr
        ⟨fun h => hwv (congrArg Subtype.val h), ⟨q.map emb⟩⟩
    have hle_card : (L.erase x).card ≤ (delComp (G.induce {z : W | z ≠ x}) v u huv).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    by_cases hxL : x ∈ L
    · -- Since x ∈ L and v.1 ∉ Bx, ALL of Bx lies in L, so L.card ≥ m + 1!
      have hBxL : Bx ⊆ L := by
        intro z hzB
        have hzv : z ≠ v.1 := fun h => hvnotB (h ▸ hzB)
        obtain ⟨q⟩ := hBx.1.2.1.preconnected ⟨x, hxBx⟩ ⟨z, hzB⟩
        let emb : (G.induce (Bx : Set W)) →g (G.induce {t : W | t ≠ v.1}) :=
          ⟨fun t => ⟨t.1, fun h => hvnotB (h ▸ t.2)⟩, fun h => h⟩
        obtain ⟨_, hrx⟩ := (mem_delComp G v.1 u.1 huv_val x).mp hxL
        exact (mem_delComp G v.1 u.1 huv_val z).mpr ⟨hzv, hrx.trans ⟨q.map emb⟩⟩
      have h1 : Bx.card ≤ L.card := Finset.card_le_card hBxL
      rw [Finset.card_erase_of_mem hxL] at hle_card
      omega
    · rw [Finset.erase_eq_of_notMem hxL] at hle_card
      have h1 : m ≤ L.card := minCompSize_le hvcutG huv_val
      omega
  -- Now we know v.1 ∈ Bx (and v.1 ≠ x)!
  -- First, show u.1 ∈ Bx!
  have huB : u.1 ∈ Bx := by
    by_contra hunotB
    obtain ⟨p⟩ := hconn.preconnected u.1 x
    obtain ⟨prev, hprevB, c, hcB, _, hadj, _, hreach⟩ := walk_first_hit (Bx : Set W) p hunotB hxBx
    have hccut : CutVertex G c := by
      intro hnc
      exact hprevB (adj_mem_block_of_nonCut hBx hcB (fun h => h hnc) hadj.symm)
    have hprev_c : prev ≠ c := G.ne_of_adj hadj
    -- {c, prev} lies in a block B' ≠ Bx, so delComp G c prev is disjoint from Bx!
    obtain ⟨B', ⟨hB', hsub'⟩, _⟩ := exists_unique_block_of_isNonSep (isNonSep_pair hadj)
    have hB'ne : B' ≠ Bx := fun h => hprevB (h ▸ hsub' (Finset.mem_insert_self _ _))
    have hcB' : c ∈ B' := hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hprevB' : prev ∈ B' := hsub' (Finset.mem_insert_self _ _)
    let T := delComp G c prev hprev_c
    have hTdisj : ∀ z ∈ T, z ∉ Bx := by
      intro z hzT hzB
      have hzc : z ≠ c := ne_of_mem_delComp hzT
      obtain ⟨_, hr⟩ := (mem_delComp G c prev hprev_c z).mp hzT
      exact not_reachable_del_of_two_blocks hB' hBx hB'ne hcB' hcB
        (Finset.mem_erase.mpr ⟨hprev_c, hprevB'⟩) (Finset.mem_erase.mpr ⟨hzc, hzB⟩) hr
    have huT : u.1 ∈ T := by
      obtain ⟨q⟩ := hreach
      let emb : (G.induce {t : W | t ∉ (Bx : Set W)}) →g (G.induce {t : W | t ≠ c}) :=
        ⟨fun t => ⟨t.1, fun h => t.2 (h ▸ hcB)⟩, fun h => h⟩
      exact (mem_delComp G c prev hprev_c u.1).mpr ⟨fun h => hunotB (h ▸ hcB), ⟨(q.map emb).reverse⟩⟩
    -- T is connected, contains u.1, and is disjoint from Bx (hence avoids x and v.1)!
    have hTsub : T ⊆ (delComp (G.induce {z : W | z ≠ x}) v u huv).image Subtype.val := by
      intro z hzT
      have hzx : z ≠ x := fun h => hTdisj z hzT (h ▸ hxBx)
      have hzv : z ≠ v.1 := fun h => hTdisj z hzT (h ▸ hvB)
      obtain ⟨q⟩ := (delComp_connected G c prev hprev_c).preconnected ⟨u.1, huT⟩ ⟨z, hzT⟩
      let emb : (G.induce (T : Set W)) →g
          ((G.induce {t : W | t ≠ x}).induce {t : {z : W | z ≠ x} | t ≠ v}) :=
        ⟨fun t => ⟨⟨t.1, fun h => hTdisj t.1 t.2 (h ▸ hxBx)⟩,
          fun h => hTdisj t.1 t.2 ((congrArg Subtype.val h) ▸ hvB)⟩, fun h => h⟩
      refine Finset.mem_image.mpr ⟨⟨z, hzx⟩, ?_, rfl⟩
      exact (mem_delComp (G.induce {z : W | z ≠ x}) v u huv ⟨z, hzx⟩).mpr
        ⟨fun h => hzv (congrArg Subtype.val h), ⟨q.map emb⟩⟩
    have hle1 : m ≤ T.card := minCompSize_le hccut hprev_c
    have hle2 : T.card ≤ (delComp (G.induce {z : W | z ≠ x}) v u huv).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hTsub
    omega
  refine ⟨Finset.mem_erase.mpr ⟨u.2, huB⟩, ?_⟩
  -- Finally, show ¬ CutVertex G u.1!
  intro hucut
  obtain ⟨B₁, B₂, hB₁, hB₂, hB₁₂, hu₁, hu₂⟩ := exists_two_blocks_of_cutVertex hconn
    (by have := hBx.1.1; have := Finset.card_le_univ Bx; omega) hucut
  -- At least one of B₁, B₂ is ≠ Bx!
  have hexB' : ∃ B' : Finset W, IsBlock G B' ∧ B' ≠ Bx ∧ u.1 ∈ B' := by
    by_cases h1 : B₁ = Bx
    · exact ⟨B₂, hB₂, h1 ▸ hB₁₂.symm, hu₂⟩
    · exact ⟨B₁, hB₁, h1, hu₁⟩
  obtain ⟨B', hB', hB'ne, huB'⟩ := hexB'
  have hpos : 0 < (B'.erase u.1).card := by rw [Finset.card_erase_of_mem huB']; have := hB'.1.1; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hwu : w ≠ u.1 := (Finset.mem_erase.mp hw).1
  let T := delComp G u.1 w hwu
  have hTdisj : ∀ z ∈ T, z ∉ Bx := by
    intro z hzT hzB
    have hzu : z ≠ u.1 := ne_of_mem_delComp hzT
    obtain ⟨_, hr⟩ := (mem_delComp G u.1 w hwu z).mp hzT
    exact not_reachable_del_of_two_blocks hB' hBx hB'ne huB' huB hw
      (Finset.mem_erase.mpr ⟨hzu, hzB⟩) hr
  -- Every z ∈ T reaches u.1 in G - {x, v.1} because T is connected, avoids Bx, and has an edge to u.1!
  obtain ⟨p⟩ := hconn.preconnected w u.1
  obtain ⟨s, hsT, t, htnotT, hadj⟩ := walk_crosses (T : Set W) p
    (self_mem_delComp G u.1 w hwu) (not_mem_delComp_self G u.1 w hwu)
  have htu : t = u.1 := by
    by_contra hne
    exact htnotT (delComp_closed G u.1 w hwu hsT hadj hne)
  rw [htu] at hadj
  have hTsub : insert u.1 T ⊆ (delComp (G.induce {z : W | z ≠ x}) v u huv).image Subtype.val := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzT
    · exact Finset.mem_image.mpr ⟨u, self_mem_delComp _ v u huv, rfl⟩
    · have hzx : z ≠ x := fun h => hTdisj z hzT (h ▸ hxBx)
      have hzv : z ≠ v.1 := fun h => hTdisj z hzT (h ▸ hvB)
      have hsx : s ≠ x := fun h => hTdisj s hsT (h ▸ hxBx)
      have hsv : s ≠ v.1 := fun h => hTdisj s hsT (h ▸ hvB)
      obtain ⟨q⟩ := (delComp_connected G u.1 w hwu).preconnected ⟨s, hsT⟩ ⟨z, hzT⟩
      let emb : (G.induce (T : Set W)) →g
          ((G.induce {a : W | a ≠ x}).induce {a : {b : W | b ≠ x} | a ≠ v}) :=
        ⟨fun a => ⟨⟨a.1, fun h => hTdisj a.1 a.2 (h ▸ hxBx)⟩,
          fun h => hTdisj a.1 a.2 ((congrArg Subtype.val h) ▸ hvB)⟩, fun h => h⟩
      have hstep : ((G.induce {a : W | a ≠ x}).induce {a : {b : W | b ≠ x} | a ≠ v}).Adj
          ⟨u, huv⟩ ⟨⟨s, hsx⟩, fun h => hsv (congrArg Subtype.val h)⟩ := hadj.symm
      refine Finset.mem_image.mpr ⟨⟨z, hzx⟩, ?_, rfl⟩
      exact (mem_delComp (G.induce {a : W | a ≠ x}) v u huv ⟨z, hzx⟩).mpr
        ⟨fun h => hzv (congrArg Subtype.val h), hstep.reachable.trans ⟨q.map emb⟩⟩
  have hle1 : m + 1 ≤ (insert u.1 T).card := by
    rw [Finset.card_insert_of_notMem (not_mem_delComp_self G u.1 w hwu)]
    have := minCompSize_le hucut hwu; omega
  have hle2 : (insert u.1 T).card ≤ (delComp (G.induce {a : W | a ≠ x}) v u huv).card := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    exact Finset.card_le_card hTsub
  omega

-- Lemma S1 (min end-block exact characterization of SmallComps & boundary c!)
lemma smallComps_del_of_minEndBlock {W : Type} [Fintype W] {G : SimpleGraph W}
    (hconn : G.Connected) (hW : 2 ≤ Fintype.card W)
    (hdeg : ∀ v : W, 2 ≤ (G.neighborSet v).ncard)
    {B : Finset W} {c : W} (hEB : IsEndBlock G B c) (hBcard : B.card = minCompSize G + 1)
    {x : W} (hx : x ∈ B.erase c) :
    let Gx := G.induce {u : W | u ≠ x}
    (SmallComps Gx (minCompSize G)).image Subtype.val = (B.erase c).erase x ∧
    (SmallComps Gx (minCompSize G)).card = minCompSize G - 1 ∧
    ∀ w : {u : W | u ≠ x},
      (w ∉ SmallComps Gx (minCompSize G) ∧ ∃ u ∈ SmallComps Gx (minCompSize G), Gx.Adj w u) ↔
      w.1 = c := by
  intro Gx
  have hsep : ∃ c₀ : W, CutVertex G c₀ := ⟨c, hEB.2.2.1⟩
  have hm2 : 2 ≤ minCompSize G := two_le_minCompSize hsep hW hdeg
  have hxc : x ≠ c := (Finset.mem_erase.mp hx).1
  have hxB : x ∈ B := (Finset.mem_erase.mp hx).2
  have hxnc : ¬ CutVertex G x := fun h => hxc (hEB.2.2.2 x hxB h)
  have hc_ne_x : c ≠ x := hxc.symm
  let c' : {u : W | u ≠ x} := ⟨c, hc_ne_x⟩
  -- First, c' is a cut-vertex of Gx!
  have hccut_Gx : CutVertex Gx c' := by
    have hpos_in : 0 < ((B.erase c).erase x).card := by
      rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hEB.2.1, hBcard]; omega
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hpos_in
    have hu₀x : u₀ ≠ x := (Finset.mem_erase.mp hu₀).1
    have hu₀c : u₀ ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₀).2).1
    have hu₀B : u₀ ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₀).2).2
    -- Pick a vertex v₀ outside B (since c is a cut-vertex of G!)
    have hlt : B.card < Fintype.card W := block_card_lt_card hsep hEB.1
    have hpos_out : 0 < (Finset.univ \ B).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]; omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos_out
    have hv₀B : v₀ ∉ B := (Finset.mem_sdiff.mp hv₀).2
    have hv₀x : v₀ ≠ x := fun h => hv₀B (h ▸ hxB)
    have hv₀c : v₀ ≠ c := fun h => hv₀B (h ▸ hEB.2.1)
    intro hGx_c
    obtain ⟨p⟩ := hGx_c.preconnected
      ⟨⟨u₀, hu₀x⟩, fun h => hu₀c (congrArg Subtype.val h)⟩
      ⟨⟨v₀, hv₀x⟩, fun h => hv₀c (congrArg Subtype.val h)⟩
    let emb : (Gx.induce {z : {t : W | t ≠ x} | z ≠ c'}) →g (G.induce {t : W | t ≠ c}) :=
      ⟨fun t => ⟨t.1.1, fun h => t.2 (Subtype.ext h)⟩, fun h => h⟩
    have hv₀K : v₀ ∈ delComp G c u₀ hu₀c :=
      (mem_delComp G c u₀ hu₀c v₀).mpr ⟨hv₀c, ⟨p.map emb⟩⟩
    rw [delComp_eq_of_isEndBlock hEB (Finset.mem_erase.mpr ⟨hu₀c, hu₀B⟩)] at hv₀K
    exact hv₀B (Finset.mem_erase.mp hv₀K).2
  -- Show (SmallComps Gx m).image val = (B.erase c).erase x
  have himg : (SmallComps Gx (minCompSize G)).image Subtype.val = (B.erase c).erase x := by
    ext z
    constructor
    · intro hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      have ⟨hu1, hu2⟩ := smallComps_del_subset_nonCut_in_block hconn hsep hxnc hEB.1 hxB hBcard u hu
      have huc : u.1 ≠ c := fun h => hu2 (h ▸ hEB.2.2.1)
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu1).1,
        Finset.mem_erase.mpr ⟨huc, (Finset.mem_erase.mp hu1).2⟩⟩
    · intro hz
      have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
      have hzc : z ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      have hzB : z ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
      refine Finset.mem_image.mpr ⟨⟨z, hzx⟩, (mem_smallComps Gx (minCompSize G) ⟨z, hzx⟩).mpr ?_, rfl⟩
      refine ⟨c', hccut_Gx, fun h => hzc (congrArg Subtype.val h), ?_⟩
      -- Every vertex in delComp Gx c' ⟨z, hzx⟩ lies in (B.erase c).erase x!
      have hsub : (delComp Gx c' ⟨z, hzx⟩ (fun h => hzc (congrArg Subtype.val h))).image Subtype.val ⊆
          (B.erase c).erase x := by
        intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨huc', ⟨p⟩⟩ := (mem_delComp Gx c' ⟨z, hzx⟩ _ u).mp hu
        let emb : (Gx.induce {t : {a : W | a ≠ x} | t ≠ c'}) →g (G.induce {a : W | a ≠ c}) :=
          ⟨fun t => ⟨t.1.1, fun h => t.2 (Subtype.ext h)⟩, fun h => h⟩
        have huK : u.1 ∈ delComp G c z hzc :=
          (mem_delComp G c z hzc u.1).mpr ⟨fun h => huc' (Subtype.ext h), ⟨p.map emb⟩⟩
        rw [delComp_eq_of_isEndBlock hEB (Finset.mem_erase.mpr ⟨hzc, hzB⟩)] at huK
        exact Finset.mem_erase.mpr ⟨u.2, huK⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hEB.2.1, hBcard] at hle
      omega
  have hcard : (SmallComps Gx (minCompSize G)).card = minCompSize G - 1 := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
        Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hEB.2.1, hBcard]
    omega
  refine ⟨himg, hcard, ?_⟩
  intro w
  constructor
  · rintro ⟨hw_not, u, hu, hadj⟩
    have hu_in : u.1 ∈ (B.erase c).erase x := himg ▸ Finset.mem_image_of_mem Subtype.val hu
    have huc : u.1 ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hu_in).2).1
    have huB : u.1 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hu_in).2).2
    have hunc : ¬ CutVertex G u.1 := fun h => huc (hEB.2.2.2 u.1 huB h)
    have hwB : w.1 ∈ B := adj_mem_block_of_nonCut hEB.1 huB hunc hadj.symm
    by_contra hwc
    have hw_in : w.1 ∈ (B.erase c).erase x := Finset.mem_erase.mpr ⟨w.2, Finset.mem_erase.mpr ⟨hwc, hwB⟩⟩
    rw [← himg] at hw_in
    obtain ⟨w', hw', hww'⟩ := Finset.mem_image.mp hw_in
    exact hw_not (Subtype.ext hww' ▸ hw')
  · intro hwc
    refine ⟨?_, ?_⟩
    · intro hw_in
      have h1 : w.1 ∈ (B.erase c).erase x := himg ▸ Finset.mem_image_of_mem Subtype.val hw_in
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1 hwc
    · -- Since B.erase x is connected and contains c and (B.erase c).erase x is nonempty,
      -- walk_crosses gives an edge from c to (B.erase c).erase x!
      have hpos_in : 0 < ((B.erase c).erase x).card := by
        rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hEB.2.1, hBcard]; omega
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hpos_in
      have hu₀B : u₀ ∈ B.erase x :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu₀).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hu₀).2).2⟩
      have hcBx : c ∈ B.erase x := Finset.mem_erase.mpr ⟨hc_ne_x, hEB.2.1⟩
      obtain ⟨p⟩ := (hEB.1.1.2.2 x hxB).preconnected ⟨c, hcBx⟩ ⟨u₀, hu₀B⟩
      obtain ⟨s, hs, t, ht, hadj⟩ := walk_crosses ({⟨c, hcBx⟩} : Set (B.erase x : Set W)) p
        (Set.mem_singleton _) (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hu₀).2).1 (congrArg Subtype.val h))
      have hsc : s.1 = c := congrArg Subtype.val (Set.mem_singleton_iff.mp hs)
      have htc : t.1 ≠ c := fun h => ht (Set.mem_singleton_iff.mpr (Subtype.ext h))
      have htx : t.1 ≠ x := (Finset.mem_erase.mp t.2).1
      have htB : t.1 ∈ B := (Finset.mem_erase.mp t.2).2
      have ht_in : t.1 ∈ (SmallComps Gx (minCompSize G)).image Subtype.val := by
        rw [himg]; exact Finset.mem_erase.mpr ⟨htx, Finset.mem_erase.mpr ⟨htc, htB⟩⟩
      obtain ⟨u, hu, hut⟩ := Finset.mem_image.mp ht_in
      refine ⟨u, hu, ?_⟩
      show G.Adj w.1 u.1
      rw [hwc, hut, ← hsc]
      exact hadj

-- Lemma S2 (internal block of size m + 1 has strictly smaller SmallComps!)
lemma smallComps_del_card_lt_of_internal {W : Type} [Fintype W] {G : SimpleGraph W}
    (hconn : G.Connected) (hsep : ∃ c : W, CutVertex G c)
    {x : W} (hx : ¬ CutVertex G x) {Bx : Finset W} (hBx : IsBlock G Bx) (hxBx : x ∈ Bx)
    (hBcard : Bx.card = minCompSize G + 1)
    (hnotEB : ¬ ∃ c : W, IsEndBlock G Bx c) :
    (SmallComps (G.induce {u : W | u ≠ x}) (minCompSize G)).card < minCompSize G - 1 := by
  obtain ⟨c₁, hc₁B, hc₁cut⟩ := exists_cutVertex_in_block hconn hsep hBx
  have hex₂ : ∃ c₂ ∈ Bx, CutVertex G c₂ ∧ c₂ ≠ c₁ := by
    by_contra hall; push Not at hall
    exact hnotEB ⟨c₁, hBx, hc₁B, hc₁cut, fun y hy hcut => hall y hy hcut⟩
  obtain ⟨c₂, hc₂B, hc₂cut, hc₂₁⟩ := hex₂
  have hc₁x : c₁ ≠ x := fun h => hx (h ▸ hc₁cut)
  have hc₂x : c₂ ≠ x := fun h => hx (h ▸ hc₂cut)
  have hsub : (SmallComps (G.induce {u : W | u ≠ x}) (minCompSize G)).image Subtype.val ⊆
      ((Bx.erase x).erase c₁).erase c₂ := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    have ⟨hu1, hu2⟩ := smallComps_del_subset_nonCut_in_block hconn hsep hx hBx hxBx hBcard u hu
    exact Finset.mem_erase.mpr ⟨fun h => hu2 (h ▸ hc₂cut),
      Finset.mem_erase.mpr ⟨fun h => hu2 (h ▸ hc₁cut), hu1⟩⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc₂₁, Finset.mem_erase.mpr ⟨hc₂x, hc₂B⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc₁x, hc₁B⟩),
      Finset.card_erase_of_mem hxBx, hBcard] at hle
  have hge3 : 3 ≤ Bx.card := by
    have hsub3 : ({x, c₁, c₂} : Finset W) ⊆ Bx := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({x, c₁, c₂} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hc₁x.symm, hc₂x.symm]),
          Finset.card_pair hc₂₁.symm]
    exact hcard3 ▸ Finset.card_le_card hsub3
  omega

-- Section 5: Pruned Set, Gluing Lemma, and Final 3-Case Reconstruction

noncomputable def prunedSet {W : Type} [Fintype W] (B : Finset W) (c : W) : Finset W :=
  insert c (Finset.univ \ B)

lemma mem_prunedSet {W : Type} [Fintype W] {B : Finset W} {c x : W} :
    x ∈ prunedSet B c ↔ x = c ∨ x ∉ B := by
  simp [prunedSet]

lemma self_mem_prunedSet {W : Type} [Fintype W] (B : Finset W) (c : W) :
    c ∈ prunedSet B c := Finset.mem_insert_self _ _

lemma prunedSet_boundary {W : Type} [Fintype W] {G : SimpleGraph W}
    {B : Finset W} {c : W} (hEB : IsEndBlock G B c) :
    ∀ u ∈ (prunedSet B c : Set W), ∀ v ∉ (prunedSet B c : Set W), G.Adj u v → u = c := by
  intro u hu v hv huv
  have hvB : v ∈ B := by
    by_contra h
    exact hv (mem_prunedSet.mpr (Or.inr h))
  have hvc : v ≠ c := fun h => hv (h ▸ self_mem_prunedSet B c)
  have hvnc : ¬ CutVertex G v := fun hcut => hvc (hEB.2.2.2 v hvB hcut)
  have huB : u ∈ B := adj_mem_block_of_nonCut hEB.1 hvB hvnc huv.symm
  rcases mem_prunedSet.mp hu with rfl | hunotB
  · rfl
  · exact absurd huB hunotB

lemma prunedSet_connected {W : Type} [Fintype W] {G : SimpleGraph W}
    (hconn : G.Connected) {B : Finset W} {c : W} (hEB : IsEndBlock G B c) :
    (G.induce (prunedSet B c : Set W)).Connected := by
  have : Nonempty (prunedSet B c : Set W) := ⟨⟨c, self_mem_prunedSet B c⟩⟩
  refine ⟨fun a b => ?_⟩
  exact reachable_induce_of_boundary (prunedSet B c : Set W) c (prunedSet_boundary hEB)
    a.2 b.2 (hconn.preconnected a.1 b.1)

lemma prunedSet_card_ge {W : Type} [Fintype W] {G : SimpleGraph W}
    {B : Finset W} {c : W} (hEB : IsEndBlock G B c) :
    minCompSize G + 1 ≤ (prunedSet B c).card := by
  -- Pick a vertex v₀ ∉ B (since B.card < Fintype.card W)
  have hlt : B.card < Fintype.card W := block_card_lt_card ⟨c, hEB.2.2.1⟩ hEB.1
  have hpos : 0 < (Finset.univ \ B).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]; omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
  have hv₀B : v₀ ∉ B := (Finset.mem_sdiff.mp hv₀).2
  have hv₀c : v₀ ≠ c := fun h => hv₀B (h ▸ hEB.2.1)
  have hsub : insert c (delComp G c v₀ hv₀c) ⊆ prunedSet B c := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hzc | hzK
    · rw [hzc]; exact self_mem_prunedSet B c
    · refine mem_prunedSet.mpr (Or.inr ?_)
      intro hzB
      have hzc : z ≠ c := ne_of_mem_delComp hzK
      have h1 : delComp G c z hzc = B.erase c := delComp_eq_of_isEndBlock hEB (Finset.mem_erase.mpr ⟨hzc, hzB⟩)
      have h2 : delComp G c z hzc = delComp G c v₀ hv₀c := delComp_eq_of_mem G c v₀ z hv₀c hzc hzK
      have : v₀ ∈ B.erase c := h1 ▸ h2 ▸ self_mem_delComp G c v₀ hv₀c
      exact hv₀B (Finset.mem_erase.mp this).2
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (not_mem_delComp_self G c v₀ hv₀c)] at h1
  have h2 := minCompSize_le hEB.2.2.1 hv₀c
  omega

-- Key Helper: Any non-separable subset lies either in B or in prunedSet B c!
lemma isNonSep_subset_of_endBlock {W : Type} [Fintype W] {G : SimpleGraph W}
    {B : Finset W} {c : W} (hEB : IsEndBlock G B c) {S : Finset W} (hS : IsNonSep G S) :
    S ⊆ B ∨ S ⊆ prunedSet B c := by
  by_contra hboth
  push Not at hboth
  obtain ⟨h1, h2⟩ := hboth
  rw [Finset.not_subset] at h1 h2
  obtain ⟨b, hbS, hbnotB⟩ := h1
  obtain ⟨a, haS, hanotP⟩ := h2
  have haB : a ∈ B := by by_contra h; exact hanotP (mem_prunedSet.mpr (Or.inr h))
  have hac : a ≠ c := fun h => hanotP (h ▸ self_mem_prunedSet B c)
  have hbc : b ≠ c := fun h => hbnotB (h ▸ hEB.2.1)
  have hr : (G.induce {t : W | t ≠ c}).Reachable ⟨a, hac⟩ ⟨b, hbc⟩ := by
    by_cases hcS : c ∈ S
    · obtain ⟨q⟩ := (hS.2.2 c hcS).preconnected
        ⟨a, Finset.mem_erase.mpr ⟨hac, haS⟩⟩ ⟨b, Finset.mem_erase.mpr ⟨hbc, hbS⟩⟩
      let emb : (G.induce ((S.erase c : Finset W) : Set W)) →g (G.induce {t : W | t ≠ c}) :=
        ⟨fun t => ⟨t.1, (Finset.mem_erase.mp t.2).1⟩, fun h => h⟩
      exact ⟨q.map emb⟩
    · obtain ⟨q⟩ := hS.2.1.preconnected ⟨a, haS⟩ ⟨b, hbS⟩
      let emb : (G.induce (S : Set W)) →g (G.induce {t : W | t ≠ c}) :=
        ⟨fun t => ⟨t.1, fun h => hcS (h ▸ t.2)⟩, fun h => h⟩
      exact ⟨q.map emb⟩
  have hbK : b ∈ delComp G c a hac := (mem_delComp G c a hac b).mpr ⟨hbc, hr⟩
  rw [delComp_eq_of_isEndBlock hEB (Finset.mem_erase.mpr ⟨hac, haB⟩)] at hbK
  exact hbnotB (Finset.mem_erase.mp hbK).2

-- Gluing Lemma!
lemma iso_of_endBlock_and_pruned {V : Type} [Fintype V] {G H : SimpleGraph V}
    {B B' : Finset V} {c c' : V} (hEB : IsEndBlock G B c) (hEB' : IsEndBlock H B' c')
    (hP : RootedIso (G.induce (prunedSet B c : Set V)) ⟨c, self_mem_prunedSet B c⟩
                    (H.induce (prunedSet B' c' : Set V)) ⟨c', self_mem_prunedSet B' c'⟩)
    (hB : RootedIso (G.induce (B : Set V)) ⟨c, hEB.2.1⟩
                    (H.induce (B' : Set V)) ⟨c', hEB'.2.1⟩) :
    Nonempty (G ≃g H) := by
  obtain ⟨φP, hφP⟩ := hP
  obtain ⟨φB, hφB⟩ := hB
  let f : V → V := fun x =>
    if hx : x ∈ B then (φB ⟨x, hx⟩).1
    else (φP ⟨x, mem_prunedSet.mpr (Or.inr hx)⟩).1
  let g : V → V := fun y =>
    if hy : y ∈ B' then (φB.symm ⟨y, hy⟩).1
    else (φP.symm ⟨y, mem_prunedSet.mpr (Or.inr hy)⟩).1
  have hfc : f c = c' := by
    simp only [f, dif_pos hEB.2.1]
    exact congrArg Subtype.val hφB
  have hgc : g c' = c := by
    simp only [g, dif_pos hEB'.2.1]
    have : φB.symm ⟨c', hEB'.2.1⟩ = ⟨c, hEB.2.1⟩ := by
      rw [← hφB, φB.symm_apply_apply]
    exact congrArg Subtype.val this
  have hφP_symm : φP.symm ⟨c', self_mem_prunedSet B' c'⟩ = ⟨c, self_mem_prunedSet B c⟩ := by
    rw [← hφP, φP.symm_apply_apply]
  have hf_out : ∀ x (hx : x ∉ B), f x ∉ B' := by
    intro x hx hfxB'
    have hfx_eq : f x = (φP ⟨x, mem_prunedSet.mpr (Or.inr hx)⟩).1 := dif_neg hx
    have hfx_mem : (φP ⟨x, mem_prunedSet.mpr (Or.inr hx)⟩).1 ∈ prunedSet B' c' :=
      (φP ⟨x, mem_prunedSet.mpr (Or.inr hx)⟩).2
    rcases mem_prunedSet.mp hfx_mem with h1 | h2
    · have hsub : φP ⟨x, mem_prunedSet.mpr (Or.inr hx)⟩ = ⟨c', self_mem_prunedSet B' c'⟩ := Subtype.ext h1
      have hxc : x = c := congrArg Subtype.val (φP.injective (hsub.trans hφP.symm))
      exact hx (hxc ▸ hEB.2.1)
    · exact h2 (hfx_eq ▸ hfxB')
  have hg_out : ∀ y (hy : y ∉ B'), g y ∉ B := by
    intro y hy hgyB
    have hgy_eq : g y = (φP.symm ⟨y, mem_prunedSet.mpr (Or.inr hy)⟩).1 := dif_neg hy
    have hgy_mem : (φP.symm ⟨y, mem_prunedSet.mpr (Or.inr hy)⟩).1 ∈ prunedSet B c :=
      (φP.symm ⟨y, mem_prunedSet.mpr (Or.inr hy)⟩).2
    rcases mem_prunedSet.mp hgy_mem with h1 | h2
    · have hsub : φP.symm ⟨y, mem_prunedSet.mpr (Or.inr hy)⟩ = ⟨c, self_mem_prunedSet B c⟩ := Subtype.ext h1
      have hyc : y = c' := congrArg Subtype.val (φP.symm.injective (hsub.trans hφP_symm.symm))
      exact hy (hyc ▸ hEB'.2.1)
    · exact h2 (hgy_eq ▸ hgyB)
  have hleft : Function.LeftInverse g f := by
    intro x
    by_cases hx : x ∈ B
    · have hfxB' : f x ∈ B' := by simp only [f, dif_pos hx]; exact (φB ⟨x, hx⟩).2
      simp only [g, dif_pos hfxB']
      have hsub : (⟨f x, hfxB'⟩ : (B' : Set V)) = φB ⟨x, hx⟩ := Subtype.ext (dif_pos hx)
      rw [hsub, φB.symm_apply_apply]
    · have hfx_not : f x ∉ B' := hf_out x hx
      simp only [g, dif_neg hfx_not]
      have hsub : (⟨f x, mem_prunedSet.mpr (Or.inr hfx_not)⟩ : (prunedSet B' c' : Set V)) =
          φP ⟨x, mem_prunedSet.mpr (Or.inr hx)⟩ := Subtype.ext (dif_neg hx)
      rw [hsub, φP.symm_apply_apply]
  have hright : Function.RightInverse g f := by
    intro y
    by_cases hy : y ∈ B'
    · have hgyB : g y ∈ B := by simp only [g, dif_pos hy]; exact (φB.symm ⟨y, hy⟩).2
      simp only [f, dif_pos hgyB]
      have hsub : (⟨g y, hgyB⟩ : (B : Set V)) = φB.symm ⟨y, hy⟩ := Subtype.ext (dif_pos hy)
      rw [hsub, φB.apply_symm_apply]
    · have hgy_not : g y ∉ B := hg_out y hy
      simp only [f, dif_neg hgy_not]
      have hsub : (⟨g y, mem_prunedSet.mpr (Or.inr hgy_not)⟩ : (prunedSet B c : Set V)) =
          φP.symm ⟨y, mem_prunedSet.mpr (Or.inr hy)⟩ := Subtype.ext (dif_neg hy)
      rw [hsub, φP.apply_symm_apply]
  refine ⟨⟨⟨f, g, hleft, hright⟩, ?_⟩⟩
  intro a b
  show H.Adj (f a) (f b) ↔ G.Adj a b
  by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
  · simp only [f, dif_pos ha, dif_pos hb]
    exact φB.map_adj_iff (v := ⟨a, ha⟩) (w := ⟨b, hb⟩)
  · by_cases hac : a = c
    · subst hac
      have hfa : f a = (φP ⟨a, self_mem_prunedSet B a⟩).1 := hfc.trans (congrArg Subtype.val hφP).symm
      have hfb : f b = (φP ⟨b, mem_prunedSet.mpr (Or.inr hb)⟩).1 := dif_neg hb
      rw [hfa, hfb]
      exact φP.map_adj_iff (v := ⟨a, self_mem_prunedSet B a⟩) (w := ⟨b, mem_prunedSet.mpr (Or.inr hb)⟩)
    · have hGno : ¬ G.Adj a b := fun hadj =>
        hb (adj_mem_block_of_nonCut hEB.1 ha (fun hcut => hac (hEB.2.2.2 a ha hcut)) hadj)
      have hfaB' : f a ∈ B' := by simp only [f, dif_pos ha]; exact (φB ⟨a, ha⟩).2
      have hfac' : f a ≠ c' := by
        intro h
        have hsub : φB ⟨a, ha⟩ = ⟨c', hEB'.2.1⟩ := Subtype.ext ((dif_pos ha).symm.trans h)
        exact hac (congrArg Subtype.val (φB.injective (hsub.trans hφB.symm)))
      have hHno : ¬ H.Adj (f a) (f b) := fun hadj =>
        hf_out b hb (adj_mem_block_of_nonCut hEB'.1 hfaB' (fun hcut => hfac' (hEB'.2.2.2 (f a) hfaB' hcut)) hadj)
      exact ⟨fun h => absurd h hHno, fun h => absurd h hGno⟩
  · by_cases hbc : b = c
    · subst hbc
      have hfb : f b = (φP ⟨b, self_mem_prunedSet B b⟩).1 := hfc.trans (congrArg Subtype.val hφP).symm
      have hfa : f a = (φP ⟨a, mem_prunedSet.mpr (Or.inr ha)⟩).1 := dif_neg ha
      rw [hfa, hfb]
      exact φP.map_adj_iff (v := ⟨a, mem_prunedSet.mpr (Or.inr ha)⟩) (w := ⟨b, self_mem_prunedSet B b⟩)
    · have hGno : ¬ G.Adj a b := fun hadj =>
        ha (adj_mem_block_of_nonCut hEB.1 hb (fun hcut => hbc (hEB.2.2.2 b hb hcut)) hadj.symm)
      have hfbB' : f b ∈ B' := by simp only [f, dif_pos hb]; exact (φB ⟨b, hb⟩).2
      have hfbc' : f b ≠ c' := by
        intro h
        have hsub : φB ⟨b, hb⟩ = ⟨c', hEB'.2.1⟩ := Subtype.ext ((dif_pos hb).symm.trans h)
        exact hbc (congrArg Subtype.val (φB.injective (hsub.trans hφB.symm)))
      have hHno : ¬ H.Adj (f a) (f b) := fun hadj =>
        hf_out a ha (adj_mem_block_of_nonCut hEB'.1 hfbB' (fun hcut => hfbc' (hEB'.2.2.2 (f b) hfbB' hcut)) hadj.symm)
      exact ⟨fun h => absurd h hHno, fun h => absurd h hGno⟩
  · simp only [f, dif_neg ha, dif_neg hb]
    exact φP.map_adj_iff (v := ⟨a, mem_prunedSet.mpr (Or.inr ha)⟩) (w := ⟨b, mem_prunedSet.mpr (Or.inr hb)⟩)

-- MinEBVerts, MinEndBlocks, and Pruned RootedIso from Deck

noncomputable def minEBVerts {W : Type} [Fintype W] (G : SimpleGraph W) : Finset W :=
  Finset.univ.filter fun x : W =>
    ∃ B : Finset W, ∃ c : W, IsEndBlock G B c ∧ B.card = minCompSize G + 1 ∧ x ∈ B.erase c

noncomputable def minEndBlocks {W : Type} [Fintype W] (G : SimpleGraph W) : Finset (Finset W) :=
  Finset.univ.filter fun B : Finset W => B.card = minCompSize G + 1 ∧ ∃ c : W, IsEndBlock G B c

lemma mem_minEBVerts_iff {W : Type} [Fintype W] {G : SimpleGraph W}
    (hconn : G.Connected) (hW : 2 ≤ Fintype.card W)
    (hdeg : ∀ v : W, 2 ≤ (G.neighborSet v).ncard) (hsep : ∃ c : W, CutVertex G c) (x : W) :
    x ∈ minEBVerts G ↔
      ¬ CutVertex G x ∧
      (∃ B : Finset W, IsBlock G B ∧ x ∈ B ∧ B.card = minCompSize G + 1) ∧
      (SmallComps (G.induce {u : W | u ≠ x}) (minCompSize G)).card = minCompSize G - 1 := by
  simp only [minEBVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨B, c, hEB, hBcard, hx⟩
    have hxnc : ¬ CutVertex G x := fun hcut =>
      (Finset.mem_erase.mp hx).1 (hEB.2.2.2 x (Finset.mem_erase.mp hx).2 hcut)
    have hS1 := smallComps_del_of_minEndBlock hconn hW hdeg hEB hBcard hx
    exact ⟨hxnc, ⟨B, hEB.1, (Finset.mem_erase.mp hx).2, hBcard⟩, hS1.2.1⟩
  · rintro ⟨hxnc, ⟨B, hB, hxB, hBcard⟩, hSCcard⟩
    by_cases hEB : ∃ c : W, IsEndBlock G B c
    · obtain ⟨c, hc⟩ := hEB
      have hxc : x ≠ c := fun h => hxnc (h ▸ hc.2.2.1)
      exact ⟨B, c, hc, hBcard, Finset.mem_erase.mpr ⟨hxc, hxB⟩⟩
    · have hlt := smallComps_del_card_lt_of_internal hconn hsep hxnc hB hxB hBcard hEB
      omega

lemma sigma_mem_minEBVerts {V : Type} [Fintype V] {G H : SimpleGraph V}
    (hV : 5 ≤ Fintype.card V) (hGc : G.Connected) (hHc : H.Connected)
    (hdegG : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) (hdegH : ∀ v : V, 2 ≤ (H.neighborSet v).ncard)
    (hsepG : ∃ c : V, CutVertex G c) (hsepH : ∃ c : V, CutVertex H c)
    (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    (x : V) : x ∈ minEBVerts G ↔ σ x ∈ minEBVerts H := by
  have hm : minCompSize G = minCompSize H := minCompSize_eq_of_sameDeck σ hσ
  rw [mem_minEBVerts_iff hGc (by omega) hdegG hsepG x,
      mem_minEBVerts_iff hHc (by omega) hdegH hsepH (σ x)]
  obtain ⟨φ⟩ := hσ x
  have hSC : (SmallComps (G.induce {u : V | u ≠ x}) (minCompSize G)).card =
      (SmallComps (H.induce {u : V | u ≠ σ x}) (minCompSize H)).card := by
    rw [← hm, ← smallComps_image_iso φ (minCompSize G), Finset.card_image_of_injective _ φ.injective]
  have hcut : ¬ CutVertex G x ↔ ¬ CutVertex H (σ x) :=
    not_congr (cutVertex_iff_of_sameDeck σ hσ x)
  constructor
  · rintro ⟨hxnc, ⟨Bx, hBx, hxBx, hBcard⟩, hsc⟩
    have hync : ¬ CutVertex H (σ x) := hcut.mp hxnc
    obtain ⟨By, ⟨hBy, hyBy⟩, _⟩ := exists_unique_block_of_nonCut hHc (by omega) hync
    have hcard_eq := block_card_eq_of_sameDeck σ hσ hsepG hsepH hxnc hBx hxBx hBy hyBy
    exact ⟨hync, ⟨By, hBy, hyBy, by omega⟩, by omega⟩
  · rintro ⟨hync, ⟨By, hBy, hyBy, hBcard⟩, hsc⟩
    have hxnc : ¬ CutVertex G x := hcut.mpr hync
    obtain ⟨Bx, ⟨hBx, hxBx⟩, _⟩ := exists_unique_block_of_nonCut hGc (by omega) hxnc
    have hcard_eq := block_card_eq_of_sameDeck σ hσ hsepG hsepH hxnc hBx hxBx hBy hyBy
    exact ⟨hxnc, ⟨Bx, hBx, hxBx, by omega⟩, by omega⟩

lemma pruned_rootedIso_of_minEBVert {V : Type} [Fintype V] {G H : SimpleGraph V}
    (hV : 5 ≤ Fintype.card V) (hGc : G.Connected) (hHc : H.Connected)
    (hdegG : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) (hdegH : ∀ v : V, 2 ≤ (H.neighborSet v).ncard)
    (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    {x : V} {B B' : Finset V} {c c' : V}
    (hEB : IsEndBlock G B c) (hBcard : B.card = minCompSize G + 1) (hx : x ∈ B.erase c)
    (hEB' : IsEndBlock H B' c') (hB'card : B'.card = minCompSize H + 1) (hy : σ x ∈ B'.erase c') :
    RootedIso (G.induce (prunedSet B c : Set V)) ⟨c, self_mem_prunedSet B c⟩
              (H.induce (prunedSet B' c' : Set V)) ⟨c', self_mem_prunedSet B' c'⟩ := by
  let m := minCompSize G
  have hm : m = minCompSize H := minCompSize_eq_of_sameDeck σ hσ
  obtain ⟨φ⟩ := hσ x
  let Gx := G.induce {u : V | u ≠ x}
  let Hy := H.induce {u : V | u ≠ σ x}
  have hS1G := smallComps_del_of_minEndBlock hGc (by omega) hdegG hEB hBcard hx
  have hS1H := smallComps_del_of_minEndBlock hHc (by omega) hdegH hEB' hB'card hy
  let PG : Finset {u : V | u ≠ x} := Finset.univ \ SmallComps Gx m
  let PH : Finset {u : V | u ≠ σ x} := Finset.univ \ SmallComps Hy m
  have hPG_img : PG.image Subtype.val = prunedSet B c := by
    ext z
    simp only [PG, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, Subtype.exists,
      mem_prunedSet]
    constructor
    · rintro ⟨a, hax, ha_not, rfl⟩
      by_cases haB : a ∈ B
      · by_cases hac : a = c
        · exact Or.inl hac
        · exfalso
          have h1 : a ∈ (SmallComps Gx m).image Subtype.val := by
            rw [hS1G.1]; exact Finset.mem_erase.mpr ⟨hax, Finset.mem_erase.mpr ⟨hac, haB⟩⟩
          obtain ⟨u, hu, hua⟩ := Finset.mem_image.mp h1
          have hueq : u = ⟨a, hax⟩ := Subtype.ext hua
          exact ha_not (hueq ▸ hu)
      · exact Or.inr haB
    · intro hz
      have hzx : z ≠ x := by
        rintro rfl
        rcases hz with hxc | hxnotB
        · exact (Finset.mem_erase.mp hx).1 hxc
        · exact hxnotB (Finset.mem_erase.mp hx).2
      refine ⟨z, hzx, ?_, rfl⟩
      intro hz_in
      have h1 : z ∈ (B.erase c).erase x := hS1G.1 ▸ Finset.mem_image_of_mem Subtype.val hz_in
      rcases hz with rfl | hznotB
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1 rfl
      · exact hznotB (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2
  have hPH_img : PH.image Subtype.val = prunedSet B' c' := by
    ext z
    simp only [PH, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, Subtype.exists,
      mem_prunedSet]
    constructor
    · rintro ⟨a, hay, ha_not, rfl⟩
      by_cases haB : a ∈ B'
      · by_cases hac : a = c'
        · exact Or.inl hac
        · exfalso
          have h1 : a ∈ (SmallComps Hy (minCompSize H)).image Subtype.val := by
            rw [hS1H.1]; exact Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hac, haB⟩⟩
          rw [← hm] at h1
          obtain ⟨u, hu, hua⟩ := Finset.mem_image.mp h1
          have hueq : u = ⟨a, hay⟩ := Subtype.ext hua
          exact ha_not (hueq ▸ hu)
      · exact Or.inr haB
    · intro hz
      have hzy : z ≠ σ x := by
        rintro rfl
        rcases hz with hyc | hynotB
        · exact (Finset.mem_erase.mp hy).1 hyc
        · exact hynotB (Finset.mem_erase.mp hy).2
      refine ⟨z, hzy, ?_, rfl⟩
      intro hz_in
      have h1 : z ∈ (B'.erase c').erase (σ x) :=
        hS1H.1 ▸ Finset.mem_image_of_mem Subtype.val (hm ▸ hz_in)
      rcases hz with rfl | hznotB
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1 rfl
      · exact hznotB (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2
  have hφPG : PG.image φ = PH := by
    have hsc := smallComps_image_iso φ m
    ext y
    simp only [PG, PH, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha_not, rfl⟩ hmem
      rw [← hsc] at hmem
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hmem
      exact ha_not (φ.injective hba ▸ hb)
    · intro hy_not
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      intro hmem
      exact hy_not (hsc ▸ Finset.mem_image.mpr ⟨φ.symm y, hmem, φ.apply_symm_apply y⟩)
  let cG : {u : V | u ≠ x} := ⟨c, (Finset.mem_erase.mp hx).1.symm⟩
  let cH : {u : V | u ≠ σ x} := ⟨c', (Finset.mem_erase.mp hy).1.symm⟩
  have hcG_bd : cG ∉ SmallComps Gx m ∧ ∃ u ∈ SmallComps Gx m, Gx.Adj cG u :=
    (hS1G.2.2 cG).mpr rfl
  have hφc : φ cG = cH := by
    apply Subtype.ext
    refine (hS1H.2.2 (φ cG)).mp ?_
    rw [← hm]
    refine ⟨?_, ?_⟩
    · intro hmem
      rw [← smallComps_image_iso φ m] at hmem
      obtain ⟨u, hu, huc⟩ := Finset.mem_image.mp hmem
      exact hcG_bd.1 (φ.injective huc ▸ hu)
    · obtain ⟨u, hu, hadj⟩ := hcG_bd.2
      exact ⟨φ u, smallComps_image_iso φ m ▸ Finset.mem_image_of_mem φ hu, φ.map_adj_iff.mpr hadj⟩
  have hcG_PG : cG ∈ PG := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcG_bd.1⟩
  have hcH_PH : cH ∈ PH := hφc ▸ hφPG ▸ Finset.mem_image_of_mem φ hcG_PG
  have r1 : RootedIso (G.induce (prunedSet B c : Set V)) ⟨c, self_mem_prunedSet B c⟩
      (Gx.induce (PG : Set {u : V | u ≠ x})) ⟨cG, hcG_PG⟩ :=
    (rootedIso_induce_congr G hPG_img.symm c cG.1 (self_mem_prunedSet B c)
      (Finset.mem_image_of_mem Subtype.val hcG_PG) rfl).trans
      (rootedIso_induce_set {u : V | u ≠ x} G PG cG hcG_PG).symm
  have r2 : RootedIso (Gx.induce (PG : Set {u : V | u ≠ x})) ⟨cG, hcG_PG⟩
      (Hy.induce (PH : Set {u : V | u ≠ σ x})) ⟨cH, hcH_PH⟩ :=
    (rootedIso_induce_image φ PG cG hcG_PG).trans
      (rootedIso_induce_congr Hy hφPG (φ cG) cH (Finset.mem_image_of_mem φ hcG_PG) hcH_PH hφc)
  have r3 : RootedIso (Hy.induce (PH : Set {u : V | u ≠ σ x})) ⟨cH, hcH_PH⟩
      (H.induce (prunedSet B' c' : Set V)) ⟨c', self_mem_prunedSet B' c'⟩ :=
    (rootedIso_induce_set {u : V | u ≠ σ x} H PH cH hcH_PH).trans
      (rootedIso_induce_congr H hPH_img cH.1 c' (Finset.mem_image_of_mem Subtype.val hcH_PH)
        (self_mem_prunedSet B' c') rfl)
  exact (r1.trans r2).trans r3

lemma card_minEBVerts_eq {W : Type} [Fintype W] {G : SimpleGraph W} :
    (minEBVerts G).card = (minEndBlocks G).card * minCompSize G := by
  by_cases hne : (minEndBlocks G).Nonempty
  · obtain ⟨B_def, hB_def⟩ := hne
    obtain ⟨c_def, _⟩ := (Finset.mem_filter.mp hB_def).2.2
    let cutOf : Finset W → W := fun B =>
      if h : ∃ c : W, IsEndBlock G B c then Classical.choose h else c_def
    have hcut_spec : ∀ B ∈ minEndBlocks G, IsEndBlock G B (cutOf B) := by
      intro B hB
      have hex : ∃ c : W, IsEndBlock G B c := (Finset.mem_filter.mp hB).2.2
      simp only [cutOf, dif_pos hex]
      exact Classical.choose_spec hex
    have hpart : minEBVerts G = (minEndBlocks G).biUnion fun B => B.erase (cutOf B) := by
      ext x
      simp only [minEBVerts, minEndBlocks, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion]
      constructor
      · rintro ⟨B, c, hEB, hBcard, hx⟩
        have hBmem : B ∈ minEndBlocks G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBcard, ⟨c, hEB⟩⟩
        have hEB' := hcut_spec B hBmem
        have hceq : cutOf B = c := hEB.2.2.2 (cutOf B) hEB'.2.1 hEB'.2.2.1
        exact ⟨B, ⟨hBcard, ⟨c, hEB⟩⟩, hceq.symm ▸ hx⟩
      · rintro ⟨B, ⟨hBcard, hex⟩, hx⟩
        have hBmem : B ∈ minEndBlocks G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBcard, hex⟩
        exact ⟨B, cutOf B, hcut_spec B hBmem, hBcard, hx⟩
    have hdisj : Set.PairwiseDisjoint (minEndBlocks G : Set (Finset W)) fun B => B.erase (cutOf B) := by
      intro B₁ hB₁ B₂ hB₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hEB₁ := hcut_spec B₁ hB₁
      have hEB₂ := hcut_spec B₂ hB₂
      have hcutx : CutVertex G x := cutVertex_of_mem_two_blocks hEB₁.1 hEB₂.1 hne
        (Finset.mem_erase.mp hx₁).2 (Finset.mem_erase.mp hx₂).2
      exact (Finset.mem_erase.mp hx₁).1 (hEB₁.2.2.2 x (Finset.mem_erase.mp hx₁).2 hcutx)
    rw [hpart, Finset.card_biUnion hdisj]
    have hconst : ∀ B ∈ minEndBlocks G, (B.erase (cutOf B)).card = minCompSize G := by
      intro B hB
      have hEB := hcut_spec B hB
      have hBc : B.card = minCompSize G + 1 := (Finset.mem_filter.mp hB).2.1
      rw [Finset.card_erase_of_mem hEB.2.1, hBc]; omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hve : minEBVerts G = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨B, c, hEB, hBc, _⟩ := (Finset.mem_filter.mp hx).2
      have hmem : B ∈ minEndBlocks G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBc, ⟨c, hEB⟩⟩
      rw [hne] at hmem; exact Finset.notMem_empty _ hmem
    rw [hne, hve]; simp

lemma card_minEndBlocks_eq_of_sameDeck {V : Type} [Fintype V] {G H : SimpleGraph V}
    (hV : 5 ≤ Fintype.card V) (hGc : G.Connected) (hHc : H.Connected)
    (hdegG : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) (hdegH : ∀ v : V, 2 ≤ (H.neighborSet v).ncard)
    (hsepG : ∃ c : V, CutVertex G c) (hsepH : ∃ c : V, CutVertex H c)
    (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v}))) :
    (minEndBlocks G).card = (minEndBlocks H).card := by
  have hm : minCompSize G = minCompSize H := minCompSize_eq_of_sameDeck σ hσ
  have hm_pos : 0 < minCompSize G := by have := two_le_minCompSize hsepG (by omega) hdegG; omega
  have hv_eq : (minEBVerts G).card = (minEBVerts H).card := by
    apply Finset.card_bij (fun x _ => σ x)
    · intro x hx; exact (sigma_mem_minEBVerts hV hGc hHc hdegG hdegH hsepG hsepH σ hσ x).mp hx
    · intro x₁ _ x₂ _ h; exact σ.injective h
    · intro y hy
      refine ⟨σ.symm y, (sigma_mem_minEBVerts hV hGc hHc hdegG hdegH hsepG hsepH σ hσ (σ.symm y)).mpr
        (by simpa using hy), σ.apply_symm_apply y⟩
  rw [card_minEBVerts_eq, card_minEBVerts_eq, ← hm] at hv_eq
  exact Nat.eq_of_mul_eq_mul_right hm_pos hv_eq

-- Case 1 Helpers: Rooted End-Blocks of G - y for y ∉ B_0

noncomputable def rootedEBCount {W U : Type} [Fintype W] (K : SimpleGraph W)
    (R : SimpleGraph U) (r : U) : ℕ :=
  ((blocksFinset K).filter fun B : Finset W =>
    ∃ c : W, ∃ hEB : IsEndBlock K B c,
      RootedIso (K.induce (B : Set W)) ⟨c, hEB.2.1⟩ R r).card

lemma rootedEBCount_eq_of_iso {α β U : Type} [Fintype α] [Fintype β]
    {K₁ : SimpleGraph α} {K₂ : SimpleGraph β} (φ : K₁ ≃g K₂)
    (R : SimpleGraph U) (r : U) :
    rootedEBCount K₁ R r = rootedEBCount K₂ R r := by
  unfold rootedEBCount
  apply Finset.card_bij (fun B _ => B.image φ)
  · intro B hB
    obtain ⟨hBb, c, hEB, hri⟩ := Finset.mem_filter.mp hB
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isBlock_image_of_iso φ).mp (Finset.mem_filter.mp hBb).2⟩, φ c,
      (isEndBlock_image_of_iso φ).mp hEB, ?_⟩
    exact (rootedIso_induce_image φ B c hEB.2.1).symm.trans hri
  · intro B₁ _ B₂ _ h
    ext x; constructor <;> intro hx
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem φ hx)
      exact φ.injective hyx ▸ hy
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem φ hx)
      exact φ.injective hyx ▸ hy
  · intro B' hB'
    obtain ⟨hB'b, c', hEB', hri⟩ := Finset.mem_filter.mp hB'
    have hback : (B'.image φ.symm).image φ = B' := by
      ext y; simp only [Finset.mem_image]
      exact ⟨by rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
        fun hy => ⟨φ.symm y, ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩⟩
    refine ⟨B'.image φ.symm, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isBlock_image_of_iso φ.symm).mp (Finset.mem_filter.mp hB'b).2⟩, φ.symm c',
      (isEndBlock_image_of_iso φ.symm).mp hEB', ?_⟩, hback⟩
    exact (rootedIso_induce_image φ.symm B' c' hEB'.2.1).symm.trans hri

noncomputable def internEBCount {W U : Type} [Fintype W] (P : SimpleGraph W) (root y : W)
    (R : SimpleGraph U) (r : U) : ℕ :=
  let Py := P.induce {u : W | u ≠ y}
  ((blocksFinset Py).filter fun B : Finset {u : W | u ≠ y} =>
    ∃ c : {u : W | u ≠ y}, ∃ hcB : c ∈ B,
      (∀ w ∈ B, (w.1 = root ∨ CutVertex Py w) ↔ w = c) ∧
      RootedIso (Py.induce (B : Set {u : W | u ≠ y})) ⟨c, hcB⟩ R r).card

lemma internEBCount_eq_of_rootedIso {α β U : Type} [Fintype α] [Fintype β]
    {P₁ : SimpleGraph α} {r₁ : α} {P₂ : SimpleGraph β} {r₂ : β}
    (ψ : P₁ ≃g P₂) (hψ : ψ r₁ = r₂) (y : α) (R : SimpleGraph U) (r : U) :
    internEBCount P₁ r₁ y R r = internEBCount P₂ r₂ (ψ y) R r := by
  unfold internEBCount
  let φ := delIso ψ y
  apply Finset.card_bij (fun B _ => B.image φ)
  · intro B hB
    obtain ⟨hBb, c, hcB, huniq, hri⟩ := Finset.mem_filter.mp hB
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isBlock_image_of_iso φ).mp (Finset.mem_filter.mp hBb).2⟩, φ c,
      Finset.mem_image_of_mem φ hcB, ?_, (rootedIso_induce_image φ B c hcB).symm.trans hri⟩
    intro w hw
    obtain ⟨u, huB, rfl⟩ := Finset.mem_image.mp hw
    have h1 : (φ u).1 = r₂ ↔ u.1 = r₁ := by
      show ψ u.1 = r₂ ↔ u.1 = r₁
      rw [← hψ, ψ.injective.eq_iff]
    have h2 : CutVertex (P₂.induce {v : β | v ≠ ψ y}) (φ u) ↔
        CutVertex (P₁.induce {v : α | v ≠ y}) u := (cutVertex_iff_of_iso φ u).symm
    have h3 : φ u = φ c ↔ u = c := φ.injective.eq_iff
    rw [h1, h2, h3]
    exact huniq u huB
  · intro B₁ _ B₂ _ h
    ext x; constructor <;> intro hx
    · obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem φ hx)
      exact φ.injective hux ▸ hu
    · obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem φ hx)
      exact φ.injective hux ▸ hu
  · intro B' hB'
    obtain ⟨hB'b, c', hc'B', huniq', hri'⟩ := Finset.mem_filter.mp hB'
    have hback : (B'.image φ.symm).image φ = B' := by
      ext z; simp only [Finset.mem_image]
      exact ⟨by rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu,
        fun hz => ⟨φ.symm z, ⟨z, hz, rfl⟩, φ.apply_symm_apply z⟩⟩
    refine ⟨B'.image φ.symm, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isBlock_image_of_iso φ.symm).mp (Finset.mem_filter.mp hB'b).2⟩, φ.symm c',
      Finset.mem_image_of_mem φ.symm hc'B', ?_,
      (rootedIso_induce_image φ.symm B' c' hc'B').symm.trans hri'⟩, hback⟩
    intro u hu
    obtain ⟨w, hwB', rfl⟩ := Finset.mem_image.mp hu
    have h1 : (φ.symm w).1 = r₁ ↔ w.1 = r₂ := by
      show ψ.symm w.1 = r₁ ↔ w.1 = r₂
      rw [← hψ]; exact ⟨fun h => by rw [← h, ψ.apply_symm_apply], fun h => by rw [h, ψ.symm_apply_apply]⟩
    have h2 : CutVertex (P₁.induce {v : α | v ≠ y}) (φ.symm w) ↔
        CutVertex (P₂.induce {v : β | v ≠ ψ y}) w := (cutVertex_iff_of_iso φ.symm w).symm
    have h3 : φ.symm w = φ.symm c' ↔ w = c' := φ.symm.injective.eq_iff
    rw [h1, h2, h3]
    exact huniq' w hwB'

-- Key Case 1 Decomposition: for any y ∈ prunedSet B₀ c₀ \ {c₀} with ¬ CutVertex G y,
-- rootedEBCount (G - y) R r = (if RootedIso (G[B₀], c₀) R r then 1 else 0) + internEBCount (G[prunedSet B₀ c₀]) c₀ y R r!
set_option maxHeartbeats 800000 in
lemma rootedEBCount_del_outside_endBlock {V U : Type} [Fintype V] {G : SimpleGraph V}
    (_hconn : G.Connected) (hW : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    {B₀ : Finset V} {c₀ : V} (hEB₀ : IsEndBlock G B₀ c₀)
    {y : V} (hyP : y ∈ prunedSet B₀ c₀) (hyc : y ≠ c₀) (hync : ¬ CutVertex G y)
    (R : SimpleGraph U) (r : U) :
    rootedEBCount (G.induce {u : V | u ≠ y}) R r =
      (if RootedIso (G.induce (B₀ : Set V)) ⟨c₀, hEB₀.2.1⟩ R r then 1 else 0) +
      internEBCount (G.induce (prunedSet B₀ c₀ : Set V)) ⟨c₀, self_mem_prunedSet B₀ c₀⟩ ⟨y, hyP⟩ R r := by
  let Gy := G.induce {u : V | u ≠ y}
  let P := G.induce (prunedSet B₀ c₀ : Set V)
  let Py := P.induce {u : (prunedSet B₀ c₀ : Set V) | u ≠ ⟨y, hyP⟩}
  have hyB₀ : y ∉ B₀ := by
    intro h
    rcases mem_prunedSet.mp hyP with h1 | h2
    · exact hyc h1
    · exact h2 h
  have hGy_conn : Gy.Connected := by
    by_contra h; exact hync h
  have hPy_conn : Py.Connected := by
    -- Py ≃ G[(prunedSet B₀ c₀).erase y], connected by boundary shortcut in Gy!
    let S : Set {u : V | u ≠ y} := {u | u.1 ∈ prunedSet B₀ c₀}
    have hcS : (⟨c₀, hyc.symm⟩ : {u : V | u ≠ y}) ∈ S := self_mem_prunedSet B₀ c₀
    have hbd : ∀ u ∈ S, ∀ v ∉ S, Gy.Adj u v → u = ⟨c₀, hyc.symm⟩ := fun u hu v hv hadj =>
      Subtype.ext (prunedSet_boundary hEB₀ u.1 hu v.1 hv hadj)
    have hSconn : (Gy.induce S).Connected := by
      have : Nonempty S := ⟨⟨⟨c₀, hyc.symm⟩, hcS⟩⟩
      exact ⟨fun a b => reachable_induce_of_boundary S ⟨c₀, hyc.symm⟩ hbd a.2 b.2
        (hGy_conn.preconnected a.1 b.1)⟩
    let e : (Gy.induce S) ≃g Py :=
      { toFun := fun x => ⟨⟨x.1.1, x.2⟩, fun h => x.1.2 (congrArg Subtype.val h)⟩
        invFun := fun x => ⟨⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩, x.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro a b; rfl }
    exact connected_of_iso e hSconn
  -- Lift B₀ into Gy
  let B₀' : Finset {u : V | u ≠ y} := Finset.univ.filter fun u => u.1 ∈ B₀
  have hB₀'_img : B₀'.image Subtype.val = B₀ := by
    ext z; simp only [B₀', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨a, _, ha, h⟩ => h ▸ ha, fun hz => ⟨z, fun h => hyB₀ (h ▸ hz), hz, rfl⟩⟩
  let c₀' : {u : V | u ≠ y} := ⟨c₀, hyc.symm⟩
  have hc₀'_B₀' : c₀' ∈ B₀' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEB₀.2.1⟩
  -- c₀' is a cut-vertex of Gy!
  have hc₀'_cut : CutVertex Gy c₀' := by
    have hposB : 0 < (B₀.erase c₀).card := by rw [Finset.card_erase_of_mem hEB₀.2.1]; have := hEB₀.1.1.1; omega
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hposB
    have hu₀c : u₀ ≠ c₀ := (Finset.mem_erase.mp hu₀).1
    have hu₀B : u₀ ∈ B₀ := (Finset.mem_erase.mp hu₀).2
    have hu₀y : u₀ ≠ y := fun h => hyB₀ (h ▸ hu₀B)
    have hPcard : minCompSize G + 1 ≤ (prunedSet B₀ c₀).card := prunedSet_card_ge hEB₀
    have hm2 : 2 ≤ minCompSize G := two_le_minCompSize ⟨c₀, hEB₀.2.2.1⟩ hW hdeg
    have hposP : 0 < (((prunedSet B₀ c₀).erase c₀).erase y).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyc, hyP⟩),
          Finset.card_erase_of_mem (self_mem_prunedSet B₀ c₀)]; omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hposP
    have hv₀y : v₀ ≠ y := (Finset.mem_erase.mp hv₀).1
    have hv₀c : v₀ ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₀).2).1
    have hv₀P : v₀ ∈ prunedSet B₀ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₀).2).2
    have hv₀notB : v₀ ∉ B₀ := by
      rcases mem_prunedSet.mp hv₀P with h1 | h2
      · exact absurd h1 hv₀c
      · exact h2
    intro hconn_c
    obtain ⟨p⟩ := hconn_c.preconnected
      ⟨⟨u₀, hu₀y⟩, fun h => hu₀c (congrArg Subtype.val h)⟩
      ⟨⟨v₀, hv₀y⟩, fun h => hv₀c (congrArg Subtype.val h)⟩
    let emb : (Gy.induce {z : {t : V | t ≠ y} | z ≠ c₀'}) →g (G.induce {t : V | t ≠ c₀}) :=
      ⟨fun t => ⟨t.1.1, fun h => t.2 (Subtype.ext h)⟩, fun h => h⟩
    have hv₀K : v₀ ∈ delComp G c₀ u₀ hu₀c := (mem_delComp G c₀ u₀ hu₀c v₀).mpr ⟨hv₀c, ⟨p.map emb⟩⟩
    rw [delComp_eq_of_isEndBlock hEB₀ hu₀] at hv₀K
    exact hv₀notB (Finset.mem_erase.mp hv₀K).2
  -- B₀' is an end-block of Gy with cut-vertex c₀'!
  have hEB₀'_Gy : IsEndBlock Gy B₀' c₀' := by
    have hB₀'_block : IsBlock Gy B₀' := by
      refine ⟨(isNonSep_del_iff B₀').mpr (hB₀'_img ▸ hEB₀.1.1), ?_⟩
      intro B'' hsub hns''
      have heq := hEB₀.1.2 (B''.image Subtype.val) (hB₀'_img ▸ Finset.image_subset_image hsub)
        ((isNonSep_del_iff B'').mp hns'')
      ext u; simp only [B₀', Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hu => heq ▸ Finset.mem_image_of_mem Subtype.val hu, fun hu => by
        have : u.1 ∈ B''.image Subtype.val := heq.symm ▸ hu
        obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp this; exact Subtype.ext hvu ▸ hv⟩
    refine ⟨hB₀'_block, hc₀'_B₀', hc₀'_cut, ?_⟩
    intro w hwB' hwcut
    by_contra hwc
    have hwc_val : w.1 ≠ c₀ := fun h => hwc (Subtype.ext h)
    have hwB : w.1 ∈ B₀ := (Finset.mem_filter.mp hwB').2
    apply hwcut
    -- Show Gy - w is connected: B₀ \ {w} reaches c₀, and Py reaches c₀!
    have : Nonempty {z : {t : V | t ≠ y} | z ≠ w} := ⟨⟨c₀', Ne.symm hwc⟩⟩
    refine ⟨fun a b => ?_⟩
    have hto : ∀ z : {z : {t : V | t ≠ y} | z ≠ w},
        (Gy.induce {z : {t : V | t ≠ y} | z ≠ w}).Reachable z ⟨c₀', Ne.symm hwc⟩ := by
      intro ⟨⟨z, hzy⟩, hzw⟩
      by_cases hzB : z ∈ B₀
      · have hzw' : z ≠ w.1 := fun h => hzw (Subtype.ext h)
        obtain ⟨q⟩ := (hEB₀.1.1.2.2 w.1 hwB).preconnected
          ⟨z, Finset.mem_erase.mpr ⟨hzw', hzB⟩⟩ ⟨c₀, Finset.mem_erase.mpr ⟨hwc_val.symm, hEB₀.2.1⟩⟩
        let emb : (G.induce ((B₀.erase w.1 : Finset V) : Set V)) →g
            (Gy.induce {t : {a : V | a ≠ y} | t ≠ w}) :=
          ⟨fun t => ⟨⟨t.1, fun h => hyB₀ (h ▸ (Finset.mem_erase.mp t.2).2)⟩,
            fun h => (Finset.mem_erase.mp t.2).1 (congrArg Subtype.val h)⟩, fun h => h⟩
        exact ⟨q.map emb⟩
      · have hzP : z ∈ prunedSet B₀ c₀ := mem_prunedSet.mpr (Or.inr hzB)
        obtain ⟨q⟩ := hPy_conn.preconnected
          ⟨⟨z, hzP⟩, fun h => hzy (congrArg Subtype.val h)⟩
          ⟨⟨c₀, self_mem_prunedSet B₀ c₀⟩, fun h => hyc.symm (congrArg Subtype.val h)⟩
        let emb : Py →g (Gy.induce {t : {a : V | a ≠ y} | t ≠ w}) :=
          ⟨fun t => ⟨⟨t.1.1, fun h => t.2 (Subtype.ext h)⟩, fun h => by
            have htw : t.1.1 = w.1 := congrArg Subtype.val h
            rcases mem_prunedSet.mp t.1.2 with h1 | h2
            · exact hwc_val (htw.symm.trans h1)
            · exact h2 (htw ▸ hwB)⟩, fun h => h⟩
        exact ⟨q.map emb⟩
    exact (hto a).trans (hto b).symm
  -- Cut-vertex equivalence for w ∈ Py: CutVertex Gy w ↔ w.1 = c₀ ∨ CutVertex Py w!
  have hcut_Py : ∀ w : {u : (prunedSet B₀ c₀ : Set V) | u ≠ ⟨y, hyP⟩},
      CutVertex Gy ⟨w.1.1, fun h => w.2 (Subtype.ext h)⟩ ↔ (w.1.1 = c₀ ∨ CutVertex Py w) := by
    intro w
    let w' : {u : V | u ≠ y} := ⟨w.1.1, fun h => w.2 (Subtype.ext h)⟩
    by_cases hwc : w.1.1 = c₀
    · have hw'eq : w' = c₀' := Subtype.ext hwc
      change CutVertex Gy w' ↔ w.1.1 = c₀ ∨ CutVertex Py w
      rw [hw'eq]
      exact ⟨fun _ => Or.inl hwc, fun _ => hc₀'_cut⟩
    · simp only [hwc, false_or]
      have hw_notB : w.1.1 ∉ B₀ := by
        rcases mem_prunedSet.mp w.1.2 with h1 | h2
        · exact absurd h1 hwc
        · exact h2
      apply not_congr
      constructor
      · intro hGy_w
        -- Shortcut any walk in Gy - w' to stay inside Py - w!
        let S : Set {u : {t : V | t ≠ y} | u ≠ w'} := {u | u.1.1 ∈ prunedSet B₀ c₀}
        have hc_in : (⟨c₀', fun h => hwc (congrArg Subtype.val h).symm⟩ : {u : {t : V | t ≠ y} | u ≠ w'}) ∈ S :=
          self_mem_prunedSet B₀ c₀
        have hbd : ∀ u ∈ S, ∀ v ∉ S, (Gy.induce {z : {t : V | t ≠ y} | z ≠ w'}).Adj u v →
            u = ⟨c₀', fun h => hwc (congrArg Subtype.val h).symm⟩ := fun u hu v hv hadj =>
          Subtype.ext (Subtype.ext (prunedSet_boundary hEB₀ u.1.1 hu v.1.1 hv hadj))
        have hSconn : ((Gy.induce {z : {t : V | t ≠ y} | z ≠ w'}).induce S).Connected := by
          have : Nonempty S := ⟨⟨⟨c₀', _⟩, hc_in⟩⟩
          exact ⟨fun a b => reachable_induce_of_boundary S ⟨c₀', _⟩ hbd a.2 b.2 (hGy_w.preconnected a.1 b.1)⟩
        let e : ((Gy.induce {z : {t : V | t ≠ y} | z ≠ w'}).induce S) ≃g
            (Py.induce {u : {a : (prunedSet B₀ c₀ : Set V) | a ≠ ⟨y, hyP⟩} | u ≠ w}) :=
          { toFun := fun x => ⟨⟨⟨x.1.1.1, x.2⟩, fun h => x.1.1.2 (congrArg Subtype.val h)⟩,
              fun h => x.1.2 (Subtype.ext (congrArg (fun z => z.1.1) h))⟩
            invFun := fun x => ⟨⟨⟨x.1.1.1, fun h => x.1.2 (Subtype.ext h)⟩,
              fun h => x.2 (Subtype.ext (Subtype.ext (congrArg (fun z : {t : V | t ≠ y} => z.1) h)))⟩, x.1.1.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := by intro a b; rfl }
        exact connected_of_iso e hSconn
      · intro hPy_w
        have : Nonempty {z : {t : V | t ≠ y} | z ≠ w'} := ⟨⟨c₀', fun h => hwc (congrArg Subtype.val h).symm⟩⟩
        refine ⟨fun a b => ?_⟩
        have hto : ∀ z : {z : {t : V | t ≠ y} | z ≠ w'},
            (Gy.induce {z : {t : V | t ≠ y} | z ≠ w'}).Reachable z
              ⟨c₀', fun h => hwc (congrArg Subtype.val h).symm⟩ := by
          intro ⟨⟨z, hzy⟩, hzw⟩
          by_cases hzB : z ∈ B₀
          · obtain ⟨q⟩ := hEB₀.1.1.2.1.preconnected ⟨z, hzB⟩ ⟨c₀, hEB₀.2.1⟩
            let emb : (G.induce (B₀ : Set V)) →g (Gy.induce {t : {a : V | a ≠ y} | t ≠ w'}) :=
              ⟨fun t => ⟨⟨t.1, fun h => hyB₀ (h ▸ t.2)⟩,
                fun h => hw_notB ((congrArg Subtype.val h).symm ▸ t.2)⟩, fun h => h⟩
            exact ⟨q.map emb⟩
          · have hzP : z ∈ prunedSet B₀ c₀ := mem_prunedSet.mpr (Or.inr hzB)
            let zP : {a : (prunedSet B₀ c₀ : Set V) | a ≠ ⟨y, hyP⟩} := ⟨⟨z, hzP⟩, fun h => hzy (congrArg Subtype.val h)⟩
            let cP : {a : (prunedSet B₀ c₀ : Set V) | a ≠ ⟨y, hyP⟩} := ⟨⟨c₀, self_mem_prunedSet B₀ c₀⟩, fun h => hyc.symm (congrArg Subtype.val h)⟩
            obtain ⟨q⟩ := hPy_w.preconnected
              ⟨zP, fun h => hzw (Subtype.ext (congrArg (fun a => a.1.1) h))⟩
              ⟨cP, fun h => hwc (congrArg (fun a => a.1.1) h).symm⟩
            let emb : (Py.induce {u | u ≠ w}) →g (Gy.induce {t : {a : V | a ≠ y} | t ≠ w'}) :=
              ⟨fun t => ⟨⟨t.1.1.1, fun h => t.1.2 (Subtype.ext h)⟩,
                fun h => t.2 (Subtype.ext (Subtype.ext (congrArg (fun z : {a : V | a ≠ y} => z.1) h)))⟩, fun h => h⟩
            exact ⟨q.map emb⟩
        exact (hto a).trans (hto b).symm
  -- Map blocks of Py to blocks of Gy (all blocks of Gy other than B₀'!)
  let liftPy : {u : (prunedSet B₀ c₀ : Set V) | u ≠ ⟨y, hyP⟩} ↪ {u : V | u ≠ y} :=
    ⟨fun u => ⟨u.1.1, fun h => u.2 (Subtype.ext h)⟩,
     fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : {u : V | u ≠ y} => z.1) h))⟩
  have hns_lift : ∀ B : Finset {u : (prunedSet B₀ c₀ : Set V) | u ≠ ⟨y, hyP⟩},
      IsNonSep Py B ↔ IsNonSep Gy (B.map liftPy) := by
    intro B
    let e : (Py.induce (B : Set _)) ≃g (Gy.induce ((B.map liftPy : Finset _) : Set _)) :=
      { toFun := fun x => ⟨liftPy x.1, Finset.mem_map_of_mem liftPy x.2⟩
        invFun := fun y => by
          have hy' : ∃ a ∈ B, liftPy a = y.1 := Finset.mem_map.mp y.2
          exact ⟨Classical.choose hy', (Classical.choose_spec hy').1⟩
        left_inv := fun x => by
          apply Subtype.ext
          exact liftPy.injective (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_map_of_mem liftPy x.2))).2
        right_inv := fun y => by
          apply Subtype.ext
          exact (Classical.choose_spec (Finset.mem_map.mp y.2)).2
        map_rel_iff' := by intro a b; rfl }
    rw [isNonSep_induce_iff (B := B), isNonSep_induce_iff (B := B.map liftPy)]
    exact isNonSep_of_iso_graph e
  have hblock_lift : ∀ B : Finset {u : (prunedSet B₀ c₀ : Set V) | u ≠ ⟨y, hyP⟩},
      IsBlock Py B ↔ IsBlock Gy (B.map liftPy) := by
    intro B
    constructor
    · rintro ⟨hns, hmax⟩
      refine ⟨(hns_lift B).mp hns, ?_⟩
      intro B'' hsub hns''
      -- Since B''.image val is non-separable in G, it lies in B₀ or prunedSet B₀ c₀!
      rcases isNonSep_subset_of_endBlock hEB₀ ((isNonSep_del_iff B'').mp hns'') with hsubB | hsubP
      · -- Impossible: B.map liftPy ⊆ B'' ⊆ B₀ implies (B.map liftPy).image val ⊆ prunedSet ∩ B₀ = {c₀},
        -- contradicting 2 ≤ B.card!
        have hle1 : B.card ≤ 1 := by
          have hsub1 : (B.map liftPy).image Subtype.val ⊆ {c₀} := by
            intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
            have haB : a.1.1 ∈ B₀ := hsubB (Finset.mem_image_of_mem Subtype.val (hsub hu))
            rcases mem_prunedSet.mp a.1.2 with h1 | h2
            · exact Finset.mem_singleton.mpr h1
            · exact absurd haB h2
          have := Finset.card_le_card hsub1
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_map,
              Finset.card_singleton] at this
          exact this
        have := hns.1; omega
      · let B''P : Finset {u : (prunedSet B₀ c₀ : Set V) | u ≠ ⟨y, hyP⟩} :=
          Finset.univ.filter fun u => liftPy u ∈ B''
        have hmap : B''P.map liftPy = B'' := by
          ext u
          simp only [B''P, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hu
            have huP : u.1 ∈ prunedSet B₀ c₀ := hsubP (Finset.mem_image_of_mem Subtype.val hu)
            exact ⟨⟨⟨u.1, huP⟩, fun h => u.2 (congrArg Subtype.val h)⟩, hu, rfl⟩
        have hsubP' : B ⊆ B''P := fun a ha =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_map_of_mem liftPy ha)⟩
        have heq := hmax B''P hsubP' ((hns_lift B''P).mpr (hmap ▸ hns''))
        rw [← hmap, heq]
    · rintro ⟨hns, hmax⟩
      refine ⟨(hns_lift B).mpr hns, ?_⟩
      intro B' hsub hns'
      have heq := hmax (B'.map liftPy) (Finset.map_subset_map.mpr hsub) ((hns_lift B').mp hns')
      ext a
      constructor
      · intro ha
        have : liftPy a ∈ B.map liftPy := heq ▸ Finset.mem_map_of_mem liftPy ha
        obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp this
        exact liftPy.injective hba ▸ hb
      · intro ha; exact hsub ha
  -- Now split rootedEBCount Gy into {B₀'} (if iso to R) + (other end-blocks of Gy)
  let S_Gy := (blocksFinset Gy).filter fun B : Finset {u : V | u ≠ y} =>
    ∃ c : {u : V | u ≠ y}, ∃ hEB : IsEndBlock Gy B c,
      RootedIso (Gy.induce (B : Set {u : V | u ≠ y})) ⟨c, hEB.2.1⟩ R r
  let S_Py := (blocksFinset Py).filter fun B : Finset {u : (prunedSet B₀ c₀ : Set V) | u ≠ ⟨y, hyP⟩} =>
    ∃ c : {u : (prunedSet B₀ c₀ : Set V) | u ≠ ⟨y, hyP⟩}, ∃ hcB : c ∈ B,
      (∀ w ∈ B, (w.1.1 = c₀ ∨ CutVertex Py w) ↔ w = c) ∧
      RootedIso (Py.induce (B : Set _)) ⟨c, hcB⟩ R r
  have hB₀'_iso : RootedIso (Gy.induce (B₀' : Set {u : V | u ≠ y})) ⟨c₀', hc₀'_B₀'⟩
      (G.induce (B₀ : Set V)) ⟨c₀, hEB₀.2.1⟩ :=
    (rootedIso_induce_set {u : V | u ≠ y} G B₀' c₀' hc₀'_B₀').trans
      (rootedIso_induce_congr G hB₀'_img c₀'.1 c₀ (Finset.mem_image_of_mem Subtype.val hc₀'_B₀') hEB₀.2.1 rfl)
  have hB₀'_mem : B₀' ∈ S_Gy ↔ RootedIso (G.induce (B₀ : Set V)) ⟨c₀, hEB₀.2.1⟩ R r := by
    simp only [S_Gy, blocksFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, c, hEB, hri⟩
      have hcc : c = c₀' := hEB₀'_Gy.2.2.2 c hEB.2.1 hEB.2.2.1
      subst hcc
      exact hB₀'_iso.symm.trans hri
    · intro hri
      exact ⟨hEB₀'_Gy.1, c₀', hEB₀'_Gy, hB₀'_iso.trans hri⟩
  have hcard_er : (S_Gy.erase B₀').card = S_Py.card := by
    apply Finset.card_bij (fun B _ => Finset.univ.filter fun u => liftPy u ∈ B)
    · intro B hB
      have hne : B ≠ B₀' := (Finset.mem_erase.mp hB).1
      obtain ⟨hBb, c, hEB, hri⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hB).2
      have hB_block : IsBlock Gy B := (Finset.mem_filter.mp hBb).2
      -- B.image val ⊆ prunedSet B₀ c₀ (cannot be ⊆ B₀, else B = B₀'!)
      have hsubP : B.image Subtype.val ⊆ prunedSet B₀ c₀ := by
        rcases isNonSep_subset_of_endBlock hEB₀ ((isNonSep_del_iff B).mp hB_block.1) with hsubB | hsubP
        · exfalso
          have hBsub : B ⊆ B₀' := fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubB (Finset.mem_image_of_mem Subtype.val hu)⟩
          exact hne (hB_block.2 B₀' hBsub hEB₀'_Gy.1.1).symm
        · exact hsubP
      let BP := Finset.univ.filter fun u : {a : (prunedSet B₀ c₀ : Set V) | a ≠ ⟨y, hyP⟩} => liftPy u ∈ B
      have hmap : BP.map liftPy = B := by
        ext u; simp only [BP, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hu =>
          ⟨⟨⟨u.1, hsubP (Finset.mem_image_of_mem Subtype.val hu)⟩, fun h => u.2 (congrArg Subtype.val h)⟩, hu, rfl⟩⟩
      have hBP_block : IsBlock Py BP := (hblock_lift BP).mpr (hmap ▸ hB_block)
      let cP : {a : (prunedSet B₀ c₀ : Set V) | a ≠ ⟨y, hyP⟩} :=
        ⟨⟨c.1, hsubP (Finset.mem_image_of_mem Subtype.val hEB.2.1)⟩, fun h => c.2 (congrArg Subtype.val h)⟩
      have hcP_mem : cP ∈ BP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEB.2.1⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBP_block⟩, cP, hcP_mem, ?_, ?_⟩
      · intro w hw
        have hwB : liftPy w ∈ B := (Finset.mem_filter.mp hw).2
        rw [← hcut_Py w]
        constructor
        · intro hcut; exact liftPy.injective (hEB.2.2.2 (liftPy w) hwB hcut)
        · rintro rfl; exact hEB.2.2.1
      · let e : (Py.induce (BP : Set _)) ≃g (Gy.induce (B : Set _)) :=
          { toFun := fun x => ⟨liftPy x.1, (Finset.mem_filter.mp x.2).2⟩
            invFun := fun z => ⟨⟨⟨z.1.1, hsubP (Finset.mem_image_of_mem Subtype.val z.2)⟩,
              fun h => z.1.2 (congrArg Subtype.val h)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := by intro a b; rfl }
        exact RootedIso.trans (⟨e, rfl⟩ : RootedIso (Py.induce (BP : Set _)) ⟨cP, hcP_mem⟩
          (Gy.induce (B : Set _)) ⟨c, hEB.2.1⟩) hri
    · intro B₁ hB₁ B₂ hB₂ heq
      have hB₁_block : IsBlock Gy B₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hB₁).2).1).2
      have hB₂_block : IsBlock Gy B₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hB₂).2).1).2
      have hsubP₁ : B₁.image Subtype.val ⊆ prunedSet B₀ c₀ := by
        rcases isNonSep_subset_of_endBlock hEB₀ ((isNonSep_del_iff B₁).mp hB₁_block.1) with hsubB | hsubP
        · exact absurd (hB₁_block.2 B₀' (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hsubB (Finset.mem_image_of_mem Subtype.val hu)⟩) hEB₀'_Gy.1.1).symm (Finset.mem_erase.mp hB₁).1
        · exact hsubP
      have hsubP₂ : B₂.image Subtype.val ⊆ prunedSet B₀ c₀ := by
        rcases isNonSep_subset_of_endBlock hEB₀ ((isNonSep_del_iff B₂).mp hB₂_block.1) with hsubB | hsubP
        · exact absurd (hB₂_block.2 B₀' (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hsubB (Finset.mem_image_of_mem Subtype.val hu)⟩) hEB₀'_Gy.1.1).symm (Finset.mem_erase.mp hB₂).1
        · exact hsubP
      ext u
      constructor <;> intro hu
      · let a : {x : (prunedSet B₀ c₀ : Set V) | x ≠ ⟨y, hyP⟩} :=
          ⟨⟨u.1, hsubP₁ (Finset.mem_image_of_mem Subtype.val hu)⟩, fun h => u.2 (congrArg Subtype.val h)⟩
        have hmem : a ∈ (Finset.univ.filter fun x => liftPy x ∈ B₁) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        rw [heq] at hmem
        exact (Finset.mem_filter.mp hmem).2
      · let a : {x : (prunedSet B₀ c₀ : Set V) | x ≠ ⟨y, hyP⟩} :=
          ⟨⟨u.1, hsubP₂ (Finset.mem_image_of_mem Subtype.val hu)⟩, fun h => u.2 (congrArg Subtype.val h)⟩
        have hmem : a ∈ (Finset.univ.filter fun x => liftPy x ∈ B₂) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        rw [← heq] at hmem
        exact (Finset.mem_filter.mp hmem).2
    · intro BP hBP
      obtain ⟨hBPb, cP, hcP, huniq, hri⟩ := Finset.mem_filter.mp hBP
      have hBP_block : IsBlock Py BP := (Finset.mem_filter.mp hBPb).2
      have hB_block : IsBlock Gy (BP.map liftPy) := (hblock_lift BP).mp hBP_block
      have hne : BP.map liftPy ≠ B₀' := by
        intro heq
        have hsub : (BP.map liftPy).image Subtype.val ⊆ {c₀} := by
          intro z hz
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu
          have hu' : liftPy a ∈ B₀' := heq ▸ hu
          have haB : a.1.1 ∈ B₀ := (Finset.mem_filter.mp hu').2
          rcases mem_prunedSet.mp a.1.2 with h1 | h2
          · exact Finset.mem_singleton.mpr h1
          · exact absurd haB h2
        have := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_map,
            Finset.card_singleton] at this
        have := hBP_block.1.1; omega
      have hEB_map : IsEndBlock Gy (BP.map liftPy) (liftPy cP) := by
        refine ⟨hB_block, Finset.mem_map_of_mem liftPy hcP, (hcut_Py cP).mpr ((huniq cP hcP).mpr rfl), ?_⟩
        intro w hw hcutw
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
        exact congrArg liftPy ((huniq a ha).mp ((hcut_Py a).mp hcutw))
      have hri_map : RootedIso (Gy.induce ((BP.map liftPy : Finset _) : Set _)) ⟨liftPy cP, hEB_map.2.1⟩ R r := by
        let e : (Py.induce (BP : Set _)) ≃g (Gy.induce ((BP.map liftPy : Finset _) : Set _)) :=
          { toFun := fun x => ⟨liftPy x.1, Finset.mem_map_of_mem liftPy x.2⟩
            invFun := fun z => by
              have hz : ∃ a ∈ BP, liftPy a = z.1 := Finset.mem_map.mp z.2
              exact ⟨Classical.choose hz, (Classical.choose_spec hz).1⟩
            left_inv := fun x => Subtype.ext (liftPy.injective
              (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_map_of_mem liftPy x.2))).2)
            right_inv := fun z => Subtype.ext (Classical.choose_spec (Finset.mem_map.mp z.2)).2
            map_rel_iff' := by intro a b; rfl }
        exact RootedIso.trans (RootedIso.symm (⟨e, rfl⟩ : RootedIso (Py.induce (BP : Set _)) ⟨cP, hcP⟩
          (Gy.induce ((BP.map liftPy : Finset _) : Set _)) ⟨liftPy cP, hEB_map.2.1⟩)) hri
      refine ⟨BP.map liftPy, Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_block⟩, liftPy cP, hEB_map, hri_map⟩⟩, ?_⟩
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun ⟨b, hb, hba⟩ => liftPy.injective hba ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
  have hS_eq : S_Gy.card = (if RootedIso (G.induce (B₀ : Set V)) ⟨c₀, hEB₀.2.1⟩ R r then 1 else 0) + S_Py.card := by
    by_cases hR : RootedIso (G.induce (B₀ : Set V)) ⟨c₀, hEB₀.2.1⟩ R r
    · rw [if_pos hR, ← hcard_er, add_comm]
      exact (Finset.card_erase_add_one (hB₀'_mem.mpr hR)).symm
    · rw [if_neg hR, zero_add, ← hcard_er, Finset.erase_eq_of_notMem (mt hB₀'_mem.mp hR)]
  have h1 : rootedEBCount (G.induce {u : V | u ≠ y}) R r = S_Gy.card := by
    unfold rootedEBCount; congr 1
  have h2 : internEBCount (G.induce (prunedSet B₀ c₀ : Set V)) ⟨c₀, self_mem_prunedSet B₀ c₀⟩ ⟨y, hyP⟩ R r = S_Py.card := by
    unfold internEBCount
    apply congrArg Finset.card
    ext B; simp only [S_Py, Py, P, blocksFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, c, hc, huniq, hri⟩
      refine ⟨h1, c, hc, fun w hw => ?_, hri⟩
      have := huniq w hw
      rw [Subtype.ext_iff] at this
      exact this
    · rintro ⟨h1, c, hc, huniq, hri⟩
      refine ⟨h1, c, hc, fun w hw => ?_, hri⟩
      have := huniq w hw
      rwa [Subtype.ext_iff]
  rw [h1, h2]
  exact hS_eq

-- Case 3 Helpers: AwayEB Theorem

noncomputable def awayEBCount {W U : Type} [Fintype W] (P : SimpleGraph W) (root : W)
    (R : SimpleGraph U) (r : U) : ℕ :=
  ((blocksFinset P).filter fun B : Finset W =>
    ∃ c : W, ∃ hEB : IsEndBlock P B c, root ∉ B.erase c ∧
      RootedIso (P.induce (B : Set W)) ⟨c, hEB.2.1⟩ R r).card

lemma awayEBCount_eq_of_rootedIso {α β U : Type} [Fintype α] [Fintype β]
    {P₁ : SimpleGraph α} {r₁ : α} {P₂ : SimpleGraph β} {r₂ : β}
    (hψ : RootedIso P₁ r₁ P₂ r₂) (R : SimpleGraph U) (r : U) :
    awayEBCount P₁ r₁ R r = awayEBCount P₂ r₂ R r := by
  obtain ⟨ψ, hψr⟩ := hψ
  unfold awayEBCount
  apply Finset.card_bij (fun B _ => B.image ψ)
  · intro B hB
    obtain ⟨hBb, c, hEB, hr_not, hri⟩ := Finset.mem_filter.mp hB
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isBlock_image_of_iso ψ).mp (Finset.mem_filter.mp hBb).2⟩, ψ c,
      (isEndBlock_image_of_iso ψ).mp hEB, ?_, (rootedIso_induce_image ψ B c hEB.2.1).symm.trans hri⟩
    intro hmem
    have hne : r₂ ≠ ψ c := (Finset.mem_erase.mp hmem).1
    obtain ⟨a, haB, har⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hmem).2
    have har₁ : a = r₁ := ψ.injective (har.trans hψr.symm)
    exact hr_not (Finset.mem_erase.mpr ⟨fun h => hne (hψr.symm.trans (congrArg ψ h)), har₁ ▸ haB⟩)
  · intro B₁ _ B₂ _ h
    ext x; constructor <;> intro hx
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem ψ hx)
      exact ψ.injective hyx ▸ hy
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem ψ hx)
      exact ψ.injective hyx ▸ hy
  · intro B' hB'
    obtain ⟨hB'b, c', hEB', hr_not', hri'⟩ := Finset.mem_filter.mp hB'
    have hback : (B'.image ψ.symm).image ψ = B' := by
      ext y; simp only [Finset.mem_image]
      exact ⟨by rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
        fun hy => ⟨ψ.symm y, ⟨y, hy, rfl⟩, ψ.apply_symm_apply y⟩⟩
    have hψsymm : ψ.symm r₂ = r₁ := by rw [← hψr, ψ.symm_apply_apply]
    refine ⟨B'.image ψ.symm, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isBlock_image_of_iso ψ.symm).mp (Finset.mem_filter.mp hB'b).2⟩, ψ.symm c',
      (isEndBlock_image_of_iso ψ.symm).mp hEB', ?_,
      (rootedIso_induce_image ψ.symm B' c' hEB'.2.1).symm.trans hri'⟩, hback⟩
    intro hmem
    have hne : r₁ ≠ ψ.symm c' := (Finset.mem_erase.mp hmem).1
    obtain ⟨a, haB', har⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hmem).2
    have har₂ : a = r₂ := ψ.symm.injective (har.trans hψsymm.symm)
    exact hr_not' (Finset.mem_erase.mpr ⟨fun h => hne (hψsymm.symm.trans (congrArg ψ.symm h)), har₂ ▸ haB'⟩)

-- Exact AwayEB Theorem when G has ≥ 3 blocks (i.e. prunedSet B₀ c₀ is separable)!
lemma awayEBCount_pruned_add {V U : Type} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hW : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    {B : Finset V} {c : V} (hEB : IsEndBlock G B c)
    (hsepP : ∃ v : (prunedSet B c : Set V), CutVertex (G.induce (prunedSet B c : Set V)) v)
    (R : SimpleGraph U) (r : U) :
    awayEBCount (G.induce (prunedSet B c : Set V)) ⟨c, self_mem_prunedSet B c⟩ R r +
      (if RootedIso (G.induce (B : Set V)) ⟨c, hEB.2.1⟩ R r then 1 else 0) =
    rootedEBCount G R r := by
  let P := G.induce (prunedSet B c : Set V)
  let cP : (prunedSet B c : Set V) := ⟨c, self_mem_prunedSet B c⟩
  have hPconn : P.Connected := prunedSet_connected hconn hEB
  have hPcard : 2 ≤ Fintype.card (prunedSet B c : Set V) := by
    have h1 := prunedSet_card_ge hEB
    have h2 := two_le_minCompSize ⟨c, hEB.2.2.1⟩ hW hdeg
    simpa using (show 2 ≤ (prunedSet B c).card by omega)
  -- Blocks of P correspond 1-to-1 with blocks of G other than B!
  have hns_P : ∀ A : Finset (prunedSet B c : Set V),
      IsNonSep P A ↔ IsNonSep G (A.image Subtype.val) := by
    intro A
    have he := induceSetIso (prunedSet B c : Set V) G A
    rw [isNonSep_induce_iff (B := A), isNonSep_induce_iff (B := A.image Subtype.val)]
    exact isNonSep_of_iso_graph he
  have hblock_P : ∀ A : Finset (prunedSet B c : Set V),
      IsBlock P A ↔ IsBlock G (A.image Subtype.val) := by
    intro A
    constructor
    · rintro ⟨hns, hmax⟩
      refine ⟨(hns_P A).mp hns, ?_⟩
      intro B' hsub hns'
      rcases isNonSep_subset_of_endBlock hEB hns' with hsubB | hsubP
      · have hsub1 : A.image Subtype.val ⊆ {c} := by
          intro z hz
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
          rcases mem_prunedSet.mp a.2 with h1 | h2
          · exact Finset.mem_singleton.mpr h1
          · exact absurd (hsubB (hsub hz)) h2
        have := Finset.card_le_card hsub1
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_singleton] at this
        have := hns.1; omega
      · let A' : Finset (prunedSet B c : Set V) := Finset.univ.filter fun u => u.1 ∈ B'
        have himg : A'.image Subtype.val = B' := by
          ext z; simp only [A', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
          exact ⟨fun ⟨a, _, ha, h⟩ => h ▸ ha, fun hz => ⟨z, hsubP hz, hz, rfl⟩⟩
        have hAA' : A ⊆ A' := fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_image_of_mem Subtype.val ha)⟩
        have heq := hmax A' hAA' ((hns_P A').mpr (himg ▸ hns'))
        rw [← himg, heq]
    · rintro ⟨hns, hmax⟩
      refine ⟨(hns_P A).mpr hns, ?_⟩
      intro A' hsub hns'
      have heq := hmax (A'.image Subtype.val) (Finset.image_subset_image hsub) ((hns_P A').mp hns')
      ext a; constructor <;> intro ha
      · have : a.1 ∈ A.image Subtype.val := heq ▸ Finset.mem_image_of_mem Subtype.val ha
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this; exact Subtype.ext hba ▸ hb
      · exact hsub ha
  -- Cut-vertices of P: CutVertex P v → CutVertex G v.1, and for v.1 ≠ c, CutVertex G v.1 → CutVertex P v!
  have hcut_P_to_G : ∀ v : (prunedSet B c : Set V), CutVertex P v → CutVertex G v.1 := by
    intro v hv
    obtain ⟨A₁, A₂, hA₁, hA₂, hne, hv₁, hv₂⟩ := exists_two_blocks_of_cutVertex hPconn hPcard hv
    have hne_img : A₁.image Subtype.val ≠ A₂.image Subtype.val := by
      intro h; apply hne; ext a; constructor <;> intro ha
      · obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem Subtype.val ha)
        exact Subtype.ext hba ▸ hb
      · obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem Subtype.val ha)
        exact Subtype.ext hba ▸ hb
    exact cutVertex_of_mem_two_blocks ((hblock_P A₁).mp hA₁) ((hblock_P A₂).mp hA₂) hne_img
      (Finset.mem_image_of_mem Subtype.val hv₁) (Finset.mem_image_of_mem Subtype.val hv₂)
  have hcut_G_to_P : ∀ v : (prunedSet B c : Set V), v.1 ≠ c → CutVertex G v.1 → CutVertex P v := by
    intro v hvc hv
    have hvnotB : v.1 ∉ B := by
      rcases mem_prunedSet.mp v.2 with h1 | h2
      · exact absurd h1 hvc
      · exact h2
    obtain ⟨B₁, B₂, hB₁, hB₂, hne, hv₁, hv₂⟩ := exists_two_blocks_of_cutVertex hconn hW hv
    have hsubP₁ : B₁ ⊆ prunedSet B c := by
      rcases isNonSep_subset_of_endBlock hEB hB₁.1 with h1 | h2
      · exact absurd (h1 hv₁) hvnotB
      · exact h2
    have hsubP₂ : B₂ ⊆ prunedSet B c := by
      rcases isNonSep_subset_of_endBlock hEB hB₂.1 with h1 | h2
      · exact absurd (h1 hv₂) hvnotB
      · exact h2
    let A₁ : Finset (prunedSet B c : Set V) := Finset.univ.filter fun u => u.1 ∈ B₁
    let A₂ : Finset (prunedSet B c : Set V) := Finset.univ.filter fun u => u.1 ∈ B₂
    have himg₁ : A₁.image Subtype.val = B₁ := by
      ext z; simp only [A₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨a, _, ha, h⟩ => h ▸ ha, fun hz => ⟨z, hsubP₁ hz, hz, rfl⟩⟩
    have himg₂ : A₂.image Subtype.val = B₂ := by
      ext z; simp only [A₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨a, _, ha, h⟩ => h ▸ ha, fun hz => ⟨z, hsubP₂ hz, hz, rfl⟩⟩
    exact cutVertex_of_mem_two_blocks ((hblock_P A₁).mpr (himg₁ ▸ hB₁)) ((hblock_P A₂).mpr (himg₂ ▸ hB₂))
      (fun h => hne (by rw [← himg₁, ← himg₂, h]))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂⟩)
  -- Bijection between awayEB finset of P and (rootedEB finset of G).erase B!
  let S_G := (blocksFinset G).filter fun A : Finset V =>
    ∃ x : V, ∃ hEB' : IsEndBlock G A x, RootedIso (G.induce (A : Set V)) ⟨x, hEB'.2.1⟩ R r
  let S_P := (blocksFinset P).filter fun A : Finset (prunedSet B c : Set V) =>
    ∃ x : (prunedSet B c : Set V), ∃ hEB' : IsEndBlock P A x, cP ∉ A.erase x ∧
      RootedIso (P.induce (A : Set (prunedSet B c : Set V))) ⟨x, hEB'.2.1⟩ R r
  have hB_mem : B ∈ S_G ↔ RootedIso (G.induce (B : Set V)) ⟨c, hEB.2.1⟩ R r := by
    simp only [S_G, blocksFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, x, hEB', hri⟩
      have hxc : x = c := hEB.2.2.2 x hEB'.2.1 hEB'.2.2.1
      subst hxc; exact hri
    · intro hri; exact ⟨hEB.1, c, hEB, hri⟩
  have hcard_bij : S_P.card = (S_G.erase B).card := by
    apply Finset.card_bij (fun A _ => A.image Subtype.val)
    · intro A hA
      obtain ⟨hAb, x, hEB_A, hcP_not, hri⟩ := Finset.mem_filter.mp hA
      have hA_block : IsBlock P A := (Finset.mem_filter.mp hAb).2
      have himg_block : IsBlock G (A.image Subtype.val) := (hblock_P A).mp hA_block
      have hneB : A.image Subtype.val ≠ B := by
        intro heq
        have hsub1 : A.image Subtype.val ⊆ {c} := by
          intro z hz
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
          rcases mem_prunedSet.mp a.2 with h1 | h2
          · exact Finset.mem_singleton.mpr h1
          · exact absurd ((Finset.ext_iff.mp heq a.1).mp hz) h2
        have := Finset.card_le_card hsub1
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_singleton] at this
        have := hA_block.1.1; omega
      have hEB_img : IsEndBlock G (A.image Subtype.val) x.1 := by
        refine ⟨himg_block, Finset.mem_image_of_mem Subtype.val hEB_A.2.1, hcut_P_to_G x hEB_A.2.2.1, ?_⟩
        intro z hz hcutz
        obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hz
        by_cases hac : a.1 = c
        · have ha_eq : a = cP := Subtype.ext hac
          by_contra hax
          exact hcP_not (Finset.mem_erase.mpr ⟨fun h => hax (congrArg Subtype.val (ha_eq.trans h)), ha_eq ▸ haA⟩)
        · exact congrArg Subtype.val (hEB_A.2.2.2 a haA (hcut_G_to_P a hac hcutz))
      exact Finset.mem_erase.mpr ⟨hneB, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, himg_block⟩, x.1, hEB_img,
          (rootedIso_induce_set (prunedSet B c : Set V) G A x hEB_A.2.1).symm.trans hri⟩⟩
    · intro A₁ _ A₂ _ h
      ext a; constructor <;> intro ha
      · obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem Subtype.val ha)
        exact Subtype.ext hba ▸ hb
      · obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem Subtype.val ha)
        exact Subtype.ext hba ▸ hb
    · intro B' hB'
      have hneB : B' ≠ B := (Finset.mem_erase.mp hB').1
      obtain ⟨hB'b, x, hEB', hri⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hB').2
      have hB'_block : IsBlock G B' := (Finset.mem_filter.mp hB'b).2
      have hsubP : B' ⊆ prunedSet B c := by
        rcases isNonSep_subset_of_endBlock hEB hB'_block.1 with hsubB | hsubP
        · exact absurd (hB'_block.2 B hsubB hEB.1.1).symm hneB
        · exact hsubP
      let A : Finset (prunedSet B c : Set V) := Finset.univ.filter fun u => u.1 ∈ B'
      have himg : A.image Subtype.val = B' := by
        ext z; simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
        exact ⟨fun ⟨a, _, ha, h⟩ => h ▸ ha, fun hz => ⟨z, hsubP hz, hz, rfl⟩⟩
      have hA_block : IsBlock P A := (hblock_P A).mpr (himg ▸ hB'_block)
      let xP : (prunedSet B c : Set V) := ⟨x, hsubP hEB'.2.1⟩
      have hxP_A : xP ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEB'.2.1⟩
      -- Since P is separable, A contains a cut-vertex of P; it must be a cut-vertex of G in B', hence MUST be xP!
      obtain ⟨vP, hvP_A, hvP_cut⟩ := exists_cutVertex_in_block hPconn hsepP hA_block
      have hvP_eq : vP = xP := Subtype.ext (hEB'.2.2.2 vP.1 (Finset.mem_filter.mp hvP_A).2 (hcut_P_to_G vP hvP_cut))
      have hxP_cut : CutVertex P xP := hvP_eq ▸ hvP_cut
      have hEB_A : IsEndBlock P A xP := by
        refine ⟨hA_block, hxP_A, hxP_cut, ?_⟩
        intro w hwA hwcut
        exact Subtype.ext (hEB'.2.2.2 w.1 (Finset.mem_filter.mp hwA).2 (hcut_P_to_G w hwcut))
      have hcP_not : cP ∉ A.erase xP := by
        intro hmem
        have hcB' : c ∈ B' := (Finset.mem_filter.mp (Finset.mem_erase.mp hmem).2).2
        have hcx : c = x := hEB'.2.2.2 c hcB' hEB.2.2.1
        exact (Finset.mem_erase.mp hmem).1 (Subtype.ext hcx)
      have hri_A : RootedIso (P.induce (A : Set (prunedSet B c : Set V))) ⟨xP, hxP_A⟩ R r :=
        ((rootedIso_induce_set (prunedSet B c : Set V) G A xP hxP_A).trans
          (rootedIso_induce_congr G himg xP.1 x (Finset.mem_image_of_mem Subtype.val hxP_A) hEB'.2.1 rfl)).trans hri
      exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_block⟩,
        xP, hEB_A, hcP_not, hri_A⟩, himg⟩
  have h1 : S_P.card + (if RootedIso (G.induce (B : Set V)) ⟨c, hEB.2.1⟩ R r then 1 else 0) = S_G.card := by
    rw [hcard_bij]
    by_cases hR : RootedIso (G.induce (B : Set V)) ⟨c, hEB.2.1⟩ R r
    · rw [if_pos hR]
      exact Finset.card_erase_add_one (hB_mem.mpr hR)
    · rw [if_neg hR, add_zero, Finset.erase_eq_of_notMem (mt hB_mem.mp hR)]
  have hSP : awayEBCount (G.induce (prunedSet B c : Set V)) ⟨c, self_mem_prunedSet B c⟩ R r = S_P.card := by
    unfold awayEBCount
    apply congrArg Finset.card
    ext A; simp only [S_P, P, cP, Finset.mem_filter]
    constructor
    · rintro ⟨h1, x, hEB', hnot, hri⟩
      refine ⟨h1, x, hEB', ?_, hri⟩
      convert hnot
    · rintro ⟨h1, x, hEB', hnot, hri⟩
      refine ⟨h1, x, hEB', ?_, hri⟩
      convert hnot
  have hSG : rootedEBCount G R r = S_G.card := by
    unfold rootedEBCount; congr 1
  rw [hSP, hSG]
  exact h1

-- Helper: if G[prunedSet B₀ c₀] is separable, then G[prunedSet B c] is separable for EVERY end-block (B, c) of G!
lemma prunedSet_separable_of_exists_pruned_separable {V : Type} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hW : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    {B₀ B : Finset V} {c₀ c : V} (hEB₀ : IsEndBlock G B₀ c₀) (hEB : IsEndBlock G B c)
    (hsep₀ : ∃ v : (prunedSet B₀ c₀ : Set V), CutVertex (G.induce (prunedSet B₀ c₀ : Set V)) v) :
    ∃ v : (prunedSet B c : Set V), CutVertex (G.induce (prunedSet B c : Set V)) v := by
  -- First, G has at least 3 distinct blocks: B₀ plus 2 distinct blocks in prunedSet B₀ c₀!
  obtain ⟨v₀, hv₀⟩ := hsep₀
  have hP0_conn := prunedSet_connected hconn hEB₀
  have hP0_card : 2 ≤ Fintype.card (prunedSet B₀ c₀ : Set V) := by
    have h1 := prunedSet_card_ge hEB₀
    have h2 := two_le_minCompSize ⟨c₀, hEB₀.2.2.1⟩ hW hdeg
    simpa using (show 2 ≤ (prunedSet B₀ c₀).card by omega)
  obtain ⟨A₁, A₂, hA₁, hA₂, hneA, _, _⟩ := exists_two_blocks_of_cutVertex hP0_conn hP0_card hv₀
  have hns_P0 : ∀ A : Finset (prunedSet B₀ c₀ : Set V),
      IsNonSep (G.induce (prunedSet B₀ c₀ : Set V)) A ↔ IsNonSep G (A.image Subtype.val) := by
    intro A
    rw [isNonSep_induce_iff (B := A), isNonSep_induce_iff (B := A.image Subtype.val)]
    exact isNonSep_of_iso_graph (induceSetIso (prunedSet B₀ c₀ : Set V) G A)
  have hblock_img : ∀ A : Finset (prunedSet B₀ c₀ : Set V),
      IsBlock (G.induce (prunedSet B₀ c₀ : Set V)) A → IsBlock G (A.image Subtype.val) ∧ A.image Subtype.val ≠ B₀ := by
    intro A hA
    have hne : A.image Subtype.val ≠ B₀ := by
      intro heq
      have hsub1 : A.image Subtype.val ⊆ {c₀} := by
        intro z hz; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
        rcases mem_prunedSet.mp a.2 with h1 | h2
        · exact Finset.mem_singleton.mpr h1
        · exact absurd ((Finset.ext_iff.mp heq a.1).mp hz) h2
      have := Finset.card_le_card hsub1
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_singleton] at this
      have := hA.1.1; omega
    refine ⟨⟨(hns_P0 A).mp hA.1, ?_⟩, hne⟩
    intro B' hsub hns'
    rcases isNonSep_subset_of_endBlock hEB₀ hns' with hsubB | hsubP
    · have hsub1 : A.image Subtype.val ⊆ {c₀} := by
        intro z hz; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
        rcases mem_prunedSet.mp a.2 with h1 | h2
        · exact Finset.mem_singleton.mpr h1
        · exact absurd (hsubB (hsub hz)) h2
      have := Finset.card_le_card hsub1
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_singleton] at this
      have := hA.1.1; omega
    · let A' : Finset (prunedSet B₀ c₀ : Set V) := Finset.univ.filter fun u => u.1 ∈ B'
      have himg : A'.image Subtype.val = B' := by
        ext z; simp only [A', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
        exact ⟨fun ⟨a, _, ha, h⟩ => h ▸ ha, fun hz => ⟨z, hsubP hz, hz, rfl⟩⟩
      have heq := hA.2 A' (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_image_of_mem Subtype.val ha)⟩)
        ((hns_P0 A').mpr (himg ▸ hns'))
      rw [← himg, heq]
  obtain ⟨hB₁, hB₁ne⟩ := hblock_img A₁ hA₁
  obtain ⟨hB₂, hB₂ne⟩ := hblock_img A₂ hA₂
  have hB₁₂ : A₁.image Subtype.val ≠ A₂.image Subtype.val := by
    intro h; apply hneA; ext a; constructor <;> intro ha
    · obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem Subtype.val ha)
      exact Subtype.ext hba ▸ hb
    · obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem Subtype.val ha)
      exact Subtype.ext hba ▸ hb
  -- Among {B₀, A₁.image val, A₂.image val} (3 distinct blocks!), at least 2 are ≠ B,
  -- so both lie in prunedSet B c, hence prunedSet B c cannot be non-separable!
  have hex_two : ∃ D₁ D₂ : Finset V, IsBlock G D₁ ∧ IsBlock G D₂ ∧ D₁ ≠ D₂ ∧ D₁ ≠ B ∧ D₂ ≠ B := by
    by_cases h1 : B₀ = B
    · exact ⟨A₁.image Subtype.val, A₂.image Subtype.val, hB₁, hB₂, hB₁₂, h1 ▸ hB₁ne, h1 ▸ hB₂ne⟩
    · by_cases h2 : A₁.image Subtype.val = B
      · exact ⟨B₀, A₂.image Subtype.val, hEB₀.1, hB₂, hB₂ne.symm, h1, h2 ▸ hB₁₂.symm⟩
      · exact ⟨B₀, A₁.image Subtype.val, hEB₀.1, hB₁, hB₁ne.symm, h1, h2⟩
  obtain ⟨D₁, D₂, hD₁, hD₂, hD₁₂, hD₁B, hD₂B⟩ := hex_two
  by_contra hno
  push Not at hno
  -- If prunedSet B c has no cut-vertex, then prunedSet B c is non-separable in G!
  have hPns : IsNonSep G (prunedSet B c) := by
    have hPcard : 2 ≤ (prunedSet B c).card := by
      have h1 := prunedSet_card_ge hEB
      have h2 := two_le_minCompSize ⟨c, hEB.2.2.1⟩ hW hdeg; omega
    refine ⟨hPcard, prunedSet_connected hconn hEB, ?_⟩
    intro x hx
    have hconn_x : ((G.induce (prunedSet B c : Set V)).induce {u : (prunedSet B c : Set V) | u ≠ ⟨x, hx⟩}).Connected := by
      by_contra h; exact hno ⟨x, hx⟩ h
    let e : ((G.induce (prunedSet B c : Set V)).induce {u : (prunedSet B c : Set V) | u ≠ ⟨x, hx⟩}) ≃g
        (G.induce (((prunedSet B c).erase x : Finset V) : Set V)) :=
      { toFun := fun u => ⟨u.1.1, Finset.mem_erase.mpr ⟨fun h => u.2 (Subtype.ext h), u.1.2⟩⟩
        invFun := fun u => ⟨⟨u.1, (Finset.mem_erase.mp u.2).2⟩, fun h => (Finset.mem_erase.mp u.2).1 (congrArg Subtype.val h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro a b; rfl }
    exact connected_of_iso e hconn_x
  have hsub₁ : D₁ ⊆ prunedSet B c := by
    rcases isNonSep_subset_of_endBlock hEB hD₁.1 with h1 | h2
    · exact absurd (hD₁.2 B h1 hEB.1.1).symm hD₁B
    · exact h2
  have hsub₂ : D₂ ⊆ prunedSet B c := by
    rcases isNonSep_subset_of_endBlock hEB hD₂.1 with h1 | h2
    · exact absurd (hD₂.2 B h1 hEB.1.1).symm hD₂B
    · exact h2
  exact hD₁₂ ((hD₁.2 (prunedSet B c) hsub₁ hPns).symm.trans (hD₂.2 (prunedSet B c) hsub₂ hPns))

-- Main Theorem: Bondy (1969) for Separable Graphs with Minimum Degree ≥ 2

set_option maxHeartbeats 1600000 in
theorem bondy_separable_reconstructible {V : Type} [Fintype V] (hV : 5 ≤ Fintype.card V)
    (G H : SimpleGraph V) (hD : SameDeck' G H)
    (hGc : G.Connected) (hHc : H.Connected)
    (hdegG : ∀ v : V, 2 ≤ (G.neighborSet v).ncard)
    (hsepG : ∃ c : V, CutVertex G c) :
    Nonempty (G ≃g H) := by
  obtain ⟨σ, hσ⟩ := hD
  have hdeg_eq : ∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard :=
    deg_eq_of_sameDeck (by omega) G H σ hσ
  have hdegH : ∀ v : V, 2 ≤ (H.neighborSet v).ncard := by
    intro v
    have := hdeg_eq (σ.symm v)
    rw [σ.apply_symm_apply] at this
    rw [← this]; exact hdegG (σ.symm v)
  have hsepH : ∃ c : V, CutVertex H c := by
    obtain ⟨c, hc⟩ := hsepG
    exact ⟨σ c, (cutVertex_iff_of_sameDeck σ hσ c).mp hc⟩
  have hm_eq : minCompSize G = minCompSize H := minCompSize_eq_of_sameDeck σ hσ
  have hm2 : 2 ≤ minCompSize G := two_le_minCompSize hsepG (by omega) hdegG
  -- Pick a minimum-size end-block (B₀, c₀) of G and a non-cut vertex x₀ ∈ B₀ \ {c₀}!
  obtain ⟨B₀, c₀, hEB₀, hB₀card⟩ := exists_minEndBlock hGc hsepG (by omega)
  have hpos₀ : 0 < (B₀.erase c₀).card := by rw [Finset.card_erase_of_mem hEB₀.2.1, hB₀card]; omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos₀
  have hx₀_min : x₀ ∈ minEBVerts G :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, B₀, c₀, hEB₀, hB₀card, hx₀⟩
  have hy₀_min : σ x₀ ∈ minEBVerts H :=
    (sigma_mem_minEBVerts hV hGc hHc hdegG hdegH hsepG hsepH σ hσ x₀).mp hx₀_min
  obtain ⟨B'₀, c'₀, hEB'₀, hB'₀card, hy₀⟩ := (Finset.mem_filter.mp hy₀_min).2
  -- We ALREADY have the rooted isomorphism of pruned graphs (G_{B₀}, c₀) ≃_r (H_{B'₀}, c'₀)!
  have hPruned : RootedIso (G.induce (prunedSet B₀ c₀ : Set V)) ⟨c₀, self_mem_prunedSet B₀ c₀⟩
      (H.induce (prunedSet B'₀ c'₀ : Set V)) ⟨c'₀, self_mem_prunedSet B'₀ c'₀⟩ :=
    pruned_rootedIso_of_minEBVert hV hGc hHc hdegG hdegH σ hσ hEB₀ hB₀card hx₀ hEB'₀ hB'₀card hy₀
  -- It suffices to prove RootedIso (G[B₀], c₀) (H[B'₀], c'₀)!
  suffices hEndIso : RootedIso (G.induce (B₀ : Set V)) ⟨c₀, hEB₀.2.1⟩
      (H.induce (B'₀ : Set V)) ⟨c'₀, hEB'₀.2.1⟩ by
    exact iso_of_endBlock_and_pruned hEB₀ hEB'₀ hPruned hEndIso
  let R := G.induce (B₀ : Set V)
  let r : (B₀ : Set V) := ⟨c₀, hEB₀.2.1⟩
  have hEBcard_eq : (minEndBlocks G).card = (minEndBlocks H).card :=
    card_minEndBlocks_eq_of_sameDeck hV hGc hHc hdegG hdegH hsepG hsepH σ hσ
  have hB₀_mem_min : B₀ ∈ minEndBlocks G :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₀card, ⟨c₀, hEB₀⟩⟩
  have hB'₀_mem_min : B'₀ ∈ minEndBlocks H :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'₀card, ⟨c'₀, hEB'₀⟩⟩
  have hk_pos : 1 ≤ (minEndBlocks G).card := Finset.card_pos.mpr ⟨B₀, hB₀_mem_min⟩
  -- Split into Case 1 (k = 1), Case 2 (k ≥ 2 and pruned non-separable), Case 3 (k ≥ 2 and pruned separable)!
  by_cases hk1 : (minEndBlocks G).card = 1
  · -- CASE 1: Unique minimum-size end-block in G and H!
    have hminG_sing : minEndBlocks G = {B₀} :=
      Finset.card_eq_one.mp hk1 |>.elim fun B hB => by
        have : B₀ = B := Finset.mem_singleton.mp (hB ▸ hB₀_mem_min)
        exact this ▸ hB
    have hminH_sing : minEndBlocks H = {B'₀} :=
      Finset.card_eq_one.mp (hEBcard_eq.symm.trans hk1) |>.elim fun B hB => by
        have : B'₀ = B := Finset.mem_singleton.mp (hB ▸ hB'₀_mem_min)
        exact this ▸ hB
    have hminVertsG : minEBVerts G = B₀.erase c₀ := by
      ext x; simp only [minEBVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨B, c, hEB, hBc, hx⟩
        have hBeq : B = B₀ := Finset.mem_singleton.mp (hminG_sing ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBc, ⟨c, hEB⟩⟩)
        subst hBeq
        have hceq : c = c₀ := hEB₀.2.2.2 c hEB.2.1 hEB.2.2.1
        exact hceq ▸ hx
      · intro hx; exact ⟨B₀, c₀, hEB₀, hB₀card, hx⟩
    have hminVertsH : minEBVerts H = B'₀.erase c'₀ := by
      ext y; simp only [minEBVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨B, c, hEB, hBc, hy⟩
        have hBeq : B = B'₀ := Finset.mem_singleton.mp (hminH_sing ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBc, ⟨c, hEB⟩⟩)
        subst hBeq
        have hceq : c = c'₀ := hEB'₀.2.2.2 c hEB.2.1 hEB.2.2.1
        exact hceq ▸ hy
      · intro hy; exact ⟨B'₀, c'₀, hEB'₀, hB'₀card, hy⟩
    let NG : Finset V := Finset.univ.filter fun y : V => ¬ CutVertex G y ∧ y ∉ B₀
    let NH : Finset V := Finset.univ.filter fun z : V => ¬ CutVertex H z ∧ z ∉ B'₀
    have hσ_N : ∀ y : V, y ∈ NG ↔ σ y ∈ NH := by
      intro y
      simp only [NG, NH, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcut : ¬ CutVertex G y ↔ ¬ CutVertex H (σ y) := not_congr (cutVertex_iff_of_sameDeck σ hσ y)
      have hmV : y ∈ B₀.erase c₀ ↔ σ y ∈ B'₀.erase c'₀ := by
        rw [← hminVertsG, ← hminVertsH]
        exact sigma_mem_minEBVerts hV hGc hHc hdegG hdegH hsepG hsepH σ hσ y
      constructor
      · rintro ⟨hync, hyB⟩
        have hnot : y ∉ B₀.erase c₀ := fun h => hyB (Finset.mem_erase.mp h).2
        have hnot' : σ y ∉ B'₀.erase c'₀ := mt hmV.mpr hnot
        refine ⟨hcut.mp hync, fun h => ?_⟩
        have hne : σ y ≠ c'₀ := fun heq => (hcut.mp hync) (heq ▸ hEB'₀.2.2.1)
        exact hnot' (Finset.mem_erase.mpr ⟨hne, h⟩)
      · rintro ⟨hznc, hzB⟩
        have hnot' : σ y ∉ B'₀.erase c'₀ := fun h => hzB (Finset.mem_erase.mp h).2
        have hnot : y ∉ B₀.erase c₀ := mt hmV.mp hnot'
        refine ⟨hcut.mpr hznc, fun h => ?_⟩
        have hne : y ≠ c₀ := fun heq => (hcut.mpr hznc) (heq ▸ hEB₀.2.2.1)
        exact hnot (Finset.mem_erase.mpr ⟨hne, h⟩)
    -- Nonemptiness of NG (and characterization in terms of G[prunedSet B₀ c₀])!
    have hNG_iff : ∀ (K : SimpleGraph V) (hKc : K.Connected) (B : Finset V) (c : V) (hEB : IsEndBlock K B c)
        (y : V) (hyP : y ∈ prunedSet B c),
        (¬ CutVertex K y ∧ y ∉ B) ↔ (y ≠ c ∧ ¬ CutVertex (K.induce (prunedSet B c : Set V)) ⟨y, hyP⟩) := by
      intro K hKc B c hEB y hyP
      have hne_iff : y ∉ B ↔ y ≠ c := by
        constructor
        · intro h1 h2; exact h1 (h2 ▸ hEB.2.1)
        · intro h1 h2; rcases mem_prunedSet.mp hyP with h3 | h4
          · exact h1 h3
          · exact h4 h2
      rw [hne_iff, and_comm]
      apply and_congr_right
      intro hyc
      have hyB : y ∉ B := hne_iff.mpr hyc
      unfold CutVertex
      rw [not_not, not_not]
      constructor
      · intro hKy
        let S : Set {u : V | u ≠ y} := {u | u.1 ∈ prunedSet B c}
        have hcS : (⟨c, hyc.symm⟩ : {u : V | u ≠ y}) ∈ S := self_mem_prunedSet B c
        have hbd : ∀ u ∈ S, ∀ v ∉ S, (K.induce {z : V | z ≠ y}).Adj u v → u = ⟨c, hyc.symm⟩ :=
          fun u hu v hv hadj => Subtype.ext (prunedSet_boundary hEB u.1 hu v.1 hv hadj)
        have hSconn : ((K.induce {z : V | z ≠ y}).induce S).Connected := by
          have : Nonempty S := ⟨⟨⟨c, hyc.symm⟩, hcS⟩⟩
          exact ⟨fun a b => reachable_induce_of_boundary S ⟨c, hyc.symm⟩ hbd a.2 b.2 (hKy.preconnected a.1 b.1)⟩
        let e : ((K.induce {z : V | z ≠ y}).induce S) ≃g
            ((K.induce (prunedSet B c : Set V)).induce {u : (prunedSet B c : Set V) | u ≠ ⟨y, hyP⟩}) :=
          { toFun := fun x => ⟨⟨x.1.1, x.2⟩, fun h => x.1.2 (congrArg Subtype.val h)⟩
            invFun := fun x => ⟨⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩, x.1.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := by intro a b; rfl }
        exact connected_of_iso e hSconn
      · intro hPy
        have : Nonempty {u : V | u ≠ y} := ⟨⟨c, hyc.symm⟩⟩
        refine ⟨fun a b => ?_⟩
        have hto : ∀ z : {u : V | u ≠ y}, (K.induce {u : V | u ≠ y}).Reachable z ⟨c, hyc.symm⟩ := by
          intro ⟨z, hzy⟩
          by_cases hzB : z ∈ B
          · obtain ⟨q⟩ := hEB.1.1.2.1.preconnected ⟨z, hzB⟩ ⟨c, hEB.2.1⟩
            let emb : (K.induce (B : Set V)) →g (K.induce {u : V | u ≠ y}) :=
              ⟨fun t => ⟨t.1, fun h => hyB (h ▸ t.2)⟩, fun h => h⟩
            exact ⟨q.map emb⟩
          · have hzP : z ∈ prunedSet B c := mem_prunedSet.mpr (Or.inr hzB)
            obtain ⟨q⟩ := hPy.preconnected ⟨⟨z, hzP⟩, fun h => hzy (congrArg Subtype.val h)⟩
              ⟨⟨c, self_mem_prunedSet B c⟩, fun h => hyc.symm (congrArg Subtype.val h)⟩
            let emb : ((K.induce (prunedSet B c : Set V)).induce {u | u ≠ ⟨y, hyP⟩}) →g
                (K.induce {u : V | u ≠ y}) :=
              ⟨fun t => ⟨t.1.1, fun h => t.2 (Subtype.ext h)⟩, fun h => h⟩
            exact ⟨q.map emb⟩
        exact (hto a).trans (hto b).symm
    have hNG_pos : 0 < NG.card := by
      have hPcard : 2 ≤ Fintype.card (prunedSet B₀ c₀ : Set V) := by
        have := prunedSet_card_ge hEB₀; simpa using (show 2 ≤ (prunedSet B₀ c₀).card by omega)
      obtain ⟨u, huc, huconn⟩ := connected_exists_non_cut_ne (prunedSet_connected hGc hEB₀) hPcard
        ⟨c₀, self_mem_prunedSet B₀ c₀⟩
      have hu_mem : u.1 ∈ NG := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (hNG_iff G hGc B₀ c₀ hEB₀ u.1 u.2).mpr ⟨fun h => huc (Subtype.ext h), fun h => h huconn⟩
      exact Finset.card_pos.mpr ⟨u.1, hu_mem⟩
    -- Sum rootedEBCount over NG vs NH!
    have hsum_lhs : (∑ y ∈ NG, rootedEBCount (G.induce {u : V | u ≠ y}) R r) =
        ∑ z ∈ NH, rootedEBCount (H.induce {u : V | u ≠ z}) R r := by
      apply Finset.sum_bij (fun y _ => σ y)
      · intro y hy; exact (hσ_N y).mp hy
      · intro y₁ _ y₂ _ h; exact σ.injective h
      · intro z hz; exact ⟨σ.symm z, (hσ_N (σ.symm z)).mpr (by simpa using hz), σ.apply_symm_apply z⟩
      · intro y _; obtain ⟨φ⟩ := hσ y; exact rootedEBCount_eq_of_iso φ R r
    -- Sum internEBCount over NG vs NH via ψ : (G[prunedSet B₀ c₀], c₀) ≃_r (H[prunedSet B'₀ c'₀], c'₀)!
    obtain ⟨ψ, hψ⟩ := hPruned
    have hsum_intern :
        (∑ y ∈ NG.attach, internEBCount (G.induce (prunedSet B₀ c₀ : Set V))
          ⟨c₀, self_mem_prunedSet B₀ c₀⟩
          ⟨y.1, mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp y.2).2.2)⟩ R r) =
        ∑ z ∈ NH.attach, internEBCount (H.induce (prunedSet B'₀ c'₀ : Set V))
          ⟨c'₀, self_mem_prunedSet B'₀ c'₀⟩
          ⟨z.1, mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp z.2).2.2)⟩ R r := by
      let mapN : {y : V // y ∈ NG} → {z : V // z ∈ NH} := fun y =>
        let img := ψ ⟨y.1, mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp y.2).2.2)⟩
        ⟨img.1, by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hyP : y.1 ∈ prunedSet B₀ c₀ := mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp y.2).2.2)
          have ⟨hyc, hync⟩ := (hNG_iff G hGc B₀ c₀ hEB₀ y.1 hyP).mp (Finset.mem_filter.mp y.2).2
          have himg_ne : img.1 ≠ c'₀ := fun h => hyc (congrArg Subtype.val (ψ.injective ((Subtype.ext h).trans hψ.symm)))
          have himg_nc : ¬ CutVertex (H.induce (prunedSet B'₀ c'₀ : Set V)) img :=
            fun hcut => hync ((cutVertex_iff_of_iso ψ _).mpr hcut)
          exact (hNG_iff H hHc B'₀ c'₀ hEB'₀ img.1 img.2).mpr ⟨himg_ne, himg_nc⟩⟩
      apply Finset.sum_bij (fun y _ => mapN y)
      · intro y _; exact Finset.mem_attach _ _
      · intro y₁ _ y₂ _ h
        have hv : (ψ ⟨y₁.1, mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp y₁.2).2.2)⟩).1 =
            (ψ ⟨y₂.1, mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp y₂.2).2.2)⟩).1 :=
          congrArg (fun z : {w : V // w ∈ NH} => z.1) h
        have h1 := ψ.injective (Subtype.ext hv)
        exact Subtype.ext (congrArg (fun z : (prunedSet B₀ c₀ : Set V) => z.1) h1)
      · intro z _
        let pre := ψ.symm ⟨z.1, mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp z.2).2.2)⟩
        have hpre_mem : pre.1 ∈ NG := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hzP : z.1 ∈ prunedSet B'₀ c'₀ := mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp z.2).2.2)
          have ⟨hzc, hznc⟩ := (hNG_iff H hHc B'₀ c'₀ hEB'₀ z.1 hzP).mp (Finset.mem_filter.mp z.2).2
          have hpre_ne : pre.1 ≠ c₀ := fun h => hzc (by
            have h1 : pre = ⟨c₀, self_mem_prunedSet B₀ c₀⟩ := Subtype.ext h
            have h2 := congrArg ψ h1
            rw [ψ.apply_symm_apply, hψ] at h2
            exact congrArg Subtype.val h2)
          have hpre_nc : ¬ CutVertex (G.induce (prunedSet B₀ c₀ : Set V)) pre :=
            fun hcut => hznc ((cutVertex_iff_of_iso ψ.symm _).mpr hcut)
          exact (hNG_iff G hGc B₀ c₀ hEB₀ pre.1 pre.2).mpr ⟨hpre_ne, hpre_nc⟩
        refine ⟨⟨pre.1, hpre_mem⟩, Finset.mem_attach _ _, ?_⟩
        apply Subtype.ext
        dsimp only [mapN]
        have hsub : (⟨pre.1, mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp hpre_mem).2.2)⟩ :
            (prunedSet B₀ c₀ : Set V)) = pre := Subtype.ext rfl
        rw [hsub, ψ.apply_symm_apply]
      · intro y _
        exact internEBCount_eq_of_rootedIso ψ hψ
          ⟨y.1, mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp y.2).2.2)⟩ R r
    have hdecompG : (∑ y ∈ NG, rootedEBCount (G.induce {u : V | u ≠ y}) R r) =
        NG.card + ∑ y ∈ NG.attach, internEBCount (G.induce (prunedSet B₀ c₀ : Set V))
          ⟨c₀, self_mem_prunedSet B₀ c₀⟩
          ⟨y.1, mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp y.2).2.2)⟩ R r := by
      rw [← Finset.sum_attach NG (fun y => rootedEBCount (G.induce {u : V | u ≠ y}) R r)]
      have hterm : ∀ y ∈ NG.attach,
          rootedEBCount (G.induce {u : V | u ≠ y.1}) R r =
          1 + internEBCount (G.induce (prunedSet B₀ c₀ : Set V))
            ⟨c₀, self_mem_prunedSet B₀ c₀⟩
            ⟨y.1, mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp y.2).2.2)⟩ R r := by
        intro y _
        have hyP : y.1 ∈ prunedSet B₀ c₀ := mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp y.2).2.2)
        have hync := (Finset.mem_filter.mp y.2).2.1
        have hyc : y.1 ≠ c₀ := fun h => (Finset.mem_filter.mp y.2).2.2 (h ▸ hEB₀.2.1)
        have hd := rootedEBCount_del_outside_endBlock hGc (by omega) hdegG hEB₀ hyP hyc hync R r
        simpa [R, r, RootedIso.refl] using hd
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_attach, smul_eq_mul, mul_one]
    have hdecompH : (∑ z ∈ NH, rootedEBCount (H.induce {u : V | u ≠ z}) R r) =
        (if RootedIso (H.induce (B'₀ : Set V)) ⟨c'₀, hEB'₀.2.1⟩ R r then NH.card else 0) +
        ∑ z ∈ NH.attach, internEBCount (H.induce (prunedSet B'₀ c'₀ : Set V))
          ⟨c'₀, self_mem_prunedSet B'₀ c'₀⟩
          ⟨z.1, mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp z.2).2.2)⟩ R r := by
      rw [← Finset.sum_attach NH (fun z => rootedEBCount (H.induce {u : V | u ≠ z}) R r)]
      have hterm : ∀ z ∈ NH.attach,
          rootedEBCount (H.induce {u : V | u ≠ z.1}) R r =
          (if RootedIso (H.induce (B'₀ : Set V)) ⟨c'₀, hEB'₀.2.1⟩ R r then 1 else 0) +
          internEBCount (H.induce (prunedSet B'₀ c'₀ : Set V))
            ⟨c'₀, self_mem_prunedSet B'₀ c'₀⟩
            ⟨z.1, mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp z.2).2.2)⟩ R r := by
        intro z _
        have hzP : z.1 ∈ prunedSet B'₀ c'₀ := mem_prunedSet.mpr (Or.inr (Finset.mem_filter.mp z.2).2.2)
        have hznc := (Finset.mem_filter.mp z.2).2.1
        have hzc : z.1 ≠ c'₀ := fun h => (Finset.mem_filter.mp z.2).2.2 (h ▸ hEB'₀.2.1)
        exact rootedEBCount_del_outside_endBlock hHc (by omega) hdegH hEB'₀ hzP hzc hznc R r
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_attach, smul_eq_mul]
      by_cases hri : RootedIso (H.induce (B'₀ : Set V)) ⟨c'₀, hEB'₀.2.1⟩ R r <;> simp [hri]
    rw [hdecompG, hdecompH, hsum_intern] at hsum_lhs
    by_cases hri : RootedIso (H.induce (B'₀ : Set V)) ⟨c'₀, hEB'₀.2.1⟩ R r
    · exact hri.symm
    · rw [if_neg hri] at hsum_lhs
      omega
  · -- Now 2 ≤ (minEndBlocks G).card!
    have hk2 : 2 ≤ (minEndBlocks G).card := by omega
    by_cases hsepP : ∃ v : (prunedSet B₀ c₀ : Set V), CutVertex (G.induce (prunedSet B₀ c₀ : Set V)) v
    · -- CASE 3: k ≥ 2 AND prunedSet B₀ c₀ is separable (G has ≥ 3 blocks)!
      have hsepP' : ∃ v : (prunedSet B'₀ c'₀ : Set V), CutVertex (H.induce (prunedSet B'₀ c'₀ : Set V)) v := by
        obtain ⟨ψ, _⟩ := hPruned
        obtain ⟨v, hv⟩ := hsepP
        exact ⟨ψ v, (cutVertex_iff_of_iso ψ v).mp hv⟩
      let aG := rootedEBCount G R r
      let aH := rootedEBCount H R r
      -- Note every end-block of G isomorphic to R = (G[B₀], c₀) has card = m + 1, hence lies in minEndBlocks G!
      -- Define prunedAwayCount(K, x) directly from card K - x (invariant under deck bijection σ!)
      let cardAway : SimpleGraph V → V → ℕ := fun K x =>
        let Kx := K.induce {u : V | u ≠ x}
        let sc := SmallComps Kx (minCompSize K)
        if h : ∃ w : {u : V | u ≠ x}, w ∉ sc ∧ ∃ u ∈ sc, Kx.Adj w u then
          let w := Classical.choose h
          awayEBCount (Kx.induce ((Finset.univ \ sc : Finset {u : V | u ≠ x}) : Set {u : V | u ≠ x}))
            ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Classical.choose_spec h).1⟩⟩ R r
        else 0
      -- For x ∈ B.erase c where B ∈ minEndBlocks K, cardAway K x = awayEBCount (K[prunedSet B c]) c R r!
      have hcardAway_eq : ∀ (K : SimpleGraph V) (hKc : K.Connected)
          (hdegK : ∀ v : V, 2 ≤ (K.neighborSet v).ncard)
          (B : Finset V) (c : V) (hEB : IsEndBlock K B c) (hBc : B.card = minCompSize K + 1)
          (x : V) (hx : x ∈ B.erase c),
          cardAway K x = awayEBCount (K.induce (prunedSet B c : Set V)) ⟨c, self_mem_prunedSet B c⟩ R r := by
        intro K hKc hdegK B c hEB hBc x hx
        have hS1 := smallComps_del_of_minEndBlock hKc (by omega) hdegK hEB hBc hx
        let Kx := K.induce {u : V | u ≠ x}
        let sc := SmallComps Kx (minCompSize K)
        let cK : {u : V | u ≠ x} := ⟨c, (Finset.mem_erase.mp hx).1.symm⟩
        have hex : ∃ w : {u : V | u ≠ x}, w ∉ sc ∧ ∃ u ∈ sc, Kx.Adj w u :=
          ⟨cK, (hS1.2.2 cK).mpr rfl⟩
        dsimp only [cardAway]
        rw [dif_pos hex]
        have hw_eq : Classical.choose hex = cK :=
          Subtype.ext ((hS1.2.2 (Classical.choose hex)).mp (Classical.choose_spec hex))
        let PK : Finset {u : V | u ≠ x} := Finset.univ \ sc
        have hPK_img : PK.image Subtype.val = prunedSet B c := by
          ext z; simp only [PK, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Subtype.exists, mem_prunedSet]
          constructor
          · rintro ⟨a, hax, ha_not, rfl⟩
            by_cases haB : a ∈ B
            · by_cases hac : a = c
              · exact Or.inl hac
              · exfalso
                have h1 : a ∈ sc.image Subtype.val := by
                  rw [hS1.1]; exact Finset.mem_erase.mpr ⟨hax, Finset.mem_erase.mpr ⟨hac, haB⟩⟩
                obtain ⟨u, hu, hua⟩ := Finset.mem_image.mp h1
                have hueq : u = ⟨a, hax⟩ := Subtype.ext hua
                exact ha_not (hueq ▸ hu)
            · exact Or.inr haB
          · intro hz
            have hzx : z ≠ x := by
              rintro rfl
              rcases hz with hxc | hxnotB
              · exact (Finset.mem_erase.mp hx).1 hxc
              · exact hxnotB (Finset.mem_erase.mp hx).2
            refine ⟨z, hzx, ?_, rfl⟩
            intro hz_in
            have h1 : z ∈ (B.erase c).erase x := hS1.1 ▸ Finset.mem_image_of_mem Subtype.val hz_in
            rcases hz with rfl | hznotB
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1 rfl
            · exact hznotB (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2
        have hri : RootedIso (Kx.induce (PK : Set {u : V | u ≠ x}))
            ⟨Classical.choose hex, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Classical.choose_spec hex).1⟩⟩
            (K.induce (prunedSet B c : Set V)) ⟨c, self_mem_prunedSet B c⟩ :=
          (rootedIso_induce_set {u : V | u ≠ x} K PK (Classical.choose hex)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Classical.choose_spec hex).1⟩)).trans
            (rootedIso_induce_congr K hPK_img (Classical.choose hex).1 c
              (Finset.mem_image_of_mem Subtype.val (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Classical.choose_spec hex).1⟩))
              (self_mem_prunedSet B c) (congrArg Subtype.val hw_eq))
        exact awayEBCount_eq_of_rootedIso hri R r
      -- Sum cardAway over minEBVerts G vs minEBVerts H:
      have hsum_eq : ∑ x ∈ minEBVerts G, cardAway G x = ∑ y ∈ minEBVerts H, cardAway H y := by
        apply Finset.sum_bij (fun x _ => σ x)
        · intro x hx; exact (sigma_mem_minEBVerts hV hGc hHc hdegG hdegH hsepG hsepH σ hσ x).mp hx
        · intro x₁ _ x₂ _ h; exact σ.injective h
        · intro y hy; exact ⟨σ.symm y, (sigma_mem_minEBVerts hV hGc hHc hdegG hdegH hsepG hsepH σ hσ (σ.symm y)).mpr
            (by simpa using hy), σ.apply_symm_apply y⟩
        · intro x hx
          obtain ⟨B, c, hEB, hBc, hxB⟩ := (Finset.mem_filter.mp hx).2
          have hy := (sigma_mem_minEBVerts hV hGc hHc hdegG hdegH hsepG hsepH σ hσ x).mp hx
          obtain ⟨B', c', hEB', hB'c, hyB'⟩ := (Finset.mem_filter.mp hy).2
          rw [hcardAway_eq G hGc hdegG B c hEB hBc x hxB,
              hcardAway_eq H hHc hdegH B' c' hEB' hB'c (σ x) hyB']
          exact awayEBCount_eq_of_rootedIso
            (pruned_rootedIso_of_minEBVert hV hGc hHc hdegG hdegH σ hσ hEB hBc hxB hEB' hB'c hyB') R r
      -- Compute ∑_{x ∈ minEBVerts K} cardAway K x = m * ((minEndBlocks K).card - 1) * rootedEBCount K R r!
      have hsum_formula : ∀ (K : SimpleGraph V) (hKc : K.Connected)
          (hdegK : ∀ v : V, 2 ≤ (K.neighborSet v).ncard)
          (B₁ : Finset V) (c₁ : V) (hEB₁ : IsEndBlock K B₁ c₁)
          (hsep₁ : ∃ v : (prunedSet B₁ c₁ : Set V), CutVertex (K.induce (prunedSet B₁ c₁ : Set V)) v)
          (hmK : minCompSize K = minCompSize G),
          (∑ x ∈ minEBVerts K, cardAway K x) + minCompSize K * rootedEBCount K R r =
            minCompSize K * (minEndBlocks K).card * rootedEBCount K R r := by
        intro K hKc hdegK B₁ c₁ hEB₁ hsep₁ hmK
        let cutOf : Finset V → V := fun B =>
          if h : ∃ c : V, IsEndBlock K B c then Classical.choose h else c₁
        have hcut_spec : ∀ B ∈ minEndBlocks K, IsEndBlock K B (cutOf B) := by
          intro B hB
          have hex : ∃ c : V, IsEndBlock K B c := (Finset.mem_filter.mp hB).2.2
          simp only [cutOf, dif_pos hex]
          exact Classical.choose_spec hex
        have hpart : minEBVerts K = (minEndBlocks K).biUnion fun B => B.erase (cutOf B) := by
          ext x
          simp only [minEBVerts, minEndBlocks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · rintro ⟨B, c, hEB, hBc, hx⟩
            have hBmem : B ∈ minEndBlocks K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBc, ⟨c, hEB⟩⟩
            have hEB' := hcut_spec B hBmem
            have hceq : cutOf B = c := hEB.2.2.2 (cutOf B) hEB'.2.1 hEB'.2.2.1
            exact ⟨B, ⟨hBc, ⟨c, hEB⟩⟩, hceq.symm ▸ hx⟩
          · rintro ⟨B, ⟨hBc, hex⟩, hx⟩
            have hBmem : B ∈ minEndBlocks K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBc, hex⟩
            exact ⟨B, cutOf B, hcut_spec B hBmem, hBc, hx⟩
        have hdisj : Set.PairwiseDisjoint (minEndBlocks K : Set (Finset V)) fun B => B.erase (cutOf B) := by
          intro A₁ hA₁ A₂ hA₂ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          have hE₁ := hcut_spec A₁ hA₁; have hE₂ := hcut_spec A₂ hA₂
          exact (Finset.mem_erase.mp hx₁).1 (hE₁.2.2.2 x (Finset.mem_erase.mp hx₁).2
            (cutVertex_of_mem_two_blocks hE₁.1 hE₂.1 hne (Finset.mem_erase.mp hx₁).2 (Finset.mem_erase.mp hx₂).2))
        rw [hpart, Finset.sum_biUnion hdisj]
        have hinner : ∀ B ∈ minEndBlocks K,
            ∑ x ∈ B.erase (cutOf B), cardAway K x =
              minCompSize K * awayEBCount (K.induce (prunedSet B (cutOf B) : Set V))
                ⟨cutOf B, self_mem_prunedSet B (cutOf B)⟩ R r := by
          intro B hB
          have hEB := hcut_spec B hB
          have hBc : B.card = minCompSize K + 1 := (Finset.mem_filter.mp hB).2.1
          rw [Finset.sum_congr rfl (fun x hx => hcardAway_eq K hKc hdegK B (cutOf B) hEB hBc x hx),
              Finset.sum_const, Finset.card_erase_of_mem hEB.2.1, hBc, smul_eq_mul, Nat.add_sub_cancel]
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
        -- Also count how many B ∈ minEndBlocks K satisfy RootedIso (K[B], cutOf B) R r: it equals rootedEBCount K R r!
        have hR_count :
            (∑ B ∈ minEndBlocks K, if ∃ hEB : IsEndBlock K B (cutOf B),
              RootedIso (K.induce (B : Set V)) ⟨cutOf B, hEB.2.1⟩ R r then 1 else 0) =
            rootedEBCount K R r := by
          rw [← Finset.card_filter]
          unfold rootedEBCount
          congr 1
          ext B
          simp only [minEndBlocks, blocksFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨_, _⟩, hEB, hri⟩
            exact ⟨hEB.1, cutOf B, hEB, hri⟩
          · rintro ⟨_, c, hEB, hri⟩
            have hBc : B.card = minCompSize K + 1 := by
              obtain ⟨φ, _⟩ := hri
              have h1 : B.card = B₀.card := by simpa using Fintype.card_congr φ.toEquiv
              rw [h1, hB₀card, hmK]
            have hBmem : B ∈ minEndBlocks K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBc, ⟨c, hEB⟩⟩
            have hEB' := hcut_spec B hBmem
            have hceq : cutOf B = c := hEB.2.2.2 (cutOf B) hEB'.2.1 hEB'.2.2.1
            refine ⟨⟨hBc, ⟨c, hEB⟩⟩, hEB', ?_⟩
            obtain ⟨φ, hφ⟩ := hri
            exact ⟨φ, by convert hφ using 2; exact Subtype.ext hceq⟩
        have hstep_sum :
            (∑ B ∈ minEndBlocks K, awayEBCount (K.induce (prunedSet B (cutOf B) : Set V))
              ⟨cutOf B, self_mem_prunedSet B (cutOf B)⟩ R r) +
            rootedEBCount K R r =
            (minEndBlocks K).card * rootedEBCount K R r := by
          conv_lhs => rw [← hR_count]
          rw [← Finset.sum_add_distrib]
          have hterm : ∀ B ∈ minEndBlocks K,
              awayEBCount (K.induce (prunedSet B (cutOf B) : Set V))
                ⟨cutOf B, self_mem_prunedSet B (cutOf B)⟩ R r +
              (if ∃ hEB : IsEndBlock K B (cutOf B),
                RootedIso (K.induce (B : Set V)) ⟨cutOf B, hEB.2.1⟩ R r then 1 else 0) =
              rootedEBCount K R r := by
            intro B hB
            have hEB := hcut_spec B hB
            have hsepB := prunedSet_separable_of_exists_pruned_separable hKc (by omega) hdegK hEB₁ hEB hsep₁
            have haway := awayEBCount_pruned_add hKc (by omega) hdegK hEB hsepB R r
            by_cases hri : RootedIso (K.induce (B : Set V)) ⟨cutOf B, hEB.2.1⟩ R r
            · rw [if_pos ⟨hEB, hri⟩]
              simpa [if_pos hri] using haway
            · rw [if_neg (by rintro ⟨_, h⟩; exact hri h)]
              simpa [if_neg hri] using haway
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
        calc
          minCompSize K * (∑ B ∈ minEndBlocks K, awayEBCount (K.induce (prunedSet B (cutOf B) : Set V))
              ⟨cutOf B, self_mem_prunedSet B (cutOf B)⟩ R r) + minCompSize K * rootedEBCount K R r
              = minCompSize K * ((∑ B ∈ minEndBlocks K, awayEBCount (K.induce (prunedSet B (cutOf B) : Set V))
                  ⟨cutOf B, self_mem_prunedSet B (cutOf B)⟩ R r) + rootedEBCount K R r) := (mul_add _ _ _).symm
          _ = minCompSize K * ((minEndBlocks K).card * rootedEBCount K R r) := by rw [hstep_sum]
          _ = minCompSize K * (minEndBlocks K).card * rootedEBCount K R r := (mul_assoc _ _ _).symm
      have hG_form := hsum_formula G hGc hdegG B₀ c₀ hEB₀ hsepP rfl
      have hH_form := hsum_formula H hHc hdegH B'₀ c'₀ hEB'₀ hsepP' hm_eq.symm
      rw [← hm_eq, ← hEBcard_eq] at hH_form
      have ha_eq : aG = aH := by
        have h1 : minCompSize G * ((minEndBlocks G).card - 1) * aG =
            ∑ x ∈ minEBVerts G, cardAway G x := by
          have hsub : minCompSize G * (minEndBlocks G).card * aG =
              minCompSize G * ((minEndBlocks G).card - 1) * aG + minCompSize G * aG := by
            have : (minEndBlocks G).card = ((minEndBlocks G).card - 1) + 1 := by omega
            conv_lhs => rw [this]
            ring
          change (∑ x ∈ minEBVerts G, cardAway G x) + minCompSize G * aG =
              minCompSize G * (minEndBlocks G).card * aG at hG_form
          omega
        have h2 : minCompSize G * ((minEndBlocks G).card - 1) * aH =
            ∑ y ∈ minEBVerts H, cardAway H y := by
          have hsub : minCompSize G * (minEndBlocks G).card * aH =
              minCompSize G * ((minEndBlocks G).card - 1) * aH + minCompSize G * aH := by
            have : (minEndBlocks G).card = ((minEndBlocks G).card - 1) + 1 := by omega
            conv_lhs => rw [this]
            ring
          change (∑ y ∈ minEBVerts H, cardAway H y) + minCompSize G * aH =
              minCompSize G * (minEndBlocks G).card * aH at hH_form
          omega
        have hpos : 0 < minCompSize G * ((minEndBlocks G).card - 1) := by
          have : 0 < minCompSize G := by omega
          have : 0 < (minEndBlocks G).card - 1 := by omega
          exact Nat.mul_pos ‹_› ‹_›
        exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans (hsum_eq.trans h2.symm))
      have hawayG := awayEBCount_pruned_add hGc (by omega) hdegG hEB₀ hsepP R r
      have hawayH := awayEBCount_pruned_add hHc (by omega) hdegH hEB'₀ hsepP' R r
      have haway_eq := awayEBCount_eq_of_rootedIso hPruned R r
      have hrefl : RootedIso (G.induce (B₀ : Set V)) ⟨c₀, hEB₀.2.1⟩ R r := RootedIso.refl _ _
      rw [if_pos hrefl] at hawayG
      by_cases hri : RootedIso (H.induce (B'₀ : Set V)) ⟨c'₀, hEB'₀.2.1⟩ R r
      · exact hri.symm
      · rw [if_neg hri] at hawayH
        change awayEBCount _ _ R r + 1 = aG at hawayG
        change awayEBCount _ _ R r + 0 = aH at hawayH
        omega
    · -- CASE 2: k ≥ 2 AND prunedSet B₀ c₀ has NO cut-vertex (G and H each have ONLY 2 blocks, both of size m + 1)!
      push Not at hsepP
      have hsepP' : ∀ v : (prunedSet B'₀ c'₀ : Set V), ¬ CutVertex (H.induce (prunedSet B'₀ c'₀ : Set V)) v := by
        obtain ⟨ψ, _⟩ := hPruned
        intro v hv
        exact hsepP (ψ.symm v) ((cutVertex_iff_of_iso ψ.symm v).mp hv)
      -- Helper: if prunedSet B c has no cut-vertex and 2 ≤ (minEndBlocks K).card, then
      -- K has ONLY two blocks B and prunedSet B c, both in minEndBlocks K with cut-vertex c!
      have htwo_blocks : ∀ (K : SimpleGraph V) (hKc : K.Connected)
          (hdegK : ∀ v : V, 2 ≤ (K.neighborSet v).ncard)
          (B : Finset V) (c : V) (hEB : IsEndBlock K B c) (hBc : B.card = minCompSize K + 1)
          (hkK : 2 ≤ (minEndBlocks K).card)
          (hno : ∀ v : (prunedSet B c : Set V), ¬ CutVertex (K.induce (prunedSet B c : Set V)) v),
          IsEndBlock K (prunedSet B c) c ∧ (prunedSet B c).card = minCompSize K + 1 ∧
          minEBVerts K = B.erase c ∪ (prunedSet B c).erase c ∧
          prunedSet (prunedSet B c) c = B := by
        intro K hKc hdegK B c hEB hBc hkK hno
        have hPns : IsNonSep K (prunedSet B c) := by
          have hPcard : 2 ≤ (prunedSet B c).card := by
            have h1 := prunedSet_card_ge hEB
            have h2 := two_le_minCompSize ⟨c, hEB.2.2.1⟩ (by omega) hdegK; omega
          refine ⟨hPcard, prunedSet_connected hKc hEB, ?_⟩
          intro x hx
          have hconn_x : ((K.induce (prunedSet B c : Set V)).induce {u : (prunedSet B c : Set V) | u ≠ ⟨x, hx⟩}).Connected := by
            by_contra h; exact hno ⟨x, hx⟩ h
          let e : ((K.induce (prunedSet B c : Set V)).induce {u : (prunedSet B c : Set V) | u ≠ ⟨x, hx⟩}) ≃g
              (K.induce (((prunedSet B c).erase x : Finset V) : Set V)) :=
            { toFun := fun u => ⟨u.1.1, Finset.mem_erase.mpr ⟨fun h => u.2 (Subtype.ext h), u.1.2⟩⟩
              invFun := fun u => ⟨⟨u.1, (Finset.mem_erase.mp u.2).2⟩, fun h => (Finset.mem_erase.mp u.2).1 (congrArg Subtype.val h)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := by intro a b; rfl }
          exact connected_of_iso e hconn_x
        have hPblock : IsBlock K (prunedSet B c) := by
          refine ⟨hPns, ?_⟩
          intro B' hsub hns'
          rcases isNonSep_subset_of_endBlock hEB hns' with hsubB | hsubP
          · have hsub1 : prunedSet B c ⊆ {c} := by
              intro z hz; rcases mem_prunedSet.mp hz with rfl | hnotB
              · exact Finset.mem_singleton_self _
              · exact absurd (hsubB (hsub hz)) hnotB
            have := Finset.card_le_card hsub1
            rw [Finset.card_singleton] at this; have := hPns.1; omega
          · exact Finset.Subset.antisymm hsubP hsub
        have hall_blocks : ∀ D : Finset V, IsBlock K D → D = B ∨ D = prunedSet B c := by
          intro D hD
          rcases isNonSep_subset_of_endBlock hEB hD.1 with h1 | h2
          · exact Or.inl (hD.2 B h1 hEB.1.1).symm
          · exact Or.inr (hD.2 (prunedSet B c) h2 hPns).symm
        have hP_ne_B : prunedSet B c ≠ B := by
          intro heq
          have hsub1 : B ⊆ {c} := by
            intro z hz
            rcases mem_prunedSet.mp (heq.symm ▸ hz) with rfl | hnotB
            · exact Finset.mem_singleton_self _
            · exact absurd hz hnotB
          have := Finset.card_le_card hsub1; rw [Finset.card_singleton] at this; have := hEB.1.1.1; omega
        have hP_in_min : prunedSet B c ∈ minEndBlocks K := by
          -- minEndBlocks K has card ≥ 2 and every element is B or prunedSet B c!
          have hsub2 : minEndBlocks K ⊆ {B, prunedSet B c} := by
            intro D hD
            obtain ⟨_, cD, hEBD⟩ := (Finset.mem_filter.mp hD).2
            rcases hall_blocks D hEBD.1 with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hcard2 : ({B, prunedSet B c} : Finset (Finset V)).card = 2 := Finset.card_pair hP_ne_B.symm
          have heq2 : minEndBlocks K = {B, prunedSet B c} :=
            Finset.eq_of_subset_of_card_le hsub2 (by omega)
          rw [heq2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hPcard : (prunedSet B c).card = minCompSize K + 1 := (Finset.mem_filter.mp hP_in_min).2.1
        obtain ⟨cP, hEBP⟩ := (Finset.mem_filter.mp hP_in_min).2.2
        have hcP_eq : cP = c := (hEBP.2.2.2 c (self_mem_prunedSet B c) hEB.2.2.1).symm
        rw [hcP_eq] at hEBP
        have hverts : minEBVerts K = B.erase c ∪ (prunedSet B c).erase c := by
          ext x
          simp only [minEBVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨D, cD, hEBD, _, hxD⟩
            rcases hall_blocks D hEBD.1 with rfl | rfl
            · left; have : cD = c := hEB.2.2.2 cD hEBD.2.1 hEBD.2.2.1; exact this ▸ hxD
            · right; have : cD = c := hEBP.2.2.2 cD hEBD.2.1 hEBD.2.2.1; exact this ▸ hxD
          · rintro (hx | hx)
            · exact ⟨B, c, hEB, hBc, hx⟩
            · exact ⟨prunedSet B c, c, hEBP, hPcard, hx⟩
        have hinv : prunedSet (prunedSet B c) c = B := by
          ext z; simp only [mem_prunedSet]
          constructor
          · rintro (rfl | hnot); · exact hEB.2.1
            · by_contra hnotB; exact hnot (Or.inr hnotB)
          · intro hzB
            by_cases hzc : z = c
            · exact Or.inl hzc
            · exact Or.inr (by rintro (h1 | h2); exact hzc h1; exact h2 hzB)
        exact ⟨hEBP, hPcard, hverts, hinv⟩
      obtain ⟨hEB₁, hB₁card, hvertsG, hinvG⟩ := htwo_blocks G hGc hdegG B₀ c₀ hEB₀ hB₀card hk2 hsepP
      obtain ⟨hEB'₁, hB'₁card, hvertsH, hinvH⟩ := htwo_blocks H hHc hdegH B'₀ c'₀ hEB'₀ hB'₀card (hEBcard_eq ▸ hk2) hsepP'
      -- Count x ∈ minEBVerts K whose Pruned(K - x) ≃_r R!
      let matchesR : SimpleGraph V → V → Prop := fun K x =>
        let Kx := K.induce {u : V | u ≠ x}
        let sc := SmallComps Kx (minCompSize K)
        ∃ w : {u : V | u ≠ x}, ∃ hw : w ∉ sc ∧ ∃ u ∈ sc, Kx.Adj w u,
          RootedIso (Kx.induce ((Finset.univ \ sc : Finset {u : V | u ≠ x}) : Set {u : V | u ≠ x}))
            ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw.1⟩⟩ R r
      have hmatches_eq : ∀ (K : SimpleGraph V) (hKc : K.Connected)
          (hdegK : ∀ v : V, 2 ≤ (K.neighborSet v).ncard)
          (B : Finset V) (c : V) (hEB : IsEndBlock K B c) (hBc : B.card = minCompSize K + 1)
          (x : V) (hx : x ∈ B.erase c),
          matchesR K x ↔ RootedIso (K.induce (prunedSet B c : Set V)) ⟨c, self_mem_prunedSet B c⟩ R r := by
        intro K hKc hdegK B c hEB hBc x hx
        have hS1 := smallComps_del_of_minEndBlock hKc (by omega) hdegK hEB hBc hx
        let Kx := K.induce {u : V | u ≠ x}
        let sc := SmallComps Kx (minCompSize K)
        let PK : Finset {u : V | u ≠ x} := Finset.univ \ sc
        let cK : {u : V | u ≠ x} := ⟨c, (Finset.mem_erase.mp hx).1.symm⟩
        have hcK_bd : cK ∉ sc ∧ ∃ u ∈ sc, Kx.Adj cK u := (hS1.2.2 cK).mpr rfl
        have hPK_img : PK.image Subtype.val = prunedSet B c := by
          ext z; simp only [PK, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Subtype.exists, mem_prunedSet]
          constructor
          · rintro ⟨a, hax, ha_not, rfl⟩
            by_cases haB : a ∈ B
            · by_cases hac : a = c
              · exact Or.inl hac
              · exfalso
                have h1 : a ∈ sc.image Subtype.val := by
                  rw [hS1.1]; exact Finset.mem_erase.mpr ⟨hax, Finset.mem_erase.mpr ⟨hac, haB⟩⟩
                obtain ⟨u, hu, hua⟩ := Finset.mem_image.mp h1
                have hueq : u = ⟨a, hax⟩ := Subtype.ext hua
                exact ha_not (hueq ▸ hu)
            · exact Or.inr haB
          · intro hz
            have hzx : z ≠ x := by
              rintro rfl
              rcases hz with hxc | hxnotB
              · exact (Finset.mem_erase.mp hx).1 hxc
              · exact hxnotB (Finset.mem_erase.mp hx).2
            refine ⟨z, hzx, ?_, rfl⟩
            intro hz_in
            have h1 : z ∈ (B.erase c).erase x := hS1.1 ▸ Finset.mem_image_of_mem Subtype.val hz_in
            rcases hz with rfl | hznotB
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1 rfl
            · exact hznotB (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2
        have hri_c : RootedIso (Kx.induce (PK : Set {u : V | u ≠ x}))
            ⟨cK, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcK_bd.1⟩⟩
            (K.induce (prunedSet B c : Set V)) ⟨c, self_mem_prunedSet B c⟩ :=
          (rootedIso_induce_set {u : V | u ≠ x} K PK cK
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcK_bd.1⟩)).trans
            (rootedIso_induce_congr K hPK_img cK.1 c
              (Finset.mem_image_of_mem Subtype.val (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcK_bd.1⟩))
              (self_mem_prunedSet B c) rfl)
        constructor
        · rintro ⟨w, hw, hri⟩
          have hw_eq : w = cK := Subtype.ext ((hS1.2.2 w).mp hw)
          subst hw_eq; exact hri_c.symm.trans hri
        · intro hri; exact ⟨cK, hcK_bd, hri_c.trans hri⟩
      have hcnt_eq : ((minEBVerts G).filter (matchesR G)).card =
          ((minEBVerts H).filter (matchesR H)).card := by
        apply Finset.card_bij (fun x _ => σ x)
        · intro x hx
          have hxM := (Finset.mem_filter.mp hx).1
          have hyM := (sigma_mem_minEBVerts hV hGc hHc hdegG hdegH hsepG hsepH σ hσ x).mp hxM
          obtain ⟨B, c, hEB, hBc, hxB⟩ := (Finset.mem_filter.mp hxM).2
          obtain ⟨B', c', hEB', hB'c, hyB'⟩ := (Finset.mem_filter.mp hyM).2
          have h1 := (hmatches_eq G hGc hdegG B c hEB hBc x hxB).mp (Finset.mem_filter.mp hx).2
          have h2 := pruned_rootedIso_of_minEBVert hV hGc hHc hdegG hdegH σ hσ hEB hBc hxB hEB' hB'c hyB'
          exact Finset.mem_filter.mpr ⟨hyM, (hmatches_eq H hHc hdegH B' c' hEB' hB'c (σ x) hyB').mpr (h2.symm.trans h1)⟩
        · intro x₁ _ x₂ _ h; exact σ.injective h
        · intro y hy
          have hyM := (Finset.mem_filter.mp hy).1
          have hxM := (sigma_mem_minEBVerts hV hGc hHc hdegG hdegH hsepG hsepH σ hσ (σ.symm y)).mpr (by simpa using hyM)
          obtain ⟨B, c, hEB, hBc, hxB⟩ := (Finset.mem_filter.mp hxM).2
          obtain ⟨B', c', hEB', hB'c, hyB'⟩ := (Finset.mem_filter.mp hyM).2
          have hyB'' : σ (σ.symm y) ∈ B'.erase c' := by simpa using hyB'
          have h1 := (hmatches_eq H hHc hdegH B' c' hEB' hB'c y hyB').mp (Finset.mem_filter.mp hy).2
          have h2 := pruned_rootedIso_of_minEBVert hV hGc hHc hdegG hdegH σ hσ hEB hBc hxB hEB' hB'c hyB''
          refine ⟨σ.symm y, Finset.mem_filter.mpr ⟨hxM,
            (hmatches_eq G hGc hdegG B c hEB hBc (σ.symm y) hxB).mpr (h2.trans h1)⟩, σ.apply_symm_apply y⟩
      -- Evaluate both cardinalities explicitly!
      have hdisjG : Disjoint (B₀.erase c₀) ((prunedSet B₀ c₀).erase c₀) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases mem_prunedSet.mp (Finset.mem_erase.mp hx2).2 with h1 | h2
        · exact (Finset.mem_erase.mp hx1).1 h1
        · exact h2 (Finset.mem_erase.mp hx1).2
      have hdisjH : Disjoint (B'₀.erase c'₀) ((prunedSet B'₀ c'₀).erase c'₀) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases mem_prunedSet.mp (Finset.mem_erase.mp hx2).2 with h1 | h2
        · exact (Finset.mem_erase.mp hx1).1 h1
        · exact h2 (Finset.mem_erase.mp hx1).2
      have hG_eval : ((minEBVerts G).filter (matchesR G)).card =
          (if RootedIso (G.induce (prunedSet B₀ c₀ : Set V)) ⟨c₀, self_mem_prunedSet B₀ c₀⟩ R r then minCompSize G else 0) +
          minCompSize G := by
        rw [hvertsG, Finset.filter_union, Finset.card_union_of_disjoint
          (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjG)]
        congr 1
        · by_cases h1 : RootedIso (G.induce (prunedSet B₀ c₀ : Set V)) ⟨c₀, self_mem_prunedSet B₀ c₀⟩ R r
          · rw [if_pos h1]
            have hall : (B₀.erase c₀).filter (matchesR G) = B₀.erase c₀ := by
              rw [Finset.filter_eq_self]
              intro x hx; exact (hmatches_eq G hGc hdegG B₀ c₀ hEB₀ hB₀card x hx).mpr h1
            rw [hall, Finset.card_erase_of_mem hEB₀.2.1, hB₀card]; omega
          · rw [if_neg h1]
            have hemp : (B₀.erase c₀).filter (matchesR G) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx; exact h1 ((hmatches_eq G hGc hdegG B₀ c₀ hEB₀ hB₀card x (Finset.mem_filter.mp hx).1).mp (Finset.mem_filter.mp hx).2)
            rw [hemp, Finset.card_empty]
        · have hall : ((prunedSet B₀ c₀).erase c₀).filter (matchesR G) = (prunedSet B₀ c₀).erase c₀ := by
            rw [Finset.filter_eq_self]
            intro x hx
            rw [hmatches_eq G hGc hdegG (prunedSet B₀ c₀) c₀ hEB₁ hB₁card x hx]
            exact rootedIso_induce_congr G hinvG c₀ c₀ (self_mem_prunedSet _ c₀) hEB₀.2.1 rfl
          rw [hall, Finset.card_erase_of_mem (self_mem_prunedSet B₀ c₀), hB₁card]; omega
      have hH_eval : ((minEBVerts H).filter (matchesR H)).card =
          (if RootedIso (H.induce (prunedSet B'₀ c'₀ : Set V)) ⟨c'₀, self_mem_prunedSet B'₀ c'₀⟩ R r then minCompSize H else 0) +
          (if RootedIso (H.induce (B'₀ : Set V)) ⟨c'₀, hEB'₀.2.1⟩ R r then minCompSize H else 0) := by
        rw [hvertsH, Finset.filter_union, Finset.card_union_of_disjoint
          (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjH)]
        congr 1
        · by_cases h1 : RootedIso (H.induce (prunedSet B'₀ c'₀ : Set V)) ⟨c'₀, self_mem_prunedSet B'₀ c'₀⟩ R r
          · rw [if_pos h1]
            have hall : (B'₀.erase c'₀).filter (matchesR H) = B'₀.erase c'₀ := by
              rw [Finset.filter_eq_self]
              intro y hy; exact (hmatches_eq H hHc hdegH B'₀ c'₀ hEB'₀ hB'₀card y hy).mpr h1
            rw [hall, Finset.card_erase_of_mem hEB'₀.2.1, hB'₀card]; omega
          · rw [if_neg h1]
            have hemp : (B'₀.erase c'₀).filter (matchesR H) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro y hy; exact h1 ((hmatches_eq H hHc hdegH B'₀ c'₀ hEB'₀ hB'₀card y (Finset.mem_filter.mp hy).1).mp (Finset.mem_filter.mp hy).2)
            rw [hemp, Finset.card_empty]
        · have hinv_ri : RootedIso (H.induce (prunedSet (prunedSet B'₀ c'₀) c'₀ : Set V))
              ⟨c'₀, self_mem_prunedSet _ c'₀⟩ (H.induce (B'₀ : Set V)) ⟨c'₀, hEB'₀.2.1⟩ :=
            rootedIso_induce_congr H hinvH c'₀ c'₀ (self_mem_prunedSet _ c'₀) hEB'₀.2.1 rfl
          by_cases h2 : RootedIso (H.induce (B'₀ : Set V)) ⟨c'₀, hEB'₀.2.1⟩ R r
          · rw [if_pos h2]
            have hall : ((prunedSet B'₀ c'₀).erase c'₀).filter (matchesR H) = (prunedSet B'₀ c'₀).erase c'₀ := by
              rw [Finset.filter_eq_self]
              intro y hy
              exact (hmatches_eq H hHc hdegH (prunedSet B'₀ c'₀) c'₀ hEB'₁ hB'₁card y hy).mpr (hinv_ri.trans h2)
            rw [hall, Finset.card_erase_of_mem (self_mem_prunedSet B'₀ c'₀), hB'₁card]; omega
          · rw [if_neg h2]
            have hemp : ((prunedSet B'₀ c'₀).erase c'₀).filter (matchesR H) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro y hy
              have h3 := (hmatches_eq H hHc hdegH (prunedSet B'₀ c'₀) c'₀ hEB'₁ hB'₁card y
                (Finset.mem_filter.mp hy).1).mp (Finset.mem_filter.mp hy).2
              exact h2 (hinv_ri.symm.trans h3)
            rw [hemp, Finset.card_empty]
      have hiff_P : RootedIso (G.induce (prunedSet B₀ c₀ : Set V)) ⟨c₀, self_mem_prunedSet B₀ c₀⟩ R r ↔
          RootedIso (H.induce (prunedSet B'₀ c'₀ : Set V)) ⟨c'₀, self_mem_prunedSet B'₀ c'₀⟩ R r :=
        ⟨fun h => hPruned.symm.trans h, fun h => hPruned.trans h⟩
      rw [hG_eval, hH_eval, ← hm_eq, hiff_P] at hcnt_eq
      by_cases h2 : RootedIso (H.induce (B'₀ : Set V)) ⟨c'₀, hEB'₀.2.1⟩ R r
      · exact h2.symm
      · rw [if_neg h2] at hcnt_eq
        omega

end Bondy1969

theorem OMA.solution : OMA.R_mse_23945_R1_H2_R1.H3 := by
  intro V _ hV G H _ _ hD hGc hHc _ _ hdegG _ hsepG
  exact Bondy1969.bondy_separable_reconstructible hV G H hD hGc hHc hdegG hsepG
