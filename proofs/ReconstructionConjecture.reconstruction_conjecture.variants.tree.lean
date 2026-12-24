import FormalConjectures.Wikipedia.ReconstructionConjecture

/-!
# Kelly's Tree Reconstruction Theorem

Compact centroid-based proof of `ReconstructionConjecture.reconstruction_conjecture.variants.tree`:
every finite tree on at least 3 vertices is determined up to isomorphism by its vertex-deleted deck.
-/

namespace OMA_KellyTree

open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

noncomputable section

private lemma mem_nb {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    (h : v ∈ G.neighborFinset u) : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp h

private lemma nb_mem {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr h

private lemma path_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {p q : T.Walk u v} (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩)

private lemma path_len_eq_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {p : T.Walk u v} (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨q, hq, hql⟩ := (hT.connected u v).exists_path_of_dist
  rw [path_eq hT hp hq, hql]

private lemma iso_dist_le {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) (u v : α) : H.dist (φ u) (φ v) ≤ G.dist u v := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    exact (dist_le (p.map φ.toHom)).trans (by simp [hp])
  · have hnr : ¬ H.Reachable (φ u) (φ v) := fun ⟨q⟩ => hr ⟨by simpa using q.map φ.symm.toHom⟩
    rw [dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hnr)]; exact Nat.zero_le _

private lemma iso_dist_eq {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) (u v : α) : H.dist (φ u) (φ v) = G.dist u v :=
  le_antisymm (iso_dist_le φ u v) (by simpa using iso_dist_le φ.symm (φ u) (φ v))

/- ### Section 1: Rooted graph isomorphism types (`RType`) -/

private abbrev RFin (k : ℕ) := SimpleGraph (Fin k) × Fin k

private def rIso {α β : Type*} (G : SimpleGraph α) (a : α) (H : SimpleGraph β) (b : β) : Prop :=
  ∃ φ : G ≃g H, φ a = b

private lemma rIso_refl {α : Type*} (G : SimpleGraph α) (a : α) : rIso G a G a :=
  ⟨Iso.refl, rfl⟩

private lemma rIso_symm {α β : Type*} {G : SimpleGraph α} {a : α} {H : SimpleGraph β} {b : β}
    (h : rIso G a H b) : rIso H b G a := by
  obtain ⟨φ, hφ⟩ := h; exact ⟨φ.symm, by rw [← hφ, RelIso.symm_apply_apply]⟩

private lemma rIso_trans {α β γ : Type*} {G : SimpleGraph α} {a : α} {H : SimpleGraph β} {b : β}
    {K : SimpleGraph γ} {c : γ} (h1 : rIso G a H b) (h2 : rIso H b K c) : rIso G a K c := by
  obtain ⟨φ, hφ⟩ := h1; obtain ⟨ψ, hψ⟩ := h2
  exact ⟨φ.trans ψ, by simp [hφ, hψ]⟩

private def rSetoid (k : ℕ) : Setoid (RFin k) where
  r x y := rIso x.1 x.2 y.1 y.2
  iseqv := ⟨fun x => rIso_refl x.1 x.2, fun h => rIso_symm h, fun h1 h2 => rIso_trans h1 h2⟩

private abbrev RType := Σ k : ℕ, Quotient (rSetoid k)

private def mkRType {k : ℕ} (G : SimpleGraph (Fin k)) (r : Fin k) : RType :=
  ⟨k, Quotient.mk (rSetoid k) (G, r)⟩

private lemma mkRType_eq_iff {m n : ℕ} {G : SimpleGraph (Fin m)} {a : Fin m}
    {H : SimpleGraph (Fin n)} {b : Fin n} :
    mkRType G a = mkRType H b ↔ rIso G a H b := by
  constructor
  · intro h
    have hcard : m = n := congrArg Sigma.fst h
    subst hcard
    exact Quotient.exact (eq_of_heq (Sigma.ext_iff.mp h).2)
  · intro h
    obtain ⟨φ, hφ⟩ := h
    have hcard : m = n := by simpa using Fintype.card_congr φ.toEquiv
    subst hcard
    exact congrArg (Sigma.mk m) (Quotient.sound ⟨φ, hφ⟩)

private def toRType {α : Type*} [Fintype α] (G : SimpleGraph α) (r : α) : RType :=
  let e := Fintype.equivFin α
  mkRType (G.map e) (e r)

private lemma toRType_eq_iff {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {a : α} {H : SimpleGraph β} {b : β} :
    toRType G a = toRType H b ↔ rIso G a H b := by
  let eα := Fintype.equivFin α; let eβ := Fintype.equivFin β
  have h1 : rIso G a (G.map eα) (eα a) := ⟨Iso.map eα G, rfl⟩
  have h2 : rIso H b (H.map eβ) (eβ b) := ⟨Iso.map eβ H, rfl⟩
  rw [toRType, toRType, mkRType_eq_iff]
  exact ⟨fun h => rIso_trans h1 (rIso_trans h (rIso_symm h2)),
    fun h => rIso_trans (rIso_symm h1) (rIso_trans h h2)⟩

private lemma toRType_fst {α : Type*} [Fintype α] (G : SimpleGraph α) (r : α) :
    (toRType G r).1 = Fintype.card α := rfl

private lemma toRType_fintype_eq {α : Type*} {i1 i2 : Fintype α} (G : SimpleGraph α) (r : α) :
    @toRType α i1 G r = @toRType α i2 G r := by
  rw [Subsingleton.elim i1 i2]

private lemma rIso_induce_of_iso {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) (S : Set α) {a : α} (ha : a ∈ S) :
    rIso (G.induce S) ⟨a, ha⟩ (H.induce (φ '' S)) ⟨φ a, ⟨a, ha, rfl⟩⟩ := by
  refine ⟨⟨Equiv.Set.image φ S φ.injective, fun {x y} => ?_⟩, rfl⟩
  exact φ.map_rel_iff

/- ### Section 2: `sideSet` decomposition of a finite tree -/

private def sideSet {V : Type*} [Fintype V] (T : SimpleGraph V) (u v : V) : Finset V :=
  univ.filter fun x => T.dist v x < T.dist u x

private lemma mem_sideSet {V : Type*} [Fintype V] {T : SimpleGraph V} {u v x : V} :
    x ∈ sideSet T u v ↔ T.dist v x < T.dist u x := by
  simp [sideSet]

private lemma dist_dichotomy {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) (x : V) :
    T.dist u x = T.dist v x + 1 ∨ T.dist v x = T.dist u x + 1 := by
  simpa [dist_comm] using hT.dist_eq_dist_add_one_of_adj x hadj

private lemma mem_sideSet_iff {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) (x : V) :
    x ∈ sideSet T u v ↔ T.dist u x = T.dist v x + 1 := by
  simp only [sideSet, mem_filter, mem_univ, true_and]
  rcases dist_dichotomy hT hadj x with h | h <;> omega

private lemma sideSet_disjoint {V : Type*} [Fintype V] (T : SimpleGraph V) (u v : V) :
    Disjoint (sideSet T u v) (sideSet T v u) :=
  disjoint_left.mpr fun x h1 h2 => by
    simp only [sideSet, mem_filter, mem_univ, true_and] at h1 h2; omega

private lemma sideSet_union {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) : sideSet T u v ∪ sideSet T v u = univ := by
  ext x; simp only [mem_union, mem_univ, iff_true, sideSet, mem_filter, true_and]
  rcases dist_dichotomy hT hadj x with h | h <;> omega

private lemma sideSet_card_add {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) :
    (sideSet T u v).card + (sideSet T v u).card = Fintype.card V := by
  rw [← card_union_of_disjoint (sideSet_disjoint T u v), sideSet_union hT hadj, card_univ]

private lemma self_mem_sideSet {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) : v ∈ sideSet T u v := by
  rw [mem_sideSet_iff hT hadj, dist_self, dist_eq_one_iff_adj.mpr hadj]

private lemma other_notMem_sideSet {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) : u ∉ sideSet T u v := by
  rw [mem_sideSet_iff hT hadj, dist_self, dist_eq_one_iff_adj.mpr hadj.symm]; omega

private lemma end_mem_sideSet_of_cons {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {a b c : V} (hab : T.Adj a b) {q : T.Walk b c} (hp : (Walk.cons hab q).IsPath) :
    c ∈ sideSet T a b := by
  have hd1 : T.dist a c = q.length + 1 := by
    have := path_len_eq_dist hT hp; simpa using this.symm
  have hd2 : T.dist b c ≤ q.length := dist_le q
  simp only [sideSet, mem_filter, mem_univ, true_and]; omega

private lemma walk_in_sideSet {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v a : V} (hadj : T.Adj u v) (ha : a ∈ sideSet T u v)
    (p : T.Walk v a) (hp : p.IsPath) : ∀ z ∈ p.support, z ∈ sideSet T u v := by
  have hplen : p.length = T.dist v a := path_len_eq_dist hT hp
  have hu_not : u ∉ p.support := fun hu => by
    obtain ⟨p1, p2, _, _, hcat⟩ := hp.mem_support_iff_exists_append.mp hu
    have h1 : T.dist u a ≤ p2.length := dist_le p2
    have h2 : 1 ≤ p1.length := by
      by_contra h0
      exact hadj.ne (Walk.eq_of_length_eq_zero (by omega : p1.length = 0)).symm
    have hlen : p.length = p1.length + p2.length := by rw [hcat, Walk.length_append]
    have ha' := (mem_sideSet_iff hT hadj a).mp ha
    omega
  intro z hz
  obtain ⟨p1, p2, hp1, _, hcat⟩ := hp.mem_support_iff_exists_append.mp hz
  have hu1 : u ∉ p1.support := fun hu => hu_not (by rw [hcat, Walk.support_append]; exact List.mem_append_left _ hu)
  have hq : (Walk.cons hadj p1).IsPath := hp1.cons hu1
  have hd_vz : T.dist v z = p1.length := (path_len_eq_dist hT hp1).symm
  have hd_uz : T.dist u z = p1.length + 1 := by
    have := path_len_eq_dist hT hq; simpa using this.symm
  rw [mem_sideSet_iff hT hadj, hd_uz, hd_vz]

private lemma no_cross_edge {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v a b : V} (hadj : T.Adj u v) (ha : a ∈ sideSet T u v) (hb : b ∈ sideSet T v u)
    (hab : T.Adj a b) : a = v ∧ b = u := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath v a
  obtain ⟨q, hq⟩ := hT.connected.exists_isPath b u
  have hp_in := walk_in_sideSet hT hadj ha p hp
  have hq_in : ∀ z ∈ q.support, z ∈ sideSet T v u := fun z hz =>
    walk_in_sideSet hT hadj.symm hb q.reverse hq.reverse z (by simpa using hz)
  have hpath : (p.append (Walk.cons hab q)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons]
    refine List.nodup_append.mpr ⟨hp.support_nodup, hq.support_nodup, fun x hxp y hyq hxy => ?_⟩
    subst hxy
    exact Finset.disjoint_left.mp (sideSet_disjoint T u v) (hp_in x hxp) (hq_in x hyq)
  have heq : p.append (Walk.cons hab q) = Walk.cons hadj.symm .nil :=
    path_eq hT hpath ((Walk.IsPath.nil).cons (by simp [hadj.ne']))
  have hlen := congrArg Walk.length heq
  simp only [Walk.length_append, Walk.length_cons, Walk.length_nil] at hlen
  exact ⟨(Walk.eq_of_length_eq_zero (by omega : p.length = 0)).symm,
    Walk.eq_of_length_eq_zero (by omega : q.length = 0)⟩

private lemma walk_mem_sideSet_of_avoid {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) {a b : V} (p : T.Walk a b)
    (ha : a ∈ sideSet T u v) (hu : u ∉ p.support) : b ∈ sideSet T u v := by
  induction p with
  | nil => exact ha
  | @cons x y z hxy q ih =>
    have hy : y ∈ sideSet T u v := by
      by_contra hnot
      have hyu := (mem_union.mp (sideSet_union hT hadj ▸ mem_univ y)).resolve_left hnot
      exact hu (List.mem_cons_of_mem _ ((no_cross_edge hT hadj ha hyu hxy).2 ▸ q.start_mem_support))
    exact ih hy (fun h => hu (List.mem_cons_of_mem _ h))

private lemma sideSet_isTree {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) : (T.induce (sideSet T u v : Set V)).IsTree := by
  have : Nonempty ↑(sideSet T u v : Set V) := ⟨⟨v, self_mem_sideSet hT hadj⟩⟩
  refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩, hT.isAcyclic.induce _⟩
  have hreach : ∀ x (hx : x ∈ sideSet T u v),
      (T.induce (sideSet T u v : Set V)).Reachable ⟨v, self_mem_sideSet hT hadj⟩ ⟨x, hx⟩ := fun x hx => by
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath v x
    exact ⟨p.induce (sideSet T u v : Set V) (walk_in_sideSet hT hadj hx p hp)⟩
  exact (hreach a ha).symm.trans (hreach b hb)

private lemma sideSet_disjoint_of_ne {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {c w1 w2 : V} (h1 : T.Adj c w1) (h2 : T.Adj c w2) (hne : w1 ≠ w2) :
    Disjoint (sideSet T c w1) (sideSet T c w2) :=
  disjoint_left.mpr fun x hx1 hx2 => by
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath c x
    have hmem : ∀ {w : V} (hcw : T.Adj c w), x ∈ sideSet T c w → w ∈ p.support := fun {w} hcw hxw => by
      obtain ⟨q, hq⟩ := hT.connected.exists_isPath w x
      have hc_not : c ∉ q.support := fun hc =>
        other_notMem_sideSet hT hcw (walk_in_sideSet hT hcw hxw q hq c hc)
      rw [← path_eq hT (Walk.IsPath.cons (h := hcw) hq hc_not) hp]
      exact List.mem_cons_of_mem _ q.start_mem_support
    exact hne ((hT.isAcyclic.eq_snd_of_adj_start hp h1 (hmem h1 hx1)).trans
      (hT.isAcyclic.eq_snd_of_adj_start hp h2 (hmem h2 hx2)).symm)

private lemma sideSet_biUnion {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (c : V) :
    insert c ((T.neighborFinset c).biUnion (sideSet T c)) = univ := by
  ext x; simp only [mem_insert, mem_biUnion, SimpleGraph.mem_neighborFinset, mem_univ, iff_true]
  by_cases hxc : x = c
  · exact Or.inl hxc
  · right
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath c x
    cases p with
    | nil => exact absurd rfl hxc
    | @cons _ w _ hcw q => exact ⟨w, hcw, end_mem_sideSet_of_cons hT hcw hp⟩

private lemma sum_sideSet_cards {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (c : V) :
    1 + ∑ w ∈ T.neighborFinset c, (sideSet T c w).card = Fintype.card V := by
  have hpw : Set.PairwiseDisjoint (T.neighborFinset c : Set V) (sideSet T c) := fun w1 hw1 w2 hw2 hne =>
    sideSet_disjoint_of_ne hT (mem_nb hw1) (mem_nb hw2) hne
  have hc_not : c ∉ (T.neighborFinset c).biUnion (sideSet T c) := fun h => by
    obtain ⟨w, hw, hcw⟩ := mem_biUnion.mp h
    exact other_notMem_sideSet hT (mem_nb hw) hcw
  have h1 := congrArg Finset.card (sideSet_biUnion hT c)
  rw [card_insert_of_notMem hc_not, card_biUnion hpw, card_univ] at h1
  omega

private lemma sideSet_map_iso {V W : Type*} [Fintype V] [Fintype W] {T : SimpleGraph V} {T' : SimpleGraph W}
    (φ : T ≃g T') (u v : V) : (sideSet T u v).map φ.toEquiv.toEmbedding = sideSet T' (φ u) (φ v) := by
  ext y
  simp only [mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, sideSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa [iso_dist_eq φ] using hx
  · intro hy; refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    have h1 : T.dist v (φ.symm y) = T'.dist (φ v) y := by rw [← iso_dist_eq φ, φ.apply_symm_apply]
    have h2 : T.dist u (φ.symm y) = T'.dist (φ u) y := by rw [← iso_dist_eq φ, φ.apply_symm_apply]
    omega

/- ### Section 3: Branches multiset and reconstruction from branches / bicenter halves -/

private def branches {V : Type*} [Fintype V] (T : SimpleGraph V) (c : V) : Multiset RType :=
  (T.neighborFinset c).val.map fun w =>
    if _h : T.Adj c w then
      if hm : w ∈ sideSet T c w then toRType (T.induce (sideSet T c w : Set V)) ⟨w, hm⟩
      else toRType (⊥ : SimpleGraph (Fin 1)) 0
    else toRType (⊥ : SimpleGraph (Fin 1)) 0

private lemma branches_eq_map {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (c : V) :
    branches T c = (T.neighborFinset c).attach.val.map fun ⟨w, hw⟩ =>
      toRType (T.induce (sideSet T c w : Set V)) ⟨w, self_mem_sideSet hT (mem_nb hw)⟩ := by
  rw [branches]
  have hv : (T.neighborFinset c).val = (T.neighborFinset c).attach.val.map Subtype.val := by
    have := Finset.attach_map_val (s := T.neighborFinset c)
    exact (congrArg Finset.val this).symm
  conv_lhs => rw [hv]
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun ⟨w, hw⟩ _ => ?_
  have hadj := mem_nb hw
  simp [Function.comp, hadj, self_mem_sideSet hT hadj]

private lemma branches_congr_iso {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W} (hT : T.IsTree) (φ : T ≃g T') (c : V) :
    branches T c = branches T' (φ c) := by
  have hT' : T'.IsTree := φ.isTree_iff.mp hT
  rw [branches, branches]
  have hnb : (T'.neighborFinset (φ c)).val = (T.neighborFinset c).val.map φ := by
    have : T'.neighborFinset (φ c) = (T.neighborFinset c).map φ.toEquiv.toEmbedding := by
      ext y; simp only [SimpleGraph.mem_neighborFinset, mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      exact ⟨fun h => ⟨φ.symm y, by simpa using φ.symm.map_rel_iff.mpr h, φ.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ => hxy ▸ φ.map_rel_iff.mpr hx⟩
    rw [this]; rfl
  rw [hnb, Multiset.map_map]
  refine Multiset.map_congr rfl fun w hw => ?_
  have hadj : T.Adj c w := mem_nb hw
  have hadj' : T'.Adj (φ c) (φ w) := φ.map_rel_iff.mpr hadj
  simp only [Function.comp_apply, dif_pos hadj, dif_pos hadj',
    dif_pos (self_mem_sideSet hT hadj), dif_pos (self_mem_sideSet hT' hadj')]
  rw [toRType_eq_iff]
  have hset : (sideSet T' (φ c) (φ w) : Set W) = φ '' (sideSet T c w : Set V) := by
    rw [← sideSet_map_iso φ c w, Finset.coe_map]; rfl
  obtain ⟨ψ, hψ⟩ := rIso_induce_of_iso φ (sideSet T c w : Set V) (self_mem_sideSet hT hadj)
  refine ⟨ψ.trans ⟨Equiv.setCongr hset.symm, fun {_ _} => Iff.rfl⟩, ?_⟩
  apply Subtype.ext; change (ψ _).1 = φ w; exact congrArg Subtype.val hψ

private lemma iso_of_branches_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    {c : V} {d : W} (hbr : branches G c = branches H d) : rIso G c H d := by
  rw [branches_eq_map hG, branches_eq_map hH] at hbr
  have hbij : ∃ e : {w // w ∈ G.neighborFinset c} ≃ {w // w ∈ H.neighborFinset d},
      ∀ w, rIso (G.induce (sideSet G c w.1 : Set V)) ⟨w.1, self_mem_sideSet hG (mem_nb w.2)⟩
        (H.induce (sideSet H d (e w).1 : Set W)) ⟨(e w).1, self_mem_sideSet hH (mem_nb (e w).2)⟩ := by
    let fG : {w // w ∈ G.neighborFinset c} → RType := fun w =>
      toRType (G.induce (sideSet G c w.1 : Set V)) ⟨w.1, self_mem_sideSet hG (mem_nb w.2)⟩
    let fH : {w // w ∈ H.neighborFinset d} → RType := fun w =>
      toRType (H.induce (sideSet H d w.1 : Set W)) ⟨w.1, self_mem_sideSet hH (mem_nb w.2)⟩
    have hcnt : ∀ t : RType, Fintype.card {w // fG w = t} = Fintype.card {w // fH w = t} := fun t => by
      have h1 := congrArg (Multiset.count t) hbr
      simp only [Multiset.count_map] at h1
      have hcG : Fintype.card {w : {x // x ∈ G.neighborFinset c} // fG w = t} =
          Multiset.card (Multiset.filter (fun w => t = fG w) (G.neighborFinset c).attach.val) := by
        rw [Fintype.card_subtype]
        change (univ.filter fun w : {x // x ∈ G.neighborFinset c} => fG w = t).card =
          ((G.neighborFinset c).attach.filter fun w => t = fG w).card
        congr 1; ext w; simp [eq_comm]
      have hcH : Fintype.card {w : {x // x ∈ H.neighborFinset d} // fH w = t} =
          Multiset.card (Multiset.filter (fun w => t = fH w) (H.neighborFinset d).attach.val) := by
        rw [Fintype.card_subtype]
        change (univ.filter fun w : {x // x ∈ H.neighborFinset d} => fH w = t).card =
          ((H.neighborFinset d).attach.filter fun w => t = fH w).card
        congr 1; ext w; simp [eq_comm]
      rw [hcG, hcH]; exact h1
    let fiberEquiv : ∀ t : RType, {w // fG w = t} ≃ {w // fH w = t} := fun t =>
      Fintype.equivOfCardEq (hcnt t)
    refine ⟨(Equiv.sigmaFiberEquiv fG).symm.trans ((Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaFiberEquiv fH)),
      fun w => ?_⟩
    rw [← toRType_eq_iff]
    change fG w = fH ((Equiv.sigmaFiberEquiv fH) ((Equiv.sigmaCongrRight fiberEquiv) ((Equiv.sigmaFiberEquiv fG).symm w)))
    exact ((fiberEquiv (fG w)) ⟨w, rfl⟩).2.symm
  obtain ⟨e, he⟩ := hbij
  let ψ : ∀ w : {x // x ∈ G.neighborFinset c},
      G.induce (sideSet G c w.1 : Set V) ≃g H.induce (sideSet H d (e w).1 : Set W) :=
    fun w => (he w).choose
  have hψr : ∀ w, (ψ w) ⟨w.1, self_mem_sideSet hG (mem_nb w.2)⟩ =
      ⟨(e w).1, self_mem_sideSet hH (mem_nb (e w).2)⟩ := fun w => (he w).choose_spec
  have hpartG : ∀ x : V, x = c ∨ ∃! w : {w // w ∈ G.neighborFinset c}, x ∈ sideSet G c w.1 := fun x => by
    by_cases hxc : x = c
    · exact Or.inl hxc
    · right
      have hx := sideSet_biUnion hG c ▸ mem_univ x
      rcases mem_insert.mp hx with rfl | hx'
      · exact absurd rfl hxc
      · obtain ⟨w, hw, hxw⟩ := mem_biUnion.mp hx'
        refine ⟨⟨w, hw⟩, hxw, fun ⟨w', hw'⟩ hxw' => Subtype.ext ?_⟩
        by_contra hne
        exact disjoint_left.mp (sideSet_disjoint_of_ne hG (mem_nb hw') (mem_nb hw) hne) hxw' hxw
  have hpartH : ∀ y : W, y = d ∨ ∃! w : {w // w ∈ H.neighborFinset d}, y ∈ sideSet H d w.1 := fun y => by
    by_cases hyd : y = d
    · exact Or.inl hyd
    · right
      have hy := sideSet_biUnion hH d ▸ mem_univ y
      rcases mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hyd
      · obtain ⟨w, hw, hyw⟩ := mem_biUnion.mp hy'
        refine ⟨⟨w, hw⟩, hyw, fun ⟨w', hw'⟩ hyw' => Subtype.ext ?_⟩
        by_contra hne
        exact disjoint_left.mp (sideSet_disjoint_of_ne hH (mem_nb hw') (mem_nb hw) hne) hyw' hyw
  let f : V → W := fun x =>
    if hx : x = c then d
    else let w := ((hpartG x).resolve_left hx).choose
      ((ψ w) ⟨x, ((hpartG x).resolve_left hx).choose_spec.1⟩).1
  let g : W → V := fun y =>
    if hy : y = d then c
    else let w := ((hpartH y).resolve_left hy).choose
      ((ψ (e.symm w)).symm ⟨y, by
        have h1 : y ∈ sideSet H d w.1 := ((hpartH y).resolve_left hy).choose_spec.1
        rw [← e.apply_symm_apply w] at h1; exact h1⟩).1
  have hf_branch : ∀ (w : {w // w ∈ G.neighborFinset c}) (x : V) (hx : x ∈ sideSet G c w.1),
      f x = ((ψ w) ⟨x, hx⟩).1 := fun w x hx => by
    have hxc : x ≠ c := fun h => other_notMem_sideSet hG (mem_nb w.2) (h ▸ hx)
    simp only [f, hxc, ↓reduceDIte]
    have hw_eq : ((hpartG x).resolve_left hxc).choose = w :=
      (((hpartG x).resolve_left hxc).choose_spec.2 w hx).symm
    have heq : ∀ (w1 w2 : {w // w ∈ G.neighborFinset c}) (h1 : x ∈ sideSet G c w1.1) (h2 : x ∈ sideSet G c w2.1),
        w1 = w2 → ((ψ w1) ⟨x, h1⟩).1 = ((ψ w2) ⟨x, h2⟩).1 := fun _ _ _ _ h => by cases h; rfl
    exact heq _ w _ hx hw_eq
  have hg_branch : ∀ (w : {w // w ∈ H.neighborFinset d}) (y : W) (hy : y ∈ sideSet H d w.1),
      g y = ((ψ (e.symm w)).symm ⟨y, by rw [e.apply_symm_apply]; exact hy⟩).1 := fun w y hy => by
    have hyd : y ≠ d := fun h => other_notMem_sideSet hH (mem_nb w.2) (h ▸ hy)
    simp only [g, hyd, ↓reduceDIte]
    have hw_eq : ((hpartH y).resolve_left hyd).choose = w :=
      (((hpartH y).resolve_left hyd).choose_spec.2 w hy).symm
    have heq : ∀ (w1 w2 : {w // w ∈ H.neighborFinset d})
        (h1 : y ∈ sideSet H d (e (e.symm w1)).1) (h2 : y ∈ sideSet H d (e (e.symm w2)).1),
        w1 = w2 → ((ψ (e.symm w1)).symm ⟨y, h1⟩).1 = ((ψ (e.symm w2)).symm ⟨y, h2⟩).1 := fun _ _ _ _ h => by cases h; rfl
    exact heq _ w _ _ hw_eq
  have hfg : Function.LeftInverse g f := fun x => by
    rcases hpartG x with rfl | ⟨w, hxw, _⟩
    · simp [f, g]
    · rw [hf_branch w x hxw, hg_branch (e w) _ ((ψ w) ⟨x, hxw⟩).2]
      generalize_proofs hp1
      revert hp1; generalize hw' : e.symm (e w) = w'
      rw [e.symm_apply_apply] at hw'; subst hw'; intro _; simp
  have hgf : Function.RightInverse g f := fun y => by
    rcases hpartH y with rfl | ⟨w, hyw, _⟩
    · simp [f, g]
    · rw [hg_branch w y hyw]
      have hxmem := ((ψ (e.symm w)).symm ⟨y, by rw [e.apply_symm_apply]; exact hyw⟩).2
      rw [hf_branch (e.symm w) _ hxmem]
      simp
  have hadj_iff : ∀ a b : V, H.Adj (f a) (f b) ↔ G.Adj a b := fun a b => by
    rcases hpartG a with ha | ⟨wa, hwa, _⟩ <;> rcases hpartG b with hb | ⟨wb, hwb, _⟩
    · subst ha; subst hb; simp [f]
    · rw [ha, show f c = d by simp [f], hf_branch wb b hwb]
      have hbc : G.Adj c b ↔ b = wb.1 :=
        ⟨fun h => (no_cross_edge hG (mem_nb wb.2) hwb
          (self_mem_sideSet hG (mem_nb wb.2).symm) h.symm).1,
         fun h => h ▸ mem_nb wb.2⟩
      have hfd : H.Adj d ((ψ wb) ⟨b, hwb⟩).1 ↔ ((ψ wb) ⟨b, hwb⟩).1 = (e wb).1 :=
        ⟨fun h => (no_cross_edge hH (mem_nb (e wb).2) ((ψ wb) ⟨b, hwb⟩).2
          (self_mem_sideSet hH (mem_nb (e wb).2).symm) h.symm).1,
         fun h => h.symm ▸ mem_nb (e wb).2⟩
      rw [hbc, hfd]
      constructor
      · intro h; exact congrArg Subtype.val ((ψ wb).injective (Subtype.ext h |>.trans (hψr wb).symm))
      · rintro rfl; exact congrArg Subtype.val (hψr wb)
    · rw [hb, show f c = d by simp [f], hf_branch wa a hwa, G.adj_comm, H.adj_comm]
      have hac : G.Adj c a ↔ a = wa.1 :=
        ⟨fun h => (no_cross_edge hG (mem_nb wa.2) hwa
          (self_mem_sideSet hG (mem_nb wa.2).symm) h.symm).1,
         fun h => h ▸ mem_nb wa.2⟩
      have hfd : H.Adj d ((ψ wa) ⟨a, hwa⟩).1 ↔ ((ψ wa) ⟨a, hwa⟩).1 = (e wa).1 :=
        ⟨fun h => (no_cross_edge hH (mem_nb (e wa).2) ((ψ wa) ⟨a, hwa⟩).2
          (self_mem_sideSet hH (mem_nb (e wa).2).symm) h.symm).1,
         fun h => h.symm ▸ mem_nb (e wa).2⟩
      rw [hac, hfd]
      constructor
      · intro h; exact congrArg Subtype.val ((ψ wa).injective (Subtype.ext h |>.trans (hψr wa).symm))
      · rintro rfl; exact congrArg Subtype.val (hψr wa)
    · rw [hf_branch wa a hwa, hf_branch wb b hwb]
      by_cases hweq : wa = wb
      · subst hweq; exact (ψ wa).map_rel_iff
      · have hneH : e wa ≠ e wb := fun h => hweq (e.injective h)
        have hnoG : ¬ G.Adj a b := fun hab => by
          have hbu : b ∈ sideSet G wa.1 c := by
            have := sideSet_union hG (mem_nb wa.2) ▸ mem_univ b
            exact (mem_union.mp this).resolve_left fun h =>
              disjoint_left.mp (sideSet_disjoint_of_ne hG (mem_nb wa.2) (mem_nb wb.2) (fun heq => hweq (Subtype.ext heq))) h hwb
          have hbc := (no_cross_edge hG (mem_nb wa.2) hwa hbu hab).2
          exact other_notMem_sideSet hG (mem_nb wb.2) (hbc ▸ hwb)
        have hnoH : ¬ H.Adj ((ψ wa) ⟨a, hwa⟩).1 ((ψ wb) ⟨b, hwb⟩).1 := fun hab => by
          have hbu : ((ψ wb) ⟨b, hwb⟩).1 ∈ sideSet H (e wa).1 d := by
            have := sideSet_union hH (mem_nb (e wa).2) ▸ mem_univ ((ψ wb) ⟨b, hwb⟩).1
            exact (mem_union.mp this).resolve_left fun h =>
              disjoint_left.mp (sideSet_disjoint_of_ne hH (mem_nb (e wa).2) (mem_nb (e wb).2) (fun heq => hneH (Subtype.ext heq))) h ((ψ wb) ⟨b, hwb⟩).2
          have hbd := (no_cross_edge hH (mem_nb (e wa).2) ((ψ wa) ⟨a, hwa⟩).2 hbu hab).2
          have hmem : ((ψ wb) ⟨b, hwb⟩).1 ∈ sideSet H d (e wb).1 := ((ψ wb) ⟨b, hwb⟩).2
          rw [hbd] at hmem
          exact other_notMem_sideSet hH (mem_nb (e wb).2) hmem
        exact iff_of_false hnoH hnoG
  exact ⟨⟨⟨f, g, hfg, hgf⟩, fun {a b} => hadj_iff a b⟩, by simp [f]⟩

private lemma iso_of_bicenter_sides {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    {c1 c2 : V} (hc : G.Adj c1 c2) {d1 d2 : W} (hd : H.Adj d1 d2)
    (h1 : toRType (G.induce (sideSet G c2 c1 : Set V)) ⟨c1, self_mem_sideSet hG hc.symm⟩ =
          toRType (H.induce (sideSet H d2 d1 : Set W)) ⟨d1, self_mem_sideSet hH hd.symm⟩)
    (h2 : toRType (G.induce (sideSet G c1 c2 : Set V)) ⟨c2, self_mem_sideSet hG hc⟩ =
          toRType (H.induce (sideSet H d1 d2 : Set W)) ⟨d2, self_mem_sideSet hH hd⟩) :
    Nonempty (G ≃g H) := by
  obtain ⟨φ1, hφ1⟩ := toRType_eq_iff.mp h1
  obtain ⟨φ2, hφ2⟩ := toRType_eq_iff.mp h2
  let f : V → W := fun x =>
    if hx : x ∈ sideSet G c2 c1 then (φ1 ⟨x, hx⟩).1
    else (φ2 ⟨x, (mem_union.mp (sideSet_union hG hc ▸ mem_univ x)).resolve_right hx⟩).1
  let g : W → V := fun y =>
    if hy : y ∈ sideSet H d2 d1 then (φ1.symm ⟨y, hy⟩).1
    else (φ2.symm ⟨y, (mem_union.mp (sideSet_union hH hd ▸ mem_univ y)).resolve_right hy⟩).1
  have hf1 : ∀ x (hx : x ∈ sideSet G c2 c1), f x = (φ1 ⟨x, hx⟩).1 := fun x hx => by simp [f, hx]
  have hf2 : ∀ x (hx : x ∈ sideSet G c1 c2), f x = (φ2 ⟨x, hx⟩).1 := fun x hx => by
    have hnot : x ∉ sideSet G c2 c1 := disjoint_left.mp (sideSet_disjoint G c1 c2) hx
    simp [f, hnot]
  have hg1 : ∀ y (hy : y ∈ sideSet H d2 d1), g y = (φ1.symm ⟨y, hy⟩).1 := fun y hy => by simp [g, hy]
  have hg2 : ∀ y (hy : y ∈ sideSet H d1 d2), g y = (φ2.symm ⟨y, hy⟩).1 := fun y hy => by
    have hnot : y ∉ sideSet H d2 d1 := disjoint_left.mp (sideSet_disjoint H d1 d2) hy
    simp [g, hnot]
  refine ⟨⟨⟨f, g, fun x => ?_, fun y => ?_⟩, fun {a b} => ?_⟩⟩
  · by_cases hx : x ∈ sideSet G c2 c1
    · rw [hf1 x hx, hg1 _ (φ1 ⟨x, hx⟩).2]; simp
    · have hx2 := (mem_union.mp (sideSet_union hG hc ▸ mem_univ x)).resolve_right hx
      rw [hf2 x hx2, hg2 _ (φ2 ⟨x, hx2⟩).2]; simp
  · by_cases hy : y ∈ sideSet H d2 d1
    · rw [hg1 y hy, hf1 _ (φ1.symm ⟨y, hy⟩).2]; simp
    · have hy2 := (mem_union.mp (sideSet_union hH hd ▸ mem_univ y)).resolve_right hy
      rw [hg2 y hy2, hf2 _ (φ2.symm ⟨y, hy2⟩).2]; simp
  · change H.Adj (f a) (f b) ↔ G.Adj a b
    rcases mem_union.mp (sideSet_union hG hc ▸ mem_univ a) with ha2 | ha1 <;>
    rcases mem_union.mp (sideSet_union hG hc ▸ mem_univ b) with hb2 | hb1
    · rw [hf2 a ha2, hf2 b hb2]; exact φ2.map_rel_iff
    · rw [hf2 a ha2, hf1 b hb1]
      constructor
      · intro h
        obtain ⟨hfa, hfb⟩ := no_cross_edge hH hd (φ2 ⟨a, ha2⟩).2 (φ1 ⟨b, hb1⟩).2 h
        have ha' : a = c2 := congrArg Subtype.val (φ2.injective (Subtype.ext hfa |>.trans hφ2.symm))
        have hb' : b = c1 := congrArg Subtype.val (φ1.injective (Subtype.ext hfb |>.trans hφ1.symm))
        rw [ha', hb']; exact hc.symm
      · intro h
        obtain ⟨rfl, rfl⟩ := no_cross_edge hG hc ha2 hb1 h
        rw [congrArg Subtype.val hφ2, congrArg Subtype.val hφ1]; exact hd.symm
    · rw [hf1 a ha1, hf2 b hb2, H.adj_comm, G.adj_comm]
      constructor
      · intro h
        obtain ⟨hfb, hfa⟩ := no_cross_edge hH hd (φ2 ⟨b, hb2⟩).2 (φ1 ⟨a, ha1⟩).2 h
        have ha' : a = c1 := congrArg Subtype.val (φ1.injective (Subtype.ext hfa |>.trans hφ1.symm))
        have hb' : b = c2 := congrArg Subtype.val (φ2.injective (Subtype.ext hfb |>.trans hφ2.symm))
        rw [ha', hb']; exact hc.symm
      · intro h
        obtain ⟨rfl, rfl⟩ := no_cross_edge hG hc hb2 ha1 h
        rw [congrArg Subtype.val hφ2, congrArg Subtype.val hφ1]; exact hd.symm
    · rw [hf1 a ha1, hf1 b hb1]; exact φ1.map_rel_iff

/- ### Section 4: Tree recognition, degrees, paths, and centroid -/

private lemma card_edgeFinset_deck {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∑ v : V, (G.induce {v}ᶜ).edgeFinset.card = (Fintype.card V - 2) * G.edgeFinset.card := by
  have h1 : ∀ v : V, (G.induce {v}ᶜ).edgeFinset.card =
      (G.edgeFinset.filter fun e => v ∉ e).card := fun v => by
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_filter, mem_edgeFinset]
        exact ⟨he, fun hv => by
          rcases Sym2.mem_iff.mp hv with h | h
          · exact a.2 h.symm
          · exact b.2 h.symm⟩
    · intro e1 _ e2 _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      rw [mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ≠ v := fun h => he.2 (by rw [Sym2.mem_iff]; exact Or.inl h.symm)
        have hb : b ≠ v := fun h => he.2 (by rw [Sym2.mem_iff]; exact Or.inr h.symm)
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), by rw [mem_edgeFinset]; exact he.1, rfl⟩
  simp_rw [h1, card_filter]
  rw [sum_comm]
  have h2 : ∀ e ∈ G.edgeFinset, (∑ v : V, if v ∉ e then 1 else 0) = Fintype.card V - 2 := fun e he => by
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := SimpleGraph.Adj.ne he
      rw [← card_filter]
      have hfeq : (univ.filter fun v : V => v ∉ s(a, b)) = (univ.erase a).erase b := by
        ext v; simp [Sym2.mem_iff, not_or, and_comm]
      rw [hfeq, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ]; omega
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

private lemma edge_card_eq_of_deck {V W : Type*} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : V ≃ W) (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) :
    G.edgeFinset.card = H.edgeFinset.card := by
  have hW : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  have hG := card_edgeFinset_deck G
  have hH := card_edgeFinset_deck H
  have hsum : ∑ v : V, (G.induce {v}ᶜ).edgeFinset.card = ∑ w : W, (H.induce {w}ᶜ).edgeFinset.card := by
    rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun v _ => ?_
    obtain ⟨φ⟩ := cards v
    simp only [edgeFinset_card]
    exact Fintype.card_congr φ.mapEdgeSet
  rw [hG, hH, ← hW] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card V - 2) hsum

private lemma card_edgeFinset_del_add_degree {α : Type*} [Fintype α] (K : SimpleGraph α) (x : α) :
    (K.induce {x}ᶜ).edgeFinset.card + K.degree x = K.edgeFinset.card := by
  have h1 : (K.induce {x}ᶜ).edgeFinset.card = (K.edgeFinset.filter fun e => x ∉ e).card := by
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he; rw [mem_edgeFinset] at he
      induction e using Sym2.ind with | _ a b =>
        rw [mem_filter, mem_edgeFinset]
        exact ⟨he, fun hx => by rcases Sym2.mem_iff.mp hx with h | h; exact a.2 h.symm; exact b.2 h.symm⟩
    · intro _ _ _ _ h; exact Sym2.map.injective Subtype.val_injective h
    · intro e he; rw [mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with | _ a b =>
        have ha : a ≠ x := fun h => he.2 (by rw [Sym2.mem_iff]; exact Or.inl h.symm)
        have hb : b ≠ x := fun h => he.2 (by rw [Sym2.mem_iff]; exact Or.inr h.symm)
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), by rw [mem_edgeFinset]; exact he.1, rfl⟩
  have h2 : K.degree x = (K.edgeFinset.filter fun e => x ∈ e).card := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => s(x, y)) ?_ ?_ ?_
    · intro y hy; rw [mem_filter, mem_edgeFinset]; exact ⟨mem_nb hy, by simp⟩
    · intro y1 _ y2 _ h; rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, h2⟩; rfl; rw [← h1, h2]
    · intro e he; rw [mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with | _ a b =>
        rcases Sym2.mem_iff.mp he.2 with rfl | rfl
        · exact ⟨b, nb_mem he.1, rfl⟩
        · exact ⟨a, nb_mem he.1.symm, Sym2.eq_swap⟩
  rw [h1, h2, add_comm, card_filter_add_card_filter_not]

private lemma degree_eq_of_deck {V W : Type*} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : V ≃ W) (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) (v : V) :
    G.degree v = H.degree (σ v) := by
  have heq := edge_card_eq_of_deck hV σ cards
  obtain ⟨φ⟩ := cards v
  have hc : (G.induce {v}ᶜ).edgeFinset.card = (H.induce {σ v}ᶜ).edgeFinset.card := by
    simp only [edgeFinset_card]; exact Fintype.card_congr φ.mapEdgeSet
  have h1 := card_edgeFinset_del_add_degree G v
  have h2 := card_edgeFinset_del_add_degree H (σ v)
  omega

private lemma isTree_of_deck {V W : Type*} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (σ : V ≃ W) (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) :
    H.IsTree := by
  have hW : Fintype.card W = Fintype.card V := (Fintype.card_congr σ).symm
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hHconn : H.Connected := by
    obtain ⟨u1, u2, hu12, hdu1, hdu2⟩ := hG.exists_ne_and_degree_eq_one
    obtain ⟨φ1⟩ := cards u1; obtain ⟨φ2⟩ := cards u2
    have hc1 : (H.induce {σ u1}ᶜ).Connected :=
      φ1.connected_iff.mp (hG.connected.induce_compl_singleton_of_degree_eq_one hdu1)
    have hc2 : (H.induce {σ u2}ᶜ).Connected :=
      φ2.connected_iff.mp (hG.connected.induce_compl_singleton_of_degree_eq_one hdu2)
    have : Nonempty W := ⟨σ u1⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨z, hz1, hz2⟩ : ∃ z : W, z ≠ σ u1 ∧ z ≠ σ u2 := by
      obtain ⟨z, hz⟩ := card_pos.mp (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨σ.injective.ne hu12.symm, mem_univ _⟩),
          card_erase_of_mem (mem_univ _), card_univ]; omega :
        0 < ((univ.erase (σ u1)).erase (σ u2)).card)
      exact ⟨z, (mem_erase.mp (mem_erase.mp hz).2).1, (mem_erase.mp hz).1⟩
    have hreach : ∀ a : W, H.Reachable a z := fun a => by
      by_cases ha1 : a = σ u1
      · subst ha1
        have hne : σ u1 ≠ σ u2 := σ.injective.ne hu12
        obtain ⟨p⟩ := hc2 ⟨σ u1, hne⟩ ⟨z, hz2⟩
        exact ⟨p.map (Embedding.induce _).toHom⟩
      · obtain ⟨p⟩ := hc1 ⟨a, ha1⟩ ⟨z, hz1⟩
        exact ⟨p.map (Embedding.induce _).toHom⟩
    exact (hreach x).trans (hreach y).symm
  rw [isTree_iff_connected_and_card]
  refine ⟨hHconn, ?_⟩
  have he := edge_card_eq_of_deck hV σ cards
  have hGe := hG.card_edgeFinset
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, ← he, hGe, hW]

private lemma tree_iso_pathGraph {α : Type*} [Fintype α] {K : SimpleGraph α} (hK : K.IsTree)
    (h2 : 2 ≤ Fintype.card α) (hd2 : ∀ x : α, K.degree x ≤ 2) :
    Nonempty (K ≃g pathGraph (Fintype.card α)) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length K
  have hall : ∀ x : α, x ∈ p.support := fun x => by
    by_contra hnot
    obtain ⟨q, _⟩ := hK.connected.exists_isPath u x
    have hex_aux : ∀ {a b : α} (w : K.Walk a b), a ∈ p.support → b ∉ p.support →
        ∃ y ∈ p.support, ∃ z ∉ p.support, K.Adj y z := fun w => by
      induction w with
      | nil => intro ha hb; exact absurd ha hb
      | @cons a b c hab w' ih =>
        intro ha hc
        by_cases hb : b ∈ p.support
        · exact ih hb hc
        · exact ⟨a, ha, b, hb, hab⟩
    obtain ⟨y, hy, z, hz, hyz⟩ := hex_aux q p.start_mem_support hnot
    by_cases hyu : y = u
    · subst hyu; have := hmax z v (p.cons hyz.symm) (hp.cons hz); simp at this
    · by_cases hyv : y = v
      · subst hyv; have := hmax u z (p.concat hyz) (hp.concat hz hyz); simp at this
      · obtain ⟨p1, p2, hp1, hp2, hcat⟩ := hp.mem_support_iff_exists_append.mp hy
        have h1 : ¬p1.Nil := Walk.not_nil_of_ne (Ne.symm hyu)
        have h2' : ¬p2.Nil := Walk.not_nil_of_ne hyv
        let y1 := p1.penultimate; let y2 := p2.snd
        have ha1 : K.Adj y y1 := (p1.adj_penultimate h1).symm
        have ha2 : K.Adj y y2 := p2.adj_snd h2'
        have hy1p : y1 ∈ p.support := by
          rw [hcat, Walk.support_append]; exact List.mem_append_left _ (p1.getVert_mem_support _)
        have hy2p : y2 ∈ p.support := by
          rw [hcat, Walk.support_append]; exact List.mem_append_right _ (p2.snd_mem_tail_support h2')
        have hy12 : y1 ≠ y2 := fun heq => by
          have hnd := hp.support_nodup
          rw [hcat, Walk.support_append] at hnd
          have hm1 : y1 ∈ p1.support := p1.getVert_mem_support _
          have hm2 : y1 ∈ p2.support.tail := heq ▸ p2.snd_mem_tail_support h2'
          exact (List.nodup_append.mp hnd).2.2 y1 hm1 y1 hm2 rfl
        have hy1z : y1 ≠ z := fun h => hz (h ▸ hy1p)
        have hy2z : y2 ≠ z := fun h => hz (h ▸ hy2p)
        have hsub : ({y1, y2, z} : Finset α) ⊆ K.neighborFinset y := fun t ht => by
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> exact nb_mem (by assumption)
        have hc3 : 3 ≤ K.degree y := by
          rw [← card_neighborFinset_eq_degree]
          refine (by rw [card_insert_of_notMem (by simp [hy12, hy1z]),
            card_insert_of_notMem (by simp [hy2z]), card_singleton] :
            3 ≤ ({y1, y2, z} : Finset α).card).trans (card_le_card hsub)
        have := hd2 y; omega
  have hcard : p.support.length = Fintype.card α := by
    have h1 : p.support.toFinset = univ := by ext x; simp [hall x]
    rw [← Finset.card_univ, ← h1, List.toFinset_card_of_nodup hp.support_nodup]
  have hlen : p.length + 1 = Fintype.card α := by rw [← Walk.length_support]; exact hcard
  let f : Fin (Fintype.card α) → α := fun i => p.getVert i.1
  have hfinj : Function.Injective f := fun i j hij => Fin.ext (by
    dsimp only [f] at hij
    rw [Walk.getVert_eq_support_getElem p (by omega), Walk.getVert_eq_support_getElem p (by omega)] at hij
    exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp hij)
  let e : Fin (Fintype.card α) ≃ α := Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨hfinj, by simp⟩)
  have hpath_le : pathGraph (Fintype.card α) ≤ K.comap e := fun i j hij => by
    rw [pathGraph_adj] at hij
    rcases hij with h | h
    · have h1 : i.1 < p.length := by omega
      have := p.adj_getVert_succ h1
      simpa [e, f, ← h] using this
    · have h1 : j.1 < p.length := by omega
      have := (p.adj_getVert_succ h1).symm
      simpa [e, f, ← h] using this
  have heq : pathGraph (Fintype.card α) = K.comap e := by
    have htree : (K.comap e).IsTree := (Iso.comap e K).symm.isTree_iff.mp hK
    have : Nonempty (Fin (Fintype.card α)) := ⟨⟨0, by omega⟩⟩
    have hpc : (pathGraph (Fintype.card α)).Connected := by
      refine ⟨fun a b => ?_⟩
      have hreach0 : ∀ k : ℕ, (hk : k < Fintype.card α) → (pathGraph (Fintype.card α)).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
        intro k; induction k with
        | zero => intro _; exact Reachable.refl _
        | succ k ih => intro hk; exact (ih (by omega)).trans (Adj.reachable (by rw [pathGraph_adj]; left; rfl))
      exact (hreach0 a.1 a.2).symm.trans (hreach0 b.1 b.2)
    exact (isTree_iff_minimal_connected.mp htree).eq_of_le hpc hpath_le
  exact ⟨(Iso.comap e K).symm.trans ⟨Equiv.refl _, fun {_ _} => by rw [heq]; rfl⟩⟩

private lemma path_of_max_deg_two {V W : Type*} [Fintype V] [Fintype W]
    (hV : 2 ≤ Fintype.card V) (hVW : Fintype.card V = Fintype.card W)
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (hG2 : ∀ v : V, G.degree v ≤ 2) (hH2 : ∀ w : W, H.degree w ≤ 2) :
    Nonempty (G ≃g H) := by
  obtain ⟨φG⟩ := tree_iso_pathGraph hG hV hG2
  obtain ⟨φH⟩ := tree_iso_pathGraph hH (hVW ▸ hV) hH2
  exact ⟨φG.trans ((⟨finCongr hVW, fun {a b} => by simp [pathGraph_adj]⟩ :
    pathGraph (Fintype.card V) ≃g pathGraph (Fintype.card W)).trans φH.symm)⟩

/- ### Section 5: Centroid existence, classification, and deck preservation -/

private def IsCentroid {V : Type*} [Fintype V] (T : SimpleGraph V) (c : V) : Prop :=
  ∀ w ∈ T.neighborFinset c, 2 * (sideSet T c w).card ≤ Fintype.card V

private lemma exists_centroid {V : Type*} [Fintype V] [Nonempty V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ c : V, IsCentroid T c := by
  let wt (v : V) : ℕ := (T.neighborFinset v).sup fun w => (sideSet T v w).card
  obtain ⟨c, _, hc_min⟩ := exists_min_image univ wt univ_nonempty
  refine ⟨c, fun w hw => ?_⟩
  by_contra hgt; push Not at hgt
  have hcw : T.Adj c w := mem_nb hw
  have hlt : wt w < wt c := by
    have hle_wtc : (sideSet T c w).card ≤ wt c := le_sup (f := fun x => (sideSet T c x).card) hw
    refine (Finset.sup_lt_iff (by omega : 0 < wt c)).mpr fun z hz => ?_
    have hwz : T.Adj w z := mem_nb hz
    by_cases hzc : z = c
    · subst hzc; have := sideSet_card_add hT hcw; omega
    · have hsub : sideSet T w z ⊆ (sideSet T c w).erase w := fun x hx => by
        have hxw : x ≠ w := fun h => other_notMem_sideSet hT hwz (h ▸ hx)
        refine mem_erase.mpr ⟨hxw, ?_⟩
        by_contra hnot
        have hx_in : x ∈ sideSet T w c := (mem_union.mp (sideSet_union hT hcw ▸ mem_univ x)).resolve_left hnot
        exact disjoint_left.mp (sideSet_disjoint_of_ne hT hwz hcw.symm hzc) hx hx_in
      have hcard := (card_le_card hsub).trans (by rw [card_erase_of_mem (self_mem_sideSet hT hcw)])
      have hpos : 0 < (sideSet T c w).card := card_pos.mpr ⟨w, self_mem_sideSet hT hcw⟩
      omega
  have := hc_min w (mem_univ w); omega

private lemma centroid_adj_or_eq {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {c1 c2 : V} (h1 : IsCentroid T c1) (h2 : IsCentroid T c2) (hne : c1 ≠ c2) :
    T.Adj c1 c2 ∧ 2 * (sideSet T c1 c2).card = Fintype.card V := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath c1 c2
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w1 _ hw1 p' =>
    have hc2_in : c2 ∈ sideSet T c1 w1 := end_mem_sideSet_of_cons hT hw1 hp
    by_cases hw1c2 : w1 = c2
    · subst hw1c2
      have hle1 := h1 w1 (nb_mem hw1)
      have hle2 := h2 c1 (nb_mem hw1.symm)
      have hadd := sideSet_card_add hT hw1
      exact ⟨hw1, by omega⟩
    · obtain ⟨q, hq⟩ := hT.connected.exists_isPath c2 w1
      cases q with
      | nil => exact absurd rfl hw1c2
      | @cons _ w2 _ hw2 q' =>
        have hw1_in : w1 ∈ sideSet T c2 w2 := end_mem_sideSet_of_cons hT hw2 hq
        have hsub : sideSet T w1 c1 ⊆ (sideSet T c2 w2).erase w1 := fun x hx => by
          have hxw1 : x ≠ w1 := fun h => other_notMem_sideSet hT hw1.symm (h ▸ hx)
          refine mem_erase.mpr ⟨hxw1, ?_⟩
          obtain ⟨r, hr⟩ := hT.connected.exists_isPath c1 x
          have hr_in := walk_in_sideSet hT hw1.symm hx r hr
          have hc2_not : c2 ∉ (Walk.cons hw1.symm r).support := fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hw1c2 rfl
            · exact disjoint_left.mp (sideSet_disjoint T c1 w1) hc2_in (hr_in c2 hm')
          exact walk_mem_sideSet_of_avoid hT hw2 (Walk.cons hw1.symm r) hw1_in hc2_not
        have hle1 := h1 w1 (nb_mem hw1)
        have hle2 := h2 w2 (nb_mem hw2)
        have hadd := sideSet_card_add hT hw1
        have hcard := (card_le_card hsub).trans (by rw [card_erase_of_mem hw1_in])
        have hpos : 0 < (sideSet T c2 w2).card := card_pos.mpr ⟨w1, hw1_in⟩
        omega

private lemma sideSet_cards_eq_comp_cards {α : Type*} [Fintype α] {T : SimpleGraph α}
    (hT : T.IsTree) (x : α) :
    (T.neighborFinset x).val.map (fun w => (sideSet T x w).card) =
    (univ : Finset (T.induce {x}ᶜ).ConnectedComponent).val.map (fun K => (univ.filter fun z => z ∈ K.supp).card) := by
  let g : {w // w ∈ T.neighborFinset x} → (T.induce {x}ᶜ).ConnectedComponent := fun w =>
    (T.induce {x}ᶜ).connectedComponentMk ⟨w.1, (mem_nb w.2).ne'⟩
  have hsupp : ∀ w : {w // w ∈ T.neighborFinset x},
      ∀ z : ↑({x}ᶜ : Set α), z ∈ (g w).supp ↔ z.1 ∈ sideSet T x w.1 := fun w z => by
    have hxw := mem_nb w.2
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    constructor
    · intro hr
      obtain ⟨p⟩ := hr.symm
      have hp_not : x ∉ (p.map (Embedding.induce ({x}ᶜ : Set α)).toHom).support := fun hx => by
        rw [Walk.support_map] at hx
        obtain ⟨y, _, hyx⟩ := List.mem_map.mp hx
        exact y.2 hyx
      exact walk_mem_sideSet_of_avoid hT hxw (p.map (Embedding.induce ({x}ᶜ : Set α)).toHom)
        (self_mem_sideSet hT hxw) hp_not
    · intro hz
      obtain ⟨p, hp⟩ := hT.connected.exists_isPath z.1 w.1
      have hp_in : ∀ y ∈ p.support, y ∈ sideSet T x w.1 := fun y hy =>
        walk_in_sideSet hT hxw hz p.reverse hp.reverse y (by simpa using hy)
      have hx_not : ∀ y ∈ p.support, y ∈ ({x}ᶜ : Set α) := fun y hy heq =>
        other_notMem_sideSet hT hxw (heq ▸ hp_in y hy)
      exact ⟨p.induce {x}ᶜ hx_not⟩
  have hgbij : Function.Bijective g := by
    constructor
    · intro w1 w2 heq
      have h1 : ⟨w1.1, (mem_nb w1.2).ne'⟩ ∈ (g w2).supp := by
        rw [← heq, ConnectedComponent.mem_supp_iff]
      have hmem := (hsupp w2 _).mp h1
      by_contra hne
      exact disjoint_left.mp (sideSet_disjoint_of_ne hT (mem_nb w1.2)
        (mem_nb w2.2) (fun h => hne (Subtype.ext h)))
        (self_mem_sideSet hT (mem_nb w1.2)) hmem
    · intro K
      obtain ⟨z, hz⟩ := K.nonempty_supp
      have hz' := sideSet_biUnion hT x ▸ mem_univ z.1
      rcases mem_insert.mp hz' with hzx | hz''
      · exact absurd hzx z.2
      · obtain ⟨w, hw, hzw⟩ := mem_biUnion.mp hz''
        refine ⟨⟨w, hw⟩, ?_⟩
        have : z ∈ (g ⟨w, hw⟩).supp := (hsupp ⟨w, hw⟩ z).mpr hzw
        rw [ConnectedComponent.mem_supp_iff] at this hz
        exact this.symm.trans hz
  let e := Equiv.ofBijective g hgbij
  have hv : (T.neighborFinset x).val = (T.neighborFinset x).attach.val.map Subtype.val :=
    (congrArg Finset.val (Finset.attach_map_val (s := T.neighborFinset x))).symm
  conv_lhs => rw [hv]
  rw [Multiset.map_map]
  have huniv : (univ : Finset (T.induce {x}ᶜ).ConnectedComponent).val =
      (T.neighborFinset x).attach.val.map e := by
    have : (univ : Finset (T.induce {x}ᶜ).ConnectedComponent) = (T.neighborFinset x).attach.map e.toEmbedding := by
      ext K; simp only [mem_univ, mem_map, mem_attach, Equiv.coe_toEmbedding, true_and, true_iff]
      exact ⟨e.symm K, e.apply_symm_apply K⟩
    rw [this]; rfl
  rw [huniv, Multiset.map_map]
  refine Multiset.map_congr rfl fun w _ => ?_
  change (sideSet T x w.1).card = (univ.filter fun z : ↑({x}ᶜ : Set α) => z ∈ (g w).supp).card
  refine Finset.card_bij (fun y hy => ⟨y, fun h => other_notMem_sideSet hT (mem_nb w.2) (h ▸ hy)⟩)
    (fun y hy => mem_filter.mpr ⟨mem_univ _, (hsupp w _).mpr hy⟩)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun z hz => ⟨z.1, (hsupp w z).mp (mem_filter.mp hz).2, rfl⟩)

private lemma card_sizes_eq_of_deck {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    {c : V} {d : W} (φ : G.induce {c}ᶜ ≃g H.induce {d}ᶜ) :
    (G.neighborFinset c).val.map (fun w => (sideSet G c w).card) =
    (H.neighborFinset d).val.map (fun w => (sideSet H d w).card) := by
  rw [sideSet_cards_eq_comp_cards hG c, sideSet_cards_eq_comp_cards hH d]
  let eC : (G.induce {c}ᶜ).ConnectedComponent ≃ (H.induce {d}ᶜ).ConnectedComponent :=
    { toFun := ConnectedComponent.map φ.toHom
      invFun := ConnectedComponent.map φ.symm.toHom
      left_inv := fun K => by
        induction K using ConnectedComponent.ind with | _ z =>
          simp [ConnectedComponent.map_mk]
      right_inv := fun K => by
        induction K using ConnectedComponent.ind with | _ z =>
          simp [ConnectedComponent.map_mk] }
  have huniv : (univ : Finset (H.induce {d}ᶜ).ConnectedComponent).val =
      (univ : Finset (G.induce {c}ᶜ).ConnectedComponent).val.map eC := by
    have : (univ : Finset (H.induce {d}ᶜ).ConnectedComponent) =
        (univ : Finset (G.induce {c}ᶜ).ConnectedComponent).map eC.toEmbedding := by
      ext K; simp only [mem_univ, mem_map, Equiv.coe_toEmbedding, true_and, true_iff]
      exact ⟨eC.symm K, eC.apply_symm_apply K⟩
    rw [this]; rfl
  rw [huniv, Multiset.map_map]
  refine Multiset.map_congr rfl fun K _ => ?_
  change (univ.filter fun z => z ∈ K.supp).card = (univ.filter fun z => z ∈ (eC K).supp).card
  refine Finset.card_bij (fun z _ => φ z) ?_ (fun _ _ _ _ h => φ.injective h) ?_
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h1 := (ConnectedComponent.mem_supp_iff K z).mp (mem_filter.mp hz).2
    rw [ConnectedComponent.mem_supp_iff, ← h1]; rfl
  · intro y hy
    refine ⟨φ.symm y, mem_filter.mpr ⟨mem_univ _, ?_⟩, φ.apply_symm_apply y⟩
    have h1 := (ConnectedComponent.mem_supp_iff (eC K) y).mp (mem_filter.mp hy).2
    rw [ConnectedComponent.mem_supp_iff]
    have h2 : eC ((G.induce {c}ᶜ).connectedComponentMk (φ.symm y)) = eC K := by
      simp only [eC, Equiv.coe_fn_mk, ConnectedComponent.map_mk]; simpa [eC] using h1
    exact eC.injective h2

/- ### Section 6: Deleting a leaf preserves distances and shifts `sideSet` -/

private lemma card_compl_singleton {α : Type*} [Fintype α] (u : α)
    {inst : Fintype ↑({u}ᶜ : Set α)} :
    @Fintype.card ↑({u}ᶜ : Set α) inst = Fintype.card α - 1 := by
  have h1 : @Fintype.card ↑({u}ᶜ : Set α) inst = Fintype.card {y : α // ¬ y = u} :=
    Fintype.card_congr (Equiv.refl _)
  rw [h1]
  have h := Fintype.card_subtype_compl (p := fun y : α => y = u)
  rw [show Fintype.card {y : α // y = u} = 1 from Fintype.card_unique] at h
  exact h

private lemma card_coe_eq {α : Type*} [Fintype α] (s : Finset α)
    {inst : Fintype ↑(s : Set α)} :
    @Fintype.card ↑(s : Set α) inst = s.card := by
  rw [Fintype.card_congr (Equiv.refl _)]; simp [Fintype.card_coe]

private lemma dist_induce_leaf {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u : V} (hu : T.degree u = 1) (a b : ↑({u}ᶜ : Set V)) :
    (T.induce {u}ᶜ).dist a b = T.dist a.1 b.1 := by
  have hT' : (T.induce {u}ᶜ).IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hu, hT.isAcyclic.induce _⟩
  obtain ⟨p, hp⟩ := hT'.connected.exists_isPath a b
  have hplen : p.length = (T.induce {u}ᶜ).dist a b := path_len_eq_dist hT' hp
  let p' := p.map (Embedding.induce (G := T) ({u}ᶜ : Set V)).toHom
  have hp' : p'.IsPath := hp.map (Embedding.induce (G := T) ({u}ᶜ : Set V)).injective
  have hplen' : p'.length = T.dist a.1 b.1 := path_len_eq_dist hT hp'
  rw [← hplen, ← hplen']; exact (Walk.length_map _ _).symm

private lemma sideSet_induce_leaf {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u : V} (hu : T.degree u = 1) (a b : ↑({u}ᶜ : Set V)) :
    sideSet (T.induce {u}ᶜ) a b = univ.filter fun x : ↑({u}ᶜ : Set V) => x.1 ∈ sideSet T a.1 b.1 := by
  ext x; simp only [sideSet, mem_filter, mem_univ, true_and, dist_induce_leaf hT hu]

private lemma rIso_sideSet_leaf_out {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u : V} (hu : T.degree u = 1) (a b : ↑({u}ᶜ : Set V)) (hadj : T.Adj a.1 b.1)
    (hunot : u ∉ sideSet T a.1 b.1) :
    toRType ((T.induce {u}ᶜ).induce (sideSet (T.induce {u}ᶜ) a b : Set ↑({u}ᶜ : Set V)))
      ⟨b, self_mem_sideSet ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hu, hT.isAcyclic.induce _⟩ hadj⟩ =
    toRType (T.induce (sideSet T a.1 b.1 : Set V)) ⟨b.1, self_mem_sideSet hT hadj⟩ := by
  rw [toRType_eq_iff]
  have hmem : ∀ z : ↑({u}ᶜ : Set V), z ∈ sideSet (T.induce {u}ᶜ) a b → z.1 ∈ sideSet T a.1 b.1 := fun z hz => by
    rw [sideSet_induce_leaf hT hu a b] at hz; exact (mem_filter.mp hz).2
  refine ⟨⟨⟨fun x => ⟨x.1.1, hmem x.1 (Finset.mem_coe.mp x.2)⟩,
    fun y => ⟨⟨y.1, fun h => by have hy : y.1 ∈ sideSet T a.1 b.1 := Finset.mem_coe.mp y.2; rw [h] at hy; exact hunot hy⟩, by
      change (⟨y.1, _⟩ : ↑({u}ᶜ : Set V)) ∈ sideSet (T.induce {u}ᶜ) a b
      rw [sideSet_induce_leaf hT hu a b]; exact mem_filter.mpr ⟨mem_univ _, Finset.mem_coe.mp y.2⟩⟩,
    fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩, rfl⟩

/- ### Section 7: Rooted-tree invariants (`stem`, `attachRoot`, `leafDels`) -/

private def nonRootLeaves {α : Type*} [Fintype α] (G : SimpleGraph α) (r : α) : Finset α :=
  (univ.erase r).filter fun u => G.degree u = 1

private def leafDelTypes {α : Type*} [Fintype α] (G : SimpleGraph α) (r : α) : Multiset RType :=
  (nonRootLeaves G r).val.map fun u =>
    if h : r ≠ u then toRType (G.induce {u}ᶜ) ⟨r, h⟩
    else toRType (⊥ : SimpleGraph (Fin 1)) 0

private lemma leafDelTypes_congr {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {a : α} {H : SimpleGraph β} {b : β} (h : rIso G a H b) :
    leafDelTypes G a = leafDelTypes H b := by
  obtain ⟨φ, hφ⟩ := h
  rw [leafDelTypes, leafDelTypes]
  have hnb : (nonRootLeaves H b).val = (nonRootLeaves G a).val.map φ := by
    have : nonRootLeaves H b = (nonRootLeaves G a).map φ.toEquiv.toEmbedding := by
      ext y; simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true, mem_map,
        Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      constructor
      · rintro ⟨hyb, hdeg⟩
        refine ⟨φ.symm y, ⟨fun h => hyb (hφ ▸ congrArg φ h |>.symm |>.trans (φ.apply_symm_apply y) |>.symm),
          by rw [← φ.degree_eq (φ.symm y), φ.apply_symm_apply]; exact hdeg⟩, φ.apply_symm_apply y⟩
      · rintro ⟨x, ⟨hxa, hdeg⟩, rfl⟩
        exact ⟨fun h => hxa (φ.injective (h.trans hφ.symm)), by rw [φ.degree_eq x]; exact hdeg⟩
    rw [this]; rfl
  rw [hnb, Multiset.map_map]
  refine Multiset.map_congr rfl fun u hu => ?_
  have hau : a ≠ u := (mem_erase.mp (mem_filter.mp hu).1).1.symm
  have hbφu : b ≠ φ u := fun h => hau (φ.injective (hφ.trans h))
  simp only [Function.comp_apply, dif_pos hau, dif_pos hbφu]
  rw [toRType_eq_iff]
  have hset : ({φ u}ᶜ : Set β) = φ '' ({u}ᶜ : Set α) := by
    ext y; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_image]
    exact ⟨fun h => ⟨φ.symm y, fun heq => h (heq ▸ (φ.apply_symm_apply y).symm), φ.apply_symm_apply y⟩,
      fun ⟨x, hxu, hxy⟩ heq => hxu (φ.injective (hxy.trans heq))⟩
  obtain ⟨ψ, hψ⟩ := rIso_induce_of_iso φ ({u}ᶜ : Set α) hau
  refine ⟨ψ.trans ⟨Equiv.setCongr hset.symm, fun {_ _} => Iff.rfl⟩, ?_⟩
  ext; exact (congrArg Subtype.val hψ).trans hφ

private def attachRootGraph {α : Type*} (G : SimpleGraph α) (r : α) : SimpleGraph (Option α) where
  Adj x y := match x, y with
    | none, some b => b = r
    | some a, none => a = r
    | some a, some b => G.Adj a b
    | none, none => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> simp_all [G.adj_comm]⟩
  loopless := ⟨fun x => by cases x <;> simp⟩

private def attachRoot {α : Type*} [Fintype α] (G : SimpleGraph α) (r : α) : RType :=
  toRType (attachRootGraph G r) none

private lemma attachRoot_fintype_eq {α : Type*} {i1 i2 : Fintype α} (G : SimpleGraph α) (r : α) :
    @attachRoot α i1 G r = @attachRoot α i2 G r := by
  rw [Subsingleton.elim i1 i2]

private lemma attachRoot_congr {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {a : α} {H : SimpleGraph β} {b : β} (h : rIso G a H b) :
    attachRoot G a = attachRoot H b := by
  obtain ⟨φ, hφ⟩ := h
  rw [attachRoot, attachRoot, toRType_eq_iff]
  refine ⟨⟨Equiv.optionCongr φ.toEquiv, fun {x y} => ?_⟩, rfl⟩
  cases x <;> cases y <;> simp [attachRootGraph, ← hφ, φ.injective.eq_iff, φ.map_rel_iff]

private def attachDelTypes {α : Type*} [Fintype α] (G : SimpleGraph α) (r : α) : Multiset RType :=
  (nonRootLeaves G r).val.map fun u =>
    if h : r ≠ u then attachRoot (G.induce {u}ᶜ) ⟨r, h⟩
    else toRType (⊥ : SimpleGraph (Fin 1)) 0

private lemma attachDelTypes_congr {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {a : α} {H : SimpleGraph β} {b : β} (h : rIso G a H b) :
    attachDelTypes G a = attachDelTypes H b := by
  obtain ⟨φ, hφ⟩ := h
  rw [attachDelTypes, attachDelTypes]
  have hnb : (nonRootLeaves H b).val = (nonRootLeaves G a).val.map φ := by
    have : nonRootLeaves H b = (nonRootLeaves G a).map φ.toEquiv.toEmbedding := by
      ext y; simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true, mem_map,
        Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      constructor
      · rintro ⟨hyb, hdeg⟩
        refine ⟨φ.symm y, ⟨fun h => hyb (hφ ▸ congrArg φ h |>.symm |>.trans (φ.apply_symm_apply y) |>.symm),
          by rw [← φ.degree_eq (φ.symm y), φ.apply_symm_apply]; exact hdeg⟩, φ.apply_symm_apply y⟩
      · rintro ⟨x, ⟨hxa, hdeg⟩, rfl⟩
        exact ⟨fun h => hxa (φ.injective (h.trans hφ.symm)), by rw [φ.degree_eq x]; exact hdeg⟩
    rw [this]; rfl
  rw [hnb, Multiset.map_map]
  refine Multiset.map_congr rfl fun u hu => ?_
  have hau : a ≠ u := (mem_erase.mp (mem_filter.mp hu).1).1.symm
  have hbφu : b ≠ φ u := fun h => hau (φ.injective (hφ.trans h))
  simp only [Function.comp_apply, dif_pos hau, dif_pos hbφu]
  apply attachRoot_congr
  have hset : ({φ u}ᶜ : Set β) = φ '' ({u}ᶜ : Set α) := by
    ext y; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_image]
    exact ⟨fun h => ⟨φ.symm y, fun heq => h (heq ▸ (φ.apply_symm_apply y).symm), φ.apply_symm_apply y⟩,
      fun ⟨x, hxu, hxy⟩ heq => hxu (φ.injective (hxy.trans heq))⟩
  obtain ⟨ψ, hψ⟩ := rIso_induce_of_iso φ ({u}ᶜ : Set α) hau
  refine ⟨ψ.trans ⟨Equiv.setCongr hset.symm, fun {_ _} => Iff.rfl⟩, ?_⟩
  ext; exact (congrArg Subtype.val hψ).trans hφ

private lemma rIso_attach_side_leaf {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {c b1 b2 u : V} (hcb1 : T.Adj c b1) (hcb2 : T.Adj c b2) (hb12 : b1 ≠ b2)
    (hdegc : T.degree c = 2) (hu : T.degree u = 1) (hu_in : u ∈ sideSet T c b2) (hub2 : u ≠ b2) :
    let T' := T.induce {u}ᶜ
    let hT' : T'.IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hu, hT.isAcyclic.induce _⟩
    let c' : ↑({u}ᶜ : Set V) := ⟨c, fun h => other_notMem_sideSet hT hcb2 (h ▸ hu_in)⟩
    let b1' : ↑({u}ᶜ : Set V) := ⟨b1, fun h => disjoint_left.mp (sideSet_disjoint_of_ne hT hcb1 hcb2 hb12)
      (self_mem_sideSet hT hcb1) (h ▸ hu_in)⟩
    toRType (T'.induce (sideSet T' b1' c' : Set ↑({u}ᶜ : Set V))) ⟨c', self_mem_sideSet hT' hcb1.symm⟩ =
    attachRoot ((T.induce (sideSet T c b2 : Set V)).induce ({⟨u, hu_in⟩}ᶜ : Set ↑(sideSet T c b2 : Set V)))
      ⟨⟨b2, self_mem_sideSet hT hcb2⟩, fun h => hub2 (congrArg Subtype.val h).symm⟩ := by
  intro T' hT' c' b1'
  rw [attachRoot, toRType_eq_iff]
  have hside_eq : ∀ z : ↑({u}ᶜ : Set V), z ∈ sideSet T' b1' c' ↔ z.1 = c ∨ z.1 ∈ sideSet T c b2 := fun z => by
    rw [sideSet_induce_leaf hT hu, mem_filter]
    simp only [mem_univ, true_and]
    have hnb : T.neighborFinset c = {b1, b2} := by
      have hsub : ({b1, b2} : Finset V) ⊆ T.neighborFinset c := fun x hx => by
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact nb_mem (by assumption)
      exact (eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdegc, card_insert_of_notMem (by simp [hb12]), card_singleton])).symm
    constructor
    · intro hz
      have h1 := sideSet_biUnion hT c ▸ mem_univ z.1
      rcases mem_insert.mp h1 with hzc | hz'
      · exact Or.inl hzc
      · rw [hnb] at hz'
        obtain ⟨w, hw, hzw⟩ := mem_biUnion.mp hz'
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with hw | hw
        · rw [hw] at hzw; exact absurd hz (disjoint_left.mp (sideSet_disjoint T c b1) hzw)
        · exact Or.inr (hw ▸ hzw)
    · rintro (hzc | hzb2)
      · exact hzc ▸ self_mem_sideSet hT hcb1.symm
      · have hnot : z.1 ∉ sideSet T c b1 := disjoint_left.mp (sideSet_disjoint_of_ne hT hcb2 hcb1 hb12.symm) hzb2
        exact (mem_union.mp (sideSet_union hT hcb1 ▸ mem_univ z.1)).resolve_left hnot
  let f : ↑(sideSet T' b1' c' : Set ↑({u}ᶜ : Set V)) →
      Option ↑({⟨u, hu_in⟩}ᶜ : Set ↑(sideSet T c b2 : Set V)) := fun z =>
    if h : z.1.1 = c then none
    else some ⟨⟨z.1.1, ((hside_eq z.1).mp z.2).resolve_left h⟩, fun heq => z.1.2 (congrArg Subtype.val heq)⟩
  let g : Option ↑({⟨u, hu_in⟩}ᶜ : Set ↑(sideSet T c b2 : Set V)) →
      ↑(sideSet T' b1' c' : Set ↑({u}ᶜ : Set V)) := fun o => match o with
    | none => ⟨c', self_mem_sideSet hT' hcb1.symm⟩
    | some y => ⟨⟨y.1.1, fun h => y.2 (Subtype.ext h)⟩, (hside_eq _).mpr (Or.inr y.1.2)⟩
  refine ⟨⟨⟨f, g, fun z => ?_, fun o => ?_⟩, fun {x y} => ?_⟩, by change f ⟨c', _⟩ = none; simp [f, c']⟩
  · by_cases h : z.1.1 = c
    · simp only [f, h, ↓reduceDIte, g]; ext; exact h.symm
    · simp only [f, h, ↓reduceDIte, g]
  · cases o with
    | none => simp [f, g, c']
    | some y =>
      have hy' : y.1.1 ∈ sideSet T c b2 := y.1.2
      have hyc : y.1.1 ≠ c := fun h => by rw [h] at hy'; exact other_notMem_sideSet hT hcb2 hy'
      simp [f, g, hyc]
  · change (attachRootGraph _ _).Adj (f x) (f y) ↔ T.Adj x.1.1 y.1.1
    by_cases hx : x.1.1 = c <;> by_cases hy : y.1.1 = c
    · simp [f, hx, hy, attachRootGraph]
    · simp only [f, hx, hy, ↓reduceDIte, attachRootGraph, Subtype.ext_iff]
      have hy2 := ((hside_eq y.1).mp y.2).resolve_left hy
      exact ⟨fun h => h ▸ hcb2, fun h => (no_cross_edge hT hcb2 hy2 (self_mem_sideSet hT hcb2.symm) h.symm).1⟩
    · simp only [f, hx, hy, ↓reduceDIte, attachRootGraph, Subtype.ext_iff]
      have hx2 := ((hside_eq x.1).mp x.2).resolve_left hx
      exact ⟨fun h => h ▸ hcb2.symm, fun h => (no_cross_edge hT hcb2 hx2 (self_mem_sideSet hT hcb2.symm) h).1⟩
    · simp [f, hx, hy, attachRootGraph]

/- ### Section 8: Stem-length invariant for rooted trees -/

private def branchingSet {α : Type*} [Fintype α] (G : SimpleGraph α) (r : α) : Finset α :=
  univ.filter fun v => (v = r ∧ 2 ≤ G.degree v) ∨ (v ≠ r ∧ 3 ≤ G.degree v)

private def stemVal {α : Type*} [Fintype α] (G : SimpleGraph α) (r : α) : ℕ :=
  if h : (branchingSet G r).Nonempty then
    (branchingSet G r).inf' h (fun v => G.dist r v)
  else Fintype.card α

private lemma stemVal_congr {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {a : α} {H : SimpleGraph β} {b : β} (h : rIso G a H b) :
    stemVal G a = stemVal H b := by
  obtain ⟨φ, hφ⟩ := h
  have hbr : branchingSet H b = (branchingSet G a).map φ.toEquiv.toEmbedding := by
    ext y; simp only [branchingSet, mem_filter, mem_univ, true_and, mem_map,
      Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    constructor
    · intro hy; refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      rw [← φ.degree_eq (φ.symm y), φ.apply_symm_apply]
      rcases hy with ⟨rfl, hd⟩ | ⟨hne, hd⟩
      · exact Or.inl ⟨φ.injective (by rw [φ.apply_symm_apply, hφ]), hd⟩
      · exact Or.inr ⟨fun h => hne (by rw [← hφ, ← h, φ.apply_symm_apply]), hd⟩
    · rintro ⟨x, hx, rfl⟩
      rw [φ.degree_eq x]
      rcases hx with ⟨rfl, hd⟩ | ⟨hne, hd⟩
      · exact Or.inl ⟨hφ, hd⟩
      · exact Or.inr ⟨fun h => hne (φ.injective (h.trans hφ.symm)), hd⟩
  simp only [stemVal, hbr]
  by_cases hne : (branchingSet G a).Nonempty
  · have hne' : ((branchingSet G a).map φ.toEquiv.toEmbedding).Nonempty := by
      obtain ⟨x, hx⟩ := hne; exact ⟨φ x, mem_map.mpr ⟨x, hx, rfl⟩⟩
    rw [dif_pos hne', dif_pos hne, Finset.inf'_map]
    refine Finset.inf'_congr hne rfl fun x _ => ?_
    simp only [Function.comp_apply, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    rw [← hφ, iso_dist_eq φ]
  · have hne' : ¬ ((branchingSet G a).map φ.toEquiv.toEmbedding).Nonempty := fun ⟨_, hm⟩ => by
      obtain ⟨x, hx, _⟩ := mem_map.mp hm; exact hne ⟨x, hx⟩
    rw [dif_neg hne', dif_neg hne]; exact Fintype.card_congr φ.toEquiv

private def stemR (t : RType) : ℕ :=
  Quotient.liftOn t.2 (fun x => stemVal x.1 x.2) (fun _ _ h => stemVal_congr h)

private lemma stemR_toRType {α : Type*} [Fintype α] (G : SimpleGraph α) (r : α) :
    stemR (toRType G r) = stemVal G r := by
  simp only [stemR, toRType, mkRType, Quotient.liftOn_mk]
  exact stemVal_congr ⟨(Iso.map (Fintype.equivFin α) G).symm, by simp [Iso.map]⟩

private lemma stemVal_lt_card_of_branching {α : Type*} [Fintype α] {G : SimpleGraph α} (hG : G.IsTree)
    (r : α) (hne : (branchingSet G r).Nonempty) : stemVal G r + 2 < Fintype.card α := by
  rw [stemVal, dif_pos hne]
  obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun x => G.dist r x)
  rw [hmin]
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath r v
  have hplen : p.length = G.dist r v := path_len_eq_dist hG hp
  have hnot_in : 2 ≤ ((G.neighborFinset v) \ p.support.toFinset).card := by
    have hbr := (mem_filter.mp hv).2
    by_cases hvr : v = r
    · subst hvr
      have hdeg2 : 2 ≤ G.degree v := by rcases hbr with ⟨_, h⟩ | ⟨h, _⟩; exact h; exact absurd rfl h
      have hp0 : p.support.toFinset = {v} := by
        have hnil : p.length = 0 := by rw [hplen, dist_self]
        cases p with | nil => simp | cons _ _ => simp at hnil
      rw [hp0]
      have : (G.neighborFinset v) \ {v} = G.neighborFinset v := by
        rw [sdiff_singleton_eq_erase]; exact erase_eq_of_notMem (by simp)
      rw [this, card_neighborFinset_eq_degree]; exact hdeg2
    · have hdeg3 : 3 ≤ G.degree v := by rcases hbr with ⟨h, _⟩ | ⟨_, h⟩; exact absurd h hvr; exact h
      have hinter : ((G.neighborFinset v) ∩ p.support.toFinset).card ≤ 1 := by
        refine card_le_one.mpr fun a ha b hb => ?_
        have h1 := hG.isAcyclic.eq_penultimate_of_adj_end hp
          (mem_nb (mem_inter.mp ha).1) (List.mem_toFinset.mp (mem_inter.mp ha).2)
        have h2 := hG.isAcyclic.eq_penultimate_of_adj_end hp
          (mem_nb (mem_inter.mp hb).1) (List.mem_toFinset.mp (mem_inter.mp hb).2)
        exact h1.trans h2.symm
      rw [card_sdiff, card_neighborFinset_eq_degree]
      rw [inter_comm] at hinter; omega
  have hdisj : Disjoint p.support.toFinset ((G.neighborFinset v) \ p.support.toFinset) :=
    disjoint_sdiff_self_right
  have hle : (p.support.toFinset ∪ ((G.neighborFinset v) \ p.support.toFinset)).card ≤ Fintype.card α := by
    rw [← card_univ]; exact card_le_card (subset_univ _)
  rw [card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hplen] at hle
  omega

private lemma stemVal_attach_leafDel {α : Type*} [Fintype α] {G : SimpleGraph α} (hG : G.IsTree)
    (r : α) {u : α} (hu : u ∈ nonRootLeaves G r) :
    let G' := G.induce {u}ᶜ
    let r' : ↑({u}ᶜ : Set α) := ⟨r, (mem_erase.mp (mem_filter.mp hu).1).1.symm⟩
    stemVal G r ≤ stemVal (attachRootGraph G' r') none ∧
      (stemVal G r < Fintype.card α → stemVal G r < stemVal (attachRootGraph G' r') none) := by
  intro G' r'
  have hdu : G.degree u = 1 := (mem_filter.mp hu).2
  have hur : u ≠ r := (mem_erase.mp (mem_filter.mp hu).1).1
  have hG' : G'.IsTree := ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hdu, hG.isAcyclic.induce _⟩
  let A := attachRootGraph G' r'
  have hcardA : Fintype.card (Option ↑({u}ᶜ : Set α)) = Fintype.card α := by
    rw [Fintype.card_option]
    change Fintype.card {x : α // ¬ x = u} + 1 = Fintype.card α
    rw [Fintype.card_subtype_compl, show Fintype.card {x : α // x = u} = 1 from Fintype.card_unique]
    have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  have hdegA_none : A.degree none = 1 := by
    rw [← card_neighborFinset_eq_degree]
    have : A.neighborFinset none = {some r'} := by
      ext o; cases o
      · simp [SimpleGraph.mem_neighborFinset]
      · simp only [SimpleGraph.mem_neighborFinset, mem_singleton, Option.some.injEq]; rfl
    rw [this, card_singleton]
  have hdegA_some : ∀ x : ↑({u}ᶜ : Set α), A.degree (some x) = G'.degree x + (if x = r' then 1 else 0) := fun x => by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    by_cases hxr : x = r'
    · subst hxr
      have heq : A.neighborFinset (some r') = insert none ((G'.neighborFinset r').map ⟨some, Option.some_injective _⟩) := by
        ext o; cases o
        · simp [SimpleGraph.mem_neighborFinset]; rfl
        · simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_map, Function.Embedding.coeFn_mk,
            Option.some.injEq, reduceCtorEq, false_or, exists_eq_right]; rfl
      rw [heq, card_insert_of_notMem (by simp), card_map]; simp
    · have heq : A.neighborFinset (some x) = (G'.neighborFinset x).map ⟨some, Option.some_injective _⟩ := by
        ext o; cases o
        · simp [SimpleGraph.mem_neighborFinset]; exact hxr
        · simp only [SimpleGraph.mem_neighborFinset, mem_map, Function.Embedding.coeFn_mk,
            Option.some.injEq, exists_eq_right]; rfl
      rw [heq, card_map]; simp [hxr]
  have hdistA : ∀ x : ↑({u}ᶜ : Set α), A.dist none (some x) = G.dist r x.1 + 1 := fun x => by
    have hA_tree : A.IsTree := by
      have : Nonempty (Option ↑({u}ᶜ : Set α)) := ⟨none⟩
      have hconn : A.Connected := by
        refine ⟨fun a b => ?_⟩
        have h0 : ∀ o : Option ↑({u}ᶜ : Set α), A.Reachable none o := fun o => by
          cases o with
          | none => exact Reachable.refl _
          | some z =>
            obtain ⟨p⟩ := hG'.connected r' z
            exact (Adj.reachable (show A.Adj none (some r') from rfl)).trans
              ⟨p.map ⟨some, fun h => h⟩⟩
        exact (h0 a).symm.trans (h0 b)
      rw [isTree_iff_connected_and_card]
      refine ⟨hconn, ?_⟩
      have hAe : A.edgeFinset.card = G'.edgeFinset.card + 1 := by
        let emb : Sym2 ↑({u}ᶜ : Set α) ↪ Sym2 (Option ↑({u}ᶜ : Set α)) :=
          ⟨Sym2.map some, Sym2.map.injective (Option.some_injective _)⟩
        have heq : A.edgeFinset = insert s(none, some r') (G'.edgeFinset.map emb) := by
          ext e; induction e using Sym2.ind with | _ a b =>
            simp only [mem_edgeFinset, mem_edgeSet, mem_insert, mem_map, emb, Function.Embedding.coeFn_mk]
            cases a with
            | none =>
              cases b with
              | none =>
                constructor
                · intro h; exact False.elim h
                · rintro (h | ⟨e', _, h⟩)
                  · exact absurd (Sym2.eq_iff.mp h) (by simp)
                  · induction e' using Sym2.ind with | _ c d => simp at h
              | some b =>
                constructor
                · intro h; left; rw [Sym2.eq_iff]; exact Or.inl ⟨rfl, congrArg some h⟩
                · rintro (h | ⟨e', _, h⟩)
                  · rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨h0, _⟩
                    · exact Option.some.inj hb
                    · exact nomatch h0
                  · induction e' using Sym2.ind with | _ c d => simp at h
            | some a =>
              cases b with
              | none =>
                constructor
                · intro h; left; rw [Sym2.eq_iff]; exact Or.inr ⟨congrArg some h, rfl⟩
                · rintro (h | ⟨e', _, h⟩)
                  · rcases Sym2.eq_iff.mp h with ⟨h0, _⟩ | ⟨ha, _⟩
                    · exact nomatch h0
                    · exact Option.some.inj ha
                  · induction e' using Sym2.ind with | _ c d => simp at h
              | some b =>
                constructor
                · intro h; right; exact ⟨s(a, b), h, rfl⟩
                · rintro (h | ⟨e', he', heq⟩)
                  · rcases Sym2.eq_iff.mp h with ⟨h0, _⟩ | ⟨_, h0⟩ <;> exact nomatch h0
                  · induction e' using Sym2.ind with | _ c d =>
                      simp only [Sym2.map_mk, Sym2.eq_iff, Option.some.injEq] at heq
                      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact he'
                      · exact he'.symm
        rw [heq, card_insert_of_notMem (by
          simp only [mem_map, not_exists, not_and, emb, Function.Embedding.coeFn_mk]
          intro e _ h; induction e using Sym2.ind with | _ c d => simp at h), card_map]
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hAe,
        hG'.card_edgeFinset, Fintype.card_option]
    obtain ⟨p, hp⟩ := hG'.connected.exists_isPath r' x
    have hplen : p.length = G.dist r x.1 := by
      rw [← dist_induce_leaf hG hdu r' x]; exact path_len_eq_dist hG' hp
    let fA : G' →g A := ⟨some, fun h => h⟩
    let pA : A.Walk none (some x) := Walk.cons (show A.Adj none (some r') from rfl) (p.map fA)
    have hpA : pA.IsPath := (hp.map (f := fA) (Option.some_injective _)).cons (by
      intro h; rw [Walk.support_map] at h
      obtain ⟨w, _, hz⟩ := List.mem_map.mp h; exact Option.some_ne_none w hz)
    have := path_len_eq_dist hA_tree hpA
    simp [pA, hplen] at this; exact this.symm
  have hbr_sub : ∀ o ∈ branchingSet A none, ∃ x : ↑({u}ᶜ : Set α), o = some x ∧ x.1 ∈ branchingSet G r := fun o ho => by
    simp only [branchingSet, mem_filter, mem_univ, true_and] at ho
    cases o with
    | none => rcases ho with ⟨_, hd⟩ | ⟨h, _⟩; rw [hdegA_none] at hd; omega; exact absurd rfl h
    | some x =>
      refine ⟨x, rfl, ?_⟩
      simp only [branchingSet, mem_filter, mem_univ, true_and]
      have hdeg_le : G'.degree x ≤ G.degree x.1 := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn Subtype.val
          (fun y hy => nb_mem (mem_nb (G := G') hy))
          (fun _ _ _ _ h => Subtype.ext h)
      have hd3 : 3 ≤ A.degree (some x) := by
        rcases ho with ⟨h, _⟩ | ⟨_, hd⟩; exact absurd h (Option.some_ne_none _); exact hd
      rw [hdegA_some x] at hd3
      by_cases hxr : x = r'
      · subst hxr; left; exact ⟨rfl, by simp at hd3; omega⟩
      · right; exact ⟨fun h => hxr (Subtype.ext h), by simp [hxr] at hd3; omega⟩
  change stemVal G r ≤ stemVal A none ∧ (stemVal G r < Fintype.card α → stemVal G r < stemVal A none)
  by_cases hA : (branchingSet A none).Nonempty
  · obtain ⟨o, ho, hmin⟩ := Finset.exists_mem_eq_inf' hA (fun v => A.dist none v)
    obtain ⟨x, rfl, hxG⟩ := hbr_sub o ho
    have hGne : (branchingSet G r).Nonempty := ⟨x.1, hxG⟩
    have hle : stemVal G r ≤ G.dist r x.1 := by
      rw [stemVal, dif_pos hGne]; exact Finset.inf'_le _ hxG
    have hAeq : stemVal A none = G.dist r x.1 + 1 := by
      rw [stemVal, dif_pos hA, hmin, hdistA x]
    exact ⟨by omega, fun _ => by omega⟩
  · have hAeq : stemVal A none = Fintype.card α := by rw [stemVal, dif_neg hA, hcardA]
    have hle : stemVal G r ≤ Fintype.card α := by
      by_cases hGne : (branchingSet G r).Nonempty
      · have := stemVal_lt_card_of_branching hG r hGne; omega
      · rw [stemVal, dif_neg hGne]
    exact ⟨by omega, fun hlt => by omega⟩

/- ### Section 9: Unified pair reconstruction via `stemR` -/

private lemma multiset_replicate_inj {α : Type*} {k : ℕ} (hk : 0 < k) {a b : α}
    (h : Multiset.replicate k a = Multiset.replicate k b) : a = b := by
  have ha : a ∈ Multiset.replicate k b := h ▸ Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
  exact (Multiset.mem_replicate.mp ha).2

private lemma multiset_pair_sum_cancel {α : Type*} [DecidableEq α]
    {k : ℕ} (hk : 0 < k) {a b : α} {M : Multiset α}
    (h : Multiset.replicate k a + M = Multiset.replicate k b + M) : a = b :=
  multiset_replicate_inj hk (add_right_cancel h)

private lemma reconstruct_pair_of_stem
    {k : ℕ} (_hk : 2 ≤ k)
    {a1 a2 b1 b2 : RType} (ha1 : a1.1 = k) (ha2 : a2.1 = k) (hb1 : b1.1 = k) (hb2 : b2.1 = k)
    (hnot_all_path : stemR a1 < k ∨ stemR a2 < k)
    {D1 D2 E1 E2 : Multiset RType}
    (hD1_ne : 0 < D1.card) (hD2_ne : 0 < D2.card) (hE1_ne : 0 < E1.card) (hE2_ne : 0 < E2.card)
    (hD1_gt : ∀ t ∈ D1, stemR a1 ≤ stemR t ∧ (stemR a1 < k → stemR a1 < stemR t))
    (hD2_gt : ∀ t ∈ D2, stemR a2 ≤ stemR t ∧ (stemR a2 < k → stemR a2 < stemR t))
    (hE1_gt : ∀ t ∈ E1, stemR b1 ≤ stemR t ∧ (stemR b1 < k → stemR b1 < stemR t))
    (hE2_gt : ∀ t ∈ E2, stemR b2 ≤ stemR t ∧ (stemR b2 < k → stemR b2 < stemR t))
    (hD_eq : ∀ {x y : RType} {Dx Dy : Multiset RType},
      (x = a1 ∧ Dx = D1 ∨ x = a2 ∧ Dx = D2) →
      (y = b1 ∧ Dy = E1 ∨ y = b2 ∧ Dy = E2) → x = y → Dx = Dy)
    (hdeck : D2.map (fun t => ({a1, t} : Multiset RType)) + D1.map (fun t => ({a2, t} : Multiset RType)) =
             E2.map (fun t => ({b1, t} : Multiset RType)) + E1.map (fun t => ({b2, t} : Multiset RType))) :
    ({a1, a2} : Multiset RType) = {b1, b2} := by
  -- WLOG stemR a1 ≤ stemR a2 and stemR b1 ≤ stemR b2
  wlog ha_le : stemR a1 ≤ stemR a2 generalizing a1 a2 D1 D2
  · have := this ha2 ha1 hnot_all_path.symm hD2_ne hD1_ne hD2_gt hD1_gt
      (fun hx hy hxy => hD_eq hx.symm hy hxy) (by rw [add_comm]; exact hdeck) (by omega)
    rw [Multiset.pair_comm]; exact this
  wlog hb_le : stemR b1 ≤ stemR b2 generalizing b1 b2 E1 E2
  · have := this hb2 hb1 hE2_ne hE1_ne hE2_gt hE1_gt
      (fun hx hy hxy => hD_eq hx hy.symm hxy) (by rw [add_comm (E1.map _)]; exact hdeck) (by omega)
    rw [Multiset.pair_comm b1 b2]; exact this
  have hsa1_lt : stemR a1 < k := by rcases hnot_all_path with h | h <;> omega
  -- Every pair in LHS has all elements with stemR ≥ stemR a1, and D2-pairs attain stemR a1 uniquely at a1
  have hmin_lhs : ∀ p ∈ D2.map (fun t => ({a1, t} : Multiset RType)) + D1.map (fun t => ({a2, t} : Multiset RType)),
      ∀ x ∈ p, stemR a1 ≤ stemR x := fun p hp x hx => by
    rcases Multiset.mem_add.mp hp with hp | hp <;>
    · obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hp
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · rw [Multiset.mem_singleton.mp hx']
        first | have := (hD2_gt t ht).1; omega | have := (hD1_gt t ht).1; omega
  have hmin_rhs : ∀ p ∈ E2.map (fun t => ({b1, t} : Multiset RType)) + E1.map (fun t => ({b2, t} : Multiset RType)),
      ∀ x ∈ p, stemR b1 ≤ stemR x := fun p hp x hx => by
    rcases Multiset.mem_add.mp hp with hp | hp <;>
    · obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hp
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · rw [Multiset.mem_singleton.mp hx']
        first | have := (hE2_gt t ht).1; omega | have := (hE1_gt t ht).1; omega
  obtain ⟨t2, ht2⟩ := Multiset.card_pos_iff_exists_mem.mp hD2_ne
  obtain ⟨s2, hs2⟩ := Multiset.card_pos_iff_exists_mem.mp hE2_ne
  have ha1_ge_b1 : stemR b1 ≤ stemR a1 :=
    hmin_rhs {a1, t2} (hdeck ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨t2, ht2, rfl⟩))) a1 (by simp)
  have hb1_ge_a1 : stemR a1 ≤ stemR b1 :=
    hmin_lhs {b1, s2} (hdeck.symm ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨s2, hs2, rfl⟩))) b1 (by simp)
  have hs1_eq : stemR a1 = stemR b1 := by omega
  have hsb1_lt : stemR b1 < k := hs1_eq ▸ hsa1_lt
  -- Strictly greater than s1 for all modified elements in D1, D2, E1, E2
  have hD1_strict : ∀ t ∈ D1, stemR a1 < stemR t := fun t ht => (hD1_gt t ht).2 hsa1_lt
  have hD2_strict : ∀ t ∈ D2, stemR a1 < stemR t := fun t ht => by
    by_cases h : stemR a2 < k
    · have := (hD2_gt t ht).2 h; omega
    · have := (hD2_gt t ht).1; omega
  have hE1_strict : ∀ t ∈ E1, stemR a1 < stemR t := fun t ht => hs1_eq ▸ (hE1_gt t ht).2 hsb1_lt
  have hE2_strict : ∀ t ∈ E2, stemR a1 < stemR t := fun t ht => by
    by_cases h : stemR b2 < k
    · have := (hE2_gt t ht).2 h; omega
    · have := (hE2_gt t ht).1; omega
  -- Count pairs containing an element of stemR = stemR a1, and extract those elements
  let pickMin (p : Multiset RType) : Multiset RType := p.filter (fun x => stemR x = stemR a1)
  have hpick1 : ∀ x y : RType, stemR x = stemR a1 → stemR y ≠ stemR a1 → pickMin {x, y} = {x} := fun x y hx hy => by
    change Multiset.filter (fun z => stemR z = stemR a1) (x ::ₘ {y}) = {x}
    rw [Multiset.filter_cons_of_pos (s := {y}) hx, Multiset.filter_singleton, if_neg hy]; rfl
  have hpick0 : ∀ x y : RType, stemR x ≠ stemR a1 → stemR y ≠ stemR a1 → pickMin {x, y} = 0 := fun x y hx hy => by
    change Multiset.filter (fun z => stemR z = stemR a1) (x ::ₘ {y}) = 0
    rw [Multiset.filter_cons_of_neg (s := {y}) hx, Multiset.filter_singleton, if_neg hy]; rfl
  have hpick_D2 : ∀ t ∈ D2, pickMin {a1, t} = {a1} := fun t ht => hpick1 a1 t rfl (hD2_strict t ht).ne'
  have hpick_E2 : ∀ t ∈ E2, pickMin {b1, t} = {b1} := fun t ht => hpick1 b1 t hs1_eq.symm (hE2_strict t ht).ne'
  by_cases ha_eq : stemR a1 = stemR a2
  · -- Every pair in LHS has a unique element of stemR = stemR a1
    have hpick_D1 : ∀ t ∈ D1, pickMin {a2, t} = {a2} := fun t ht => hpick1 a2 t ha_eq.symm (hD1_strict t ht).ne'
    have hb_eq : stemR b1 = stemR b2 := by
      by_contra hne
      obtain ⟨s1, hs1⟩ := Multiset.card_pos_iff_exists_mem.mp hE1_ne
      have hmem : ({b2, s1} : Multiset RType) ∈ D2.map (fun t => ({a1, t} : Multiset RType)) +
          D1.map (fun t => ({a2, t} : Multiset RType)) :=
        hdeck.symm ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨s1, hs1, rfl⟩))
      have hno : pickMin {b2, s1} = 0 := hpick0 b2 s1 (by omega) (hE1_strict s1 hs1).ne'
      rcases Multiset.mem_add.mp hmem with hm | hm
      · obtain ⟨t, ht, heq⟩ := Multiset.mem_map.mp hm
        rw [← heq, hpick_D2 t ht] at hno; simp at hno
      · obtain ⟨t, ht, heq⟩ := Multiset.mem_map.mp hm
        rw [← heq, hpick_D1 t ht] at hno; simp at hno
    have hpick_E1 : ∀ t ∈ E1, pickMin {b2, t} = {b2} := fun t ht =>
      hpick1 b2 t (hb_eq.symm.trans hs1_eq.symm) (hE1_strict t ht).ne'
    have hsupp := congrArg (fun M => M.map pickMin) hdeck
    simp only [Multiset.map_add, Multiset.map_map, Function.comp] at hsupp
    have hL : D2.map (fun t => pickMin {a1, t}) + D1.map (fun t => pickMin {a2, t}) =
        Multiset.replicate D2.card {a1} + Multiset.replicate D1.card {a2} := by
      rw [Multiset.map_congr rfl hpick_D2, Multiset.map_congr rfl hpick_D1, Multiset.map_const', Multiset.map_const']
    have hR : E2.map (fun t => pickMin {b1, t}) + E1.map (fun t => pickMin {b2, t}) =
        Multiset.replicate E2.card {b1} + Multiset.replicate E1.card {b2} := by
      rw [Multiset.map_congr rfl hpick_E2, Multiset.map_congr rfl hpick_E1, Multiset.map_const', Multiset.map_const']
    rw [hL, hR] at hsupp
    have ha1_mem : ({a1} : Multiset RType) ∈ Multiset.replicate E2.card {b1} + Multiset.replicate E1.card {b2} :=
      hsupp ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    have ha2_mem : ({a2} : Multiset RType) ∈ Multiset.replicate E2.card {b1} + Multiset.replicate E1.card {b2} :=
      hsupp ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    have hb1_mem : ({b1} : Multiset RType) ∈ Multiset.replicate D2.card {a1} + Multiset.replicate D1.card {a2} :=
      hsupp.symm ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    have hb2_mem : ({b2} : Multiset RType) ∈ Multiset.replicate D2.card {a1} + Multiset.replicate D1.card {a2} :=
      hsupp.symm ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.singleton_inj] at ha1_mem ha2_mem hb1_mem hb2_mem
    rcases ha1_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases ha2_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rcases hb2_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · rfl
    · rw [Multiset.pair_comm]
    · rcases hb1_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  · -- stemR a1 < stemR a2, so stemR b1 < stemR b2 too
    have ha_lt : stemR a1 < stemR a2 := by omega
    have hb_lt : stemR b1 < stemR b2 := by
      by_contra hnot
      have hbeq : stemR b1 = stemR b2 := by omega
      obtain ⟨t1, ht1⟩ := Multiset.card_pos_iff_exists_mem.mp hD1_ne
      have hmem : ({a2, t1} : Multiset RType) ∈ E2.map (fun t => ({b1, t} : Multiset RType)) +
          E1.map (fun t => ({b2, t} : Multiset RType)) :=
        hdeck ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨t1, ht1, rfl⟩))
      have hno : pickMin {a2, t1} = 0 := by
        have h1 : stemR a2 ≠ stemR a1 := ha_lt.ne'
        have h2 : stemR t1 ≠ stemR a1 := (hD1_strict t1 ht1).ne'
        simp [pickMin, h1, h2]
      rcases Multiset.mem_add.mp hmem with hm | hm
      · obtain ⟨s, hs, heq⟩ := Multiset.mem_map.mp hm
        rw [← heq, hpick_E2 s hs] at hno; simp at hno
      · obtain ⟨s, hs, heq⟩ := Multiset.mem_map.mp hm
        rw [← heq, hpick1 b2 s (hbeq.symm.trans hs1_eq.symm) (hE1_strict s hs).ne'] at hno
        simp at hno
    -- Filter pairs with pickMin ≠ 0 vs pickMin = 0
    have hfilt1 := congrArg (Multiset.filter fun p => pickMin p ≠ 0) hdeck
    have hfilt0 := congrArg (Multiset.filter fun p => pickMin p = 0) hdeck
    have hD2_nz : ∀ p ∈ D2.map (fun t => ({a1, t} : Multiset RType)), pickMin p ≠ 0 := fun p hp => by
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hp; rw [hpick_D2 t ht]; simp
    have hD1_z : ∀ p ∈ D1.map (fun t => ({a2, t} : Multiset RType)), pickMin p = 0 := fun p hp => by
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hp
      simp [pickMin, ha_lt.ne', (hD1_strict t ht).ne']
    have hE2_nz : ∀ p ∈ E2.map (fun t => ({b1, t} : Multiset RType)), pickMin p ≠ 0 := fun p hp => by
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hp; rw [hpick_E2 t ht]; simp
    have hE1_z : ∀ p ∈ E1.map (fun t => ({b2, t} : Multiset RType)), pickMin p = 0 := fun p hp => by
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hp
      simp [pickMin, (hs1_eq.symm ▸ hb_lt).ne', (hE1_strict t ht).ne']
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hD2_nz,
      Multiset.filter_eq_nil.mpr (fun p hp => not_not.mpr (hD1_z p hp)), add_zero,
      Multiset.filter_add, Multiset.filter_eq_self.mpr hE2_nz,
      Multiset.filter_eq_nil.mpr (fun p hp => not_not.mpr (hE1_z p hp)), add_zero] at hfilt1
    rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr hD2_nz, zero_add,
      Multiset.filter_eq_self.mpr hD1_z,
      Multiset.filter_add, Multiset.filter_eq_nil.mpr hE2_nz, zero_add,
      Multiset.filter_eq_self.mpr hE1_z] at hfilt0
    -- From hfilt1: a1 = b1
    have ha1_eq_b1 : a1 = b1 := by
      have hmem : ({a1, t2} : Multiset RType) ∈ E2.map (fun t => ({b1, t} : Multiset RType)) :=
        hfilt1 ▸ Multiset.mem_map.mpr ⟨t2, ht2, rfl⟩
      obtain ⟨s, hs, heq⟩ := Multiset.mem_map.mp hmem
      have hp := congrArg pickMin heq
      rw [hpick_E2 s hs, hpick_D2 t2 ht2, Multiset.singleton_inj] at hp
      exact hp.symm
    subst ha1_eq_b1
    -- From hD_eq: D1 = E1, then cancel D1 in hfilt0.join to get a2 = b2!
    have hD1_eq_E1 : D1 = E1 := hD_eq (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) rfl
    subst hD1_eq_E1
    have hjoin := congrArg Multiset.join hfilt0
    have hjoin_eq : ∀ (x : RType) (M : Multiset RType),
        (M.map fun t => ({x, t} : Multiset RType)).join = Multiset.replicate M.card x + M := fun x M => by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons t M ih =>
        simp only [Multiset.map_cons, Multiset.join_cons, ih, Multiset.card_cons, Multiset.replicate_succ]
        change x ::ₘ (t ::ₘ 0) + (Multiset.replicate M.card x + M) = x ::ₘ Multiset.replicate M.card x + (t ::ₘ M)
        simp only [Multiset.cons_add, Multiset.zero_add, Multiset.add_cons]
        rw [Multiset.cons_swap]
    rw [hjoin_eq a2 D1, hjoin_eq b2 D1] at hjoin
    have ha2_eq_b2 := multiset_pair_sum_cancel hD1_ne hjoin
    rw [ha2_eq_b2]

/- ### Section 10: Branch-leaf decomposition and the four centroid cases -/

private lemma degree_sideSet_eq {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {c w u : V} (hcw : T.Adj c w) (hu : u ∈ sideSet T c w) (huw : u ≠ w)
    {inst : Fintype ((T.induce (sideSet T c w : Set V)).neighborSet ⟨u, hu⟩)} :
    @SimpleGraph.degree _ (T.induce (sideSet T c w : Set V)) ⟨u, hu⟩ inst = T.degree u := by
  rw [Subsingleton.elim inst inferInstance]
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => y.1)
    (fun y hy => nb_mem (show T.Adj u y.1 from (SimpleGraph.mem_neighborFinset (T.induce (sideSet T c w : Set V)) ⟨u, hu⟩ y).mp hy))
    (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ?_)
  have huz : T.Adj u z := mem_nb hz
  have hz_in : z ∈ sideSet T c w := by
    by_contra hnot
    have hzu := (mem_union.mp (sideSet_union hT hcw ▸ mem_univ z)).resolve_left hnot
    exact huw (no_cross_edge hT hcw hu hzu huz).1
  exact ⟨⟨z, hz_in⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr huz, rfl⟩

private lemma degree_root_sideSet {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {c w : V} (hcw : T.Adj c w)
    {inst : Fintype ((T.induce (sideSet T c w : Set V)).neighborSet ⟨w, self_mem_sideSet hT hcw⟩)} :
    @SimpleGraph.degree _ (T.induce (sideSet T c w : Set V)) ⟨w, self_mem_sideSet hT hcw⟩ inst + 1 = T.degree w := by
  rw [Subsingleton.elim inst inferInstance]
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let Ts := T.induce (sideSet T c w : Set V)
  have heq : T.neighborFinset w = insert c ((Ts.neighborFinset ⟨w, self_mem_sideSet hT hcw⟩).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    ext z; simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hwz
      by_cases hzc : z = c
      · exact Or.inl hzc
      · right
        have hz_in : z ∈ sideSet T c w := by
          by_contra hnot
          have hzu := (mem_union.mp (sideSet_union hT hcw ▸ mem_univ z)).resolve_left hnot
          exact hzc (no_cross_edge hT hcw (self_mem_sideSet hT hcw) hzu hwz).2
        exact ⟨⟨z, hz_in⟩, hwz, rfl⟩
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact hcw.symm
      · exact hy
  have hc_not : c ∉ (Ts.neighborFinset ⟨w, self_mem_sideSet hT hcw⟩).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro y _ hyc; have hy' := y.2; rw [hyc] at hy'; exact other_notMem_sideSet hT hcw hy'
  rw [heq, card_insert_of_notMem hc_not, card_map]

private lemma leaf_in_sideSet_iff {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {c w u : V} (hcw : T.Adj c w) (hu : u ∈ sideSet T c w) :
    T.degree u = 1 ↔ (u = w ∧ (sideSet T c w).card = 1) ∨
      (u ≠ w ∧ (T.induce (sideSet T c w : Set V)).degree ⟨u, hu⟩ = 1) := by
  let Ts := T.induce (sideSet T c w : Set V)
  have hTs : Ts.IsTree := sideSet_isTree hT hcw
  by_cases huw : u = w
  · subst huw
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    have hdeg : Ts.degree ⟨u, hu⟩ + 1 = T.degree u := degree_root_sideSet hT hcw
    constructor
    · intro h1
      have hd0 : Ts.degree ⟨u, hu⟩ = 0 := by omega
      by_contra hne
      have hge2 : 2 ≤ (sideSet T c u).card := by
        have hpos : 0 < (sideSet T c u).card := card_pos.mpr ⟨u, hu⟩; omega
      obtain ⟨z, hz, hzu⟩ := Finset.exists_mem_ne (by omega : 1 < (sideSet T c u).card) u
      obtain ⟨p, _⟩ := hTs.connected.exists_isPath ⟨u, hu⟩ ⟨z, hz⟩
      cases p with
      | nil => exact hzu rfl
      | @cons _ y _ huy _ =>
        have : y ∈ Ts.neighborFinset ⟨u, hu⟩ := nb_mem huy
        have hpos' : 0 < Ts.degree ⟨u, hu⟩ := by rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨y, this⟩
        omega
    · intro hcard
      have hd0 : Ts.degree ⟨u, hu⟩ = 0 := by
        rw [← card_neighborFinset_eq_degree, card_eq_zero]
        ext y; simp only [SimpleGraph.mem_neighborFinset, notMem_empty, iff_false]
        intro hy
        have hsub : ({u, y.1} : Finset V) ⊆ sideSet T c u := fun t ht => by
          simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl; exact hu; exact y.2
        have hne : u ≠ y.1 := SimpleGraph.Adj.ne hy
        have := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hne]), card_singleton] at this; omega
      omega
  · simp only [huw, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    rw [← degree_sideSet_eq hT hcw hu huw]

private lemma exists_leaf_in_sideSet {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {c w : V} (hcw : T.Adj c w) : ∃ u ∈ sideSet T c w, T.degree u = 1 := by
  by_cases h1 : (sideSet T c w).card = 1
  · exact ⟨w, self_mem_sideSet hT hcw, (leaf_in_sideSet_iff hT hcw (self_mem_sideSet hT hcw)).mpr (Or.inl ⟨rfl, h1⟩)⟩
  · have hpos : 0 < (sideSet T c w).card := card_pos.mpr ⟨w, self_mem_sideSet hT hcw⟩
    have hTs := sideSet_isTree hT hcw
    have hcard_coe : Fintype.card ↑(sideSet T c w : Set V) = (sideSet T c w).card := by
      simp [Fintype.card_coe]
    have : Nontrivial ↑(sideSet T c w : Set V) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab, hda, hdb⟩ := hTs.exists_ne_and_degree_eq_one
    by_cases haw : a.1 = w
    · have hbw : b.1 ≠ w := fun h => hab (Subtype.ext (haw.trans h.symm))
      exact ⟨b.1, b.2, (leaf_in_sideSet_iff hT hcw b.2).mpr (Or.inr ⟨hbw, hdb⟩)⟩
    · exact ⟨a.1, a.2, (leaf_in_sideSet_iff hT hcw a.2).mpr (Or.inr ⟨haw, hda⟩)⟩

private lemma exists_nonRootLeaf_of_two_le {α : Type*} [Fintype α] {G : SimpleGraph α} (hG : G.IsTree)
    (h2 : 2 ≤ Fintype.card α) (r : α) : (nonRootLeaves G r).Nonempty := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab, hda, hdb⟩ := hG.exists_ne_and_degree_eq_one
  by_cases har : a = r
  · exact ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hab (har.trans h.symm), mem_univ _⟩, hdb⟩⟩
  · exact ⟨a, mem_filter.mpr ⟨mem_erase.mpr ⟨har, mem_univ _⟩, hda⟩⟩

private lemma rIso_sideSet_leaf_in {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {c w u : V} (hcw : T.Adj c w) (hu : T.degree u = 1) (hu_in : u ∈ sideSet T c w) (huw : u ≠ w) :
    let T' := T.induce {u}ᶜ
    let hT' : T'.IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hu, hT.isAcyclic.induce _⟩
    let c' : ↑({u}ᶜ : Set V) := ⟨c, fun h => other_notMem_sideSet hT hcw (h ▸ hu_in)⟩
    let w' : ↑({u}ᶜ : Set V) := ⟨w, huw.symm⟩
    toRType (T'.induce (sideSet T' c' w' : Set ↑({u}ᶜ : Set V))) ⟨w', self_mem_sideSet hT' hcw⟩ =
    toRType ((T.induce (sideSet T c w : Set V)).induce ({⟨u, hu_in⟩}ᶜ : Set ↑(sideSet T c w : Set V)))
      ⟨⟨w, self_mem_sideSet hT hcw⟩, fun h => huw (congrArg Subtype.val h).symm⟩ := by
  intro T' hT' c' w'
  rw [toRType_eq_iff]
  have hmem : ∀ z : ↑({u}ᶜ : Set V), z ∈ sideSet T' c' w' → z.1 ∈ sideSet T c w := fun z hz => by
    rw [sideSet_induce_leaf hT hu c' w'] at hz; exact (mem_filter.mp hz).2
  refine ⟨⟨⟨fun x => ⟨⟨x.1.1, hmem x.1 (Finset.mem_coe.mp x.2)⟩, fun h => x.1.2 (congrArg Subtype.val h)⟩,
    fun y => ⟨⟨y.1.1, fun h => y.2 (Subtype.ext h)⟩, by
      change (⟨y.1.1, _⟩ : ↑({u}ᶜ : Set V)) ∈ sideSet T' c' w'
      rw [sideSet_induce_leaf hT hu c' w']; exact mem_filter.mpr ⟨mem_univ _, Finset.mem_coe.mp y.1.2⟩⟩,
    fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩, rfl⟩

private def branchLeafCountVal {α : Type*} [Fintype α] (G : SimpleGraph α) (r : α) : ℕ :=
  if Fintype.card α = 1 then 1 else (nonRootLeaves G r).card

private lemma branchLeafCountVal_congr {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {a : α} {H : SimpleGraph β} {b : β} (h : rIso G a H b) :
    branchLeafCountVal G a = branchLeafCountVal H b := by
  obtain ⟨φ, hφ⟩ := h
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr φ.toEquiv
  have hld : (nonRootLeaves G a).card = (nonRootLeaves H b).card := by
    have := congrArg Multiset.card (leafDelTypes_congr ⟨φ, hφ⟩)
    simpa [leafDelTypes] using this
  simp [branchLeafCountVal, hcard, hld]

private def branchLeafCountR (t : RType) : ℕ :=
  Quotient.liftOn t.2 (fun x => branchLeafCountVal x.1 x.2) (fun _ _ h => branchLeafCountVal_congr h)

private lemma branchLeafCountR_toRType {α : Type*} [Fintype α] (G : SimpleGraph α) (r : α) :
    branchLeafCountR (toRType G r) = branchLeafCountVal G r := by
  simp only [branchLeafCountR, toRType, mkRType, Quotient.liftOn_mk]
  exact branchLeafCountVal_congr ⟨(Iso.map (Fintype.equivFin α) G).symm, by simp [Iso.map]⟩

private def leafDelTypesR (t : RType) : Multiset RType :=
  Quotient.liftOn t.2 (fun x => leafDelTypes x.1 x.2) (fun _ _ h => leafDelTypes_congr h)

private lemma leafDelTypesR_toRType {α : Type*} [Fintype α] (G : SimpleGraph α) (r : α) :
    leafDelTypesR (toRType G r) = leafDelTypes G r := by
  simp only [leafDelTypesR, toRType, mkRType, Quotient.liftOn_mk]
  exact leafDelTypes_congr ⟨(Iso.map (Fintype.equivFin α) G).symm, by simp [Iso.map]⟩

private lemma leafDelTypesR_mem_fst {b t : RType} (ht : t ∈ leafDelTypesR b) : t.1 + 1 = b.1 := by
  rcases b with ⟨k, q⟩
  induction q using Quotient.ind with
  | _ x =>
    simp only [leafDelTypesR, Quotient.liftOn_mk, leafDelTypes, Multiset.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    have hu' : u ∈ nonRootLeaves x.1 x.2 := hu
    simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true] at hu'
    have hxu : x.2 ≠ u := hu'.1.symm
    simp only [dif_pos hxu, toRType_fst]
    rw [card_compl_singleton, Fintype.card_fin]
    have : 0 < k := Fin.pos u
    omega

private lemma leaves_inter_sideSet_card {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {c w : V} (hcw : T.Adj c w) :
    ((univ.filter fun u => T.degree u = 1) ∩ sideSet T c w).card =
    branchLeafCountR (toRType (T.induce (sideSet T c w : Set V)) ⟨w, self_mem_sideSet hT hcw⟩) := by
  rw [branchLeafCountR_toRType, branchLeafCountVal]
  have hcard_coe : Fintype.card ↑(sideSet T c w : Set V) = (sideSet T c w).card := by simp [Fintype.card_coe]
  rw [hcard_coe]
  by_cases h1 : (sideSet T c w).card = 1
  · rw [if_pos h1]
    have hsub : (univ.filter fun u => T.degree u = 1) ∩ sideSet T c w = {w} := by
      ext u; simp only [mem_inter, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨_, hu⟩
        exact Finset.card_le_one.mp h1.le u hu w (self_mem_sideSet hT hcw)
      · rintro rfl
        exact ⟨(leaf_in_sideSet_iff hT hcw (self_mem_sideSet hT hcw)).mpr (Or.inl ⟨rfl, h1⟩),
          self_mem_sideSet hT hcw⟩
    rw [hsub, card_singleton]
  · rw [if_neg h1]
    refine Finset.card_bij (fun u hu => ⟨u, (mem_inter.mp hu).2⟩) ?_
      (fun _ _ _ _ h => congrArg Subtype.val h) ?_
    · intro u hu
      obtain ⟨hdu, hus⟩ := mem_inter.mp hu
      have hdu1 : T.degree u = 1 := (mem_filter.mp hdu).2
      have hiff := (leaf_in_sideSet_iff hT hcw hus).mp hdu1
      rcases hiff with ⟨_, hc1⟩ | ⟨huw, hds⟩
      · exact absurd hc1 h1
      · simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true]
        exact ⟨fun h => huw (congrArg Subtype.val h), hds⟩
    · intro x hx
      simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true] at hx
      have hne : x.1 ≠ w := fun h => hx.1 (Subtype.ext h)
      have hdu : T.degree x.1 = 1 := (leaf_in_sideSet_iff hT hcw x.2).mpr (Or.inr ⟨hne, hx.2⟩)
      exact ⟨x.1, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdu⟩, x.2⟩, rfl⟩

private lemma branches_erase_eq {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {c w0 : V} (hw0 : w0 ∈ T.neighborFinset c) :
    branches T c =
      toRType (T.induce (sideSet T c w0 : Set V)) ⟨w0, self_mem_sideSet hT (mem_nb hw0)⟩ ::ₘ
      ((T.neighborFinset c).erase w0).val.map (fun w =>
        if _h : T.Adj c w then
          if hm : w ∈ sideSet T c w then toRType (T.induce (sideSet T c w : Set V)) ⟨w, hm⟩
          else toRType (⊥ : SimpleGraph (Fin 1)) 0
        else toRType (⊥ : SimpleGraph (Fin 1)) 0) := by
  rw [branches]
  have h1 : (T.neighborFinset c).val = w0 ::ₘ ((T.neighborFinset c).erase w0).val := by
    have := Finset.insert_erase hw0
    conv_lhs => rw [← this]
    exact Finset.insert_val_of_notMem (Finset.notMem_erase _ _)
  conv_lhs => rw [h1]
  rw [Multiset.map_cons]
  have hadj := mem_nb hw0
  simp only [dif_pos hadj, dif_pos (self_mem_sideSet hT hadj)]

private lemma branches_leaf_del_eq {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {c w0 u : V} (hw0 : w0 ∈ T.neighborFinset c) (hdu : T.degree u = 1) (hu_in : u ∈ sideSet T c w0) :
    let hcu : c ≠ u := fun h => other_notMem_sideSet hT (mem_nb hw0) (h ▸ hu_in)
    let rest := ((T.neighborFinset c).erase w0).val.map (fun w =>
      if _h : T.Adj c w then
        if hm : w ∈ sideSet T c w then toRType (T.induce (sideSet T c w : Set V)) ⟨w, hm⟩
        else toRType (⊥ : SimpleGraph (Fin 1)) 0
      else toRType (⊥ : SimpleGraph (Fin 1)) 0)
    branches (T.induce {u}ᶜ) ⟨c, hcu⟩ =
      if huw : u = w0 then rest
      else toRType ((T.induce (sideSet T c w0 : Set V)).induce ({⟨u, hu_in⟩}ᶜ : Set ↑(sideSet T c w0 : Set V)))
        ⟨⟨w0, self_mem_sideSet hT (mem_nb hw0)⟩, fun h => huw (congrArg Subtype.val h).symm⟩ ::ₘ rest := by
  intro hcu rest
  let T' := T.induce {u}ᶜ
  have hT' : T'.IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdu, hT.isAcyclic.induce _⟩
  let c' : ↑({u}ᶜ : Set V) := ⟨c, hcu⟩
  have hnb_out : ∀ w ∈ (T.neighborFinset c).erase w0, w ≠ u := fun w hw heq => by
    have hne : w ≠ w0 := (mem_erase.mp hw).1
    exact disjoint_left.mp (sideSet_disjoint_of_ne hT (mem_nb (mem_erase.mp hw).2) (mem_nb hw0) hne)
      (self_mem_sideSet hT (mem_nb (mem_erase.mp hw).2)) (heq ▸ hu_in)
  have hrest_eq : (((T.neighborFinset c).erase w0).val.map (fun w =>
      if hw : w ≠ u then
        let w' : ↑({u}ᶜ : Set V) := ⟨w, hw⟩
        if _h : T'.Adj c' w' then
          if hm : w' ∈ sideSet T' c' w' then toRType (T'.induce (sideSet T' c' w' : Set _)) ⟨w', hm⟩
          else toRType (⊥ : SimpleGraph (Fin 1)) 0
        else toRType (⊥ : SimpleGraph (Fin 1)) 0
      else toRType (⊥ : SimpleGraph (Fin 1)) 0)) = rest := by
    refine Multiset.map_congr rfl fun w hw => ?_
    have hwu := hnb_out w hw
    have hcw : T.Adj c w := mem_nb (mem_erase.mp hw).2
    have hne : w ≠ w0 := (mem_erase.mp hw).1
    have hunot : u ∉ sideSet T c w := disjoint_left.mp (sideSet_disjoint_of_ne hT (mem_nb hw0) hcw hne.symm) hu_in
    simp only [dif_pos hwu, dif_pos (show T'.Adj c' ⟨w, hwu⟩ from hcw),
      dif_pos (self_mem_sideSet hT' (show T'.Adj c' ⟨w, hwu⟩ from hcw)),
      dif_pos hcw, dif_pos (self_mem_sideSet hT hcw)]
    exact rIso_sideSet_leaf_out hT hdu c' ⟨w, hwu⟩ hcw hunot
  by_cases huw : u = w0
  · rw [dif_pos huw, ← hrest_eq, branches]
    have hnb' : (T'.neighborFinset c').val.map Subtype.val = ((T.neighborFinset c).erase w0).val := by
      have : (T'.neighborFinset c').map ⟨Subtype.val, Subtype.val_injective⟩ = (T.neighborFinset c).erase w0 := by
        ext x; simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk, mem_erase]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨fun h => y.2 (h.trans huw.symm), hy⟩
        · rintro ⟨hxw0, hcx⟩; exact ⟨⟨x, fun h => hxw0 (h.trans huw)⟩, hcx, rfl⟩
      rw [← this]; rfl
    rw [← hnb', Multiset.map_map]
    refine Multiset.map_congr rfl fun w hw => ?_
    rcases w with ⟨w, hw_ne⟩
    have hcw' : T'.Adj c' ⟨w, hw_ne⟩ := mem_nb (G := T') hw
    dsimp only [Function.comp_apply, T', c']
    rw [dif_pos (show w ≠ u from hw_ne), dif_pos hcw', dif_pos (self_mem_sideSet hT' hcw'),
      dif_pos hcw', dif_pos (self_mem_sideSet hT' hcw')]
  · rw [dif_neg huw]
    let w0' : ↑({u}ᶜ : Set V) := ⟨w0, Ne.symm huw⟩
    have hw0' : w0' ∈ T'.neighborFinset c' := nb_mem (G := T') (show T'.Adj c' w0' from mem_nb (G := T) hw0)
    rw [branches_erase_eq hT' hw0']
    congr 1
    · exact rIso_sideSet_leaf_in hT (mem_nb hw0) hdu hu_in huw
    · rw [← hrest_eq]
      have hnb' : ((T'.neighborFinset c').erase w0').val.map Subtype.val = ((T.neighborFinset c).erase w0).val := by
        have : ((T'.neighborFinset c').erase w0').map ⟨Subtype.val, Subtype.val_injective⟩ = (T.neighborFinset c).erase w0 := by
          ext x; simp only [mem_map, mem_erase, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨y, ⟨hyw0, hcy⟩, rfl⟩; exact ⟨fun h => hyw0 (Subtype.ext h), hcy⟩
          · rintro ⟨hxw0, hcx⟩
            have hxu : x ≠ u := hnb_out x (mem_erase.mpr ⟨hxw0, nb_mem hcx⟩)
            exact ⟨⟨x, hxu⟩, ⟨fun h => hxw0 (congrArg Subtype.val h), hcx⟩, rfl⟩
        rw [← this]; rfl
      conv_rhs => rw [← hnb', Multiset.map_map]
      refine Multiset.map_congr (by congr 1; ext; simp) fun w hw => ?_
      rcases w with ⟨w, hw_ne⟩
      have hcw' : T'.Adj c' ⟨w, hw_ne⟩ := mem_nb (G := T') (mem_erase.mp hw).2
      simp only [Function.comp_apply, dif_pos (show w ≠ u from hw_ne), dif_pos hcw',
        dif_pos (self_mem_sideSet hT' hcw')]

private lemma strict_cent_leaf {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree) (x : α)
    (hs : ∀ w ∈ T.neighborFinset x, 2 * (sideSet T x w).card < Fintype.card α - 1)
    {u : α} (hu : T.degree u = 1) :
    ∃ hux : x ≠ u, IsCentroid (T.induce {u}ᶜ) ⟨x, hux⟩ ∧
      ∀ z : ↑({u}ᶜ : Set α), IsCentroid (T.induce {u}ᶜ) z → z = ⟨x, hux⟩ := by
  have hux : x ≠ u := fun h => by
    subst h; have hsum := sum_sideSet_cards hT x
    have hnb := card_neighborFinset_eq_degree (G := T) (v := x); rw [hu] at hnb
    obtain ⟨w, hw⟩ := card_eq_one.mp hnb
    rw [hw, sum_singleton] at hsum; have := hs w (hw ▸ mem_singleton_self w); omega
  have hT' : (T.induce {u}ᶜ).IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hu, hT.isAcyclic.induce _⟩
  have hcard' : Fintype.card ↑({u}ᶜ : Set α) = Fintype.card α - 1 := by
    change Fintype.card {y : α // ¬ y = u} = Fintype.card α - 1
    rw [Fintype.card_subtype_compl, show Fintype.card {y : α // y = u} = 1 from Fintype.card_unique]
  have hlt : ∀ w ∈ (T.induce {u}ᶜ).neighborFinset ⟨x, hux⟩,
      2 * (sideSet (T.induce {u}ᶜ) ⟨x, hux⟩ w).card < Fintype.card ↑({u}ᶜ : Set α) := fun w hw => by
    have hsub : (sideSet (T.induce {u}ᶜ) ⟨x, hux⟩ w).card ≤ (sideSet T x w.1).card := by
      rw [sideSet_induce_leaf hT hu]
      exact Finset.card_le_card_of_injOn Subtype.val (fun _ hz => (mem_filter.mp hz).2) (fun _ _ _ _ h => Subtype.ext h)
    have := hs w.1 (nb_mem (mem_nb (G := T.induce {u}ᶜ) hw))
    omega
  refine ⟨hux, fun w hw => (hlt w hw).le, fun z hz => ?_⟩
  by_contra hne
  have ⟨hadj, heq⟩ := centroid_adj_or_eq hT' (fun w hw => (hlt w hw).le) hz (Ne.symm hne)
  exact (hlt z (nb_mem hadj)).ne heq

private lemma strict_leaf_join_count {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree) (x : α)
    (hdeg : 2 ≤ T.degree x) (t : RType) :
    let leaves := univ.filter fun u : α => T.degree u = 1
    Multiset.count t (leaves.val.map fun u =>
      if hu : x ≠ u then branches (T.induce {u}ᶜ) ⟨x, hu⟩ else 0).join +
    branchLeafCountR t * Multiset.count t (branches T x) =
    leaves.card * Multiset.count t (branches T x) +
    ((branches T x).map fun b => Multiset.count t (leafDelTypesR b)).sum := by
  intro leaves
  have hx_not : x ∉ leaves := fun hx => by
    have := (mem_filter.mp hx).2; omega
  -- Partition leaves by which branch w ∈ neighborFinset x they lie in
  have hpart : leaves = (T.neighborFinset x).biUnion (fun w => leaves ∩ sideSet T x w) := by
    ext u; simp only [mem_biUnion, mem_inter]
    constructor
    · intro hu
      have hux : u ≠ x := fun h => hx_not (h ▸ hu)
      have h1 := sideSet_biUnion hT x ▸ mem_univ u
      rcases mem_insert.mp h1 with rfl | h2
      · exact absurd rfl hux
      · obtain ⟨w, hw, huw⟩ := mem_biUnion.mp h2
        exact ⟨w, hw, hu, huw⟩
    · rintro ⟨_, _, hu, _⟩; exact hu
  have hpw : Set.PairwiseDisjoint (T.neighborFinset x : Set α) (fun w => leaves ∩ sideSet T x w) := fun w1 hw1 w2 hw2 hne =>
    Disjoint.mono inter_subset_right inter_subset_right (sideSet_disjoint_of_ne hT (mem_nb hw1) (mem_nb hw2) hne)
  -- Express count in join as Finset sum over u ∈ leaves
  have hjoin_sum : ∀ (S : Finset α) (f : α → Multiset RType),
      Multiset.count t (S.val.map f).join = ∑ u ∈ S, Multiset.count t (f u) := fun S f => by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.cons_val, Multiset.map_cons, Multiset.join_cons, Multiset.count_add, Finset.sum_cons, ih]
  conv_lhs => rw [hjoin_sum, hpart, Finset.sum_biUnion hpw]
  have hbr_count : ∀ w0 (hw0 : w0 ∈ T.neighborFinset x),
      let bw0 := toRType (T.induce (sideSet T x w0 : Set α)) ⟨w0, self_mem_sideSet hT (mem_nb hw0)⟩
      ∑ u ∈ leaves ∩ sideSet T x w0,
        Multiset.count t (if hu : x ≠ u then branches (T.induce {u}ᶜ) ⟨x, hu⟩ else 0) +
        (leaves ∩ sideSet T x w0).card * (if bw0 = t then 1 else 0) =
      (leaves ∩ sideSet T x w0).card * Multiset.count t (branches T x) +
        Multiset.count t (leafDelTypes (T.induce (sideSet T x w0 : Set α)) ⟨w0, self_mem_sideSet hT (mem_nb hw0)⟩) := by
    intro w0 hw0 bw0
    have hxw0 := mem_nb hw0
    let rest := ((T.neighborFinset x).erase w0).val.map (fun w =>
      if _h : T.Adj x w then
        if hm : w ∈ sideSet T x w then toRType (T.induce (sideSet T x w : Set α)) ⟨w, hm⟩
        else toRType (⊥ : SimpleGraph (Fin 1)) 0
      else toRType (⊥ : SimpleGraph (Fin 1)) 0)
    have hbr_eq : branches T x = bw0 ::ₘ rest := branches_erase_eq hT hw0
    have hcnt_br : Multiset.count t (branches T x) = (if bw0 = t then 1 else 0) + Multiset.count t rest := by
      rw [hbr_eq, Multiset.count_cons, add_comm]
      by_cases h : bw0 = t
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (Ne.symm h), if_neg h]
    have hterm : ∀ u (hu : u ∈ leaves ∩ sideSet T x w0),
        Multiset.count t (if hx_u : x ≠ u then branches (T.induce {u}ᶜ) ⟨x, hx_u⟩ else 0) =
        Multiset.count t rest +
        if huw : u = w0 then 0
        else if toRType ((T.induce (sideSet T x w0 : Set α)).induce ({⟨u, (mem_inter.mp hu).2⟩}ᶜ : Set _))
          ⟨⟨w0, self_mem_sideSet hT hxw0⟩, fun h => huw (congrArg Subtype.val h).symm⟩ = t then 1 else 0 := fun u hu => by
      have hdu : T.degree u = 1 := (mem_filter.mp (mem_inter.mp hu).1).2
      have hu_in : u ∈ sideSet T x w0 := (mem_inter.mp hu).2
      have hxu : x ≠ u := fun h => other_notMem_sideSet hT hxw0 (h ▸ hu_in)
      rw [dif_pos hxu, branches_leaf_del_eq hT hw0 hdu hu_in]
      by_cases huw : u = w0
      · rw [dif_pos huw, dif_pos huw, add_zero]
      · rw [dif_neg huw, dif_neg huw, Multiset.count_cons]
        by_cases he : toRType ((T.induce (sideSet T x w0 : Set α)).induce ({⟨u, hu_in⟩}ᶜ : Set _))
            ⟨⟨w0, self_mem_sideSet hT hxw0⟩, fun h => huw (congrArg Subtype.val h).symm⟩ = t
        · rw [if_pos he.symm, if_pos he]
        · rw [if_neg (Ne.symm he), if_neg he]
    -- Compute the sum of the extra indicator term = Multiset.count t (leafDelTypes ...)
    have hld_sum : (∑ u ∈ (leaves ∩ sideSet T x w0).attach,
        if huw : u.1 = w0 then 0
        else if toRType ((T.induce (sideSet T x w0 : Set α)).induce ({⟨u.1, (mem_inter.mp u.2).2⟩}ᶜ : Set _))
          ⟨⟨w0, self_mem_sideSet hT hxw0⟩, fun h => huw (congrArg Subtype.val h).symm⟩ = t then 1 else 0) =
        Multiset.count t (leafDelTypes (T.induce (sideSet T x w0 : Set α)) ⟨w0, self_mem_sideSet hT hxw0⟩) := by
      let Ts := T.induce (sideSet T x w0 : Set α)
      let r0 : ↑(sideSet T x w0 : Set α) := ⟨w0, self_mem_sideSet hT hxw0⟩
      rw [leafDelTypes, Multiset.count_map]
      have hLHS : (∑ u ∈ (leaves ∩ sideSet T x w0).attach,
          if huw : u.1 = w0 then 0
          else if toRType (Ts.induce ({⟨u.1, (mem_inter.mp u.2).2⟩}ᶜ : Set _))
            ⟨r0, fun h => huw (congrArg Subtype.val h).symm⟩ = t then 1 else 0) =
          ((leaves ∩ sideSet T x w0).attach.filter fun u =>
            ∃ huw : u.1 ≠ w0, toRType (Ts.induce ({⟨u.1, (mem_inter.mp u.2).2⟩}ᶜ : Set _))
              ⟨r0, fun h => huw (congrArg Subtype.val h).symm⟩ = t).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases huw : u.1 = w0
        · simp [huw]
        · simp [huw]
      rw [hLHS, ← Finset.filter_val, Finset.card_val]
      refine Finset.card_bij (fun u hu => ⟨u.1, (mem_inter.mp u.2).2⟩) ?_
        (fun a _ b _ h => Subtype.ext (congrArg (fun z : ↑(sideSet T x w0 : Set α) => z.1) h)) ?_
      · intro u hu
        obtain ⟨huw, heq⟩ := (mem_filter.mp hu).2
        have hdu : T.degree u.1 = 1 := (mem_filter.mp (mem_inter.mp u.2).1).2
        have hds : Ts.degree ⟨u.1, (mem_inter.mp u.2).2⟩ = 1 := by
          rw [degree_sideSet_eq hT hxw0 (mem_inter.mp u.2).2 huw]; exact hdu
        have hne : r0 ≠ ⟨u.1, (mem_inter.mp u.2).2⟩ := fun h => huw (congrArg Subtype.val h).symm
        refine mem_filter.mpr ⟨?_, ?_⟩
        · simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true]; exact ⟨hne.symm, hds⟩
        · rw [dif_pos hne]; exact heq.symm.trans (toRType_fintype_eq _ _)
      · intro y hy
        rcases y with ⟨y1, y2⟩
        obtain ⟨hynrl, hteq⟩ := mem_filter.mp hy
        simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true] at hynrl
        have hne : r0 ≠ ⟨y1, y2⟩ := hynrl.1.symm
        have hyw0 : y1 ≠ w0 := fun h => hne (Subtype.ext h.symm)
        have hdu : T.degree y1 = 1 := by
          rw [← degree_sideSet_eq hT hxw0 y2 hyw0]; exact hynrl.2
        have hmem : y1 ∈ leaves ∩ sideSet T x w0 := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdu⟩, y2⟩
        rw [dif_pos hne] at hteq
        exact ⟨⟨y1, hmem⟩, mem_filter.mpr ⟨mem_attach _ _, ⟨hyw0, (hteq.trans (toRType_fintype_eq _ _)).symm⟩⟩, rfl⟩
    have hsum_eq : (∑ u ∈ leaves ∩ sideSet T x w0,
        Multiset.count t (if hu : x ≠ u then branches (T.induce {u}ᶜ) ⟨x, hu⟩ else 0)) =
        (leaves ∩ sideSet T x w0).card * Multiset.count t rest +
        Multiset.count t (leafDelTypes (T.induce (sideSet T x w0 : Set α)) ⟨w0, self_mem_sideSet hT hxw0⟩) := by
      rw [← Finset.sum_attach (leaves ∩ sideSet T x w0), ← hld_sum]
      calc ∑ u ∈ (leaves ∩ sideSet T x w0).attach,
            Multiset.count t (if hu : x ≠ u.1 then branches (T.induce {u.1}ᶜ) ⟨x, hu⟩ else 0)
          = ∑ u ∈ (leaves ∩ sideSet T x w0).attach, (Multiset.count t rest +
              if huw : u.1 = w0 then 0
              else if toRType ((T.induce (sideSet T x w0 : Set α)).induce ({⟨u.1, (mem_inter.mp u.2).2⟩}ᶜ : Set _))
                ⟨⟨w0, self_mem_sideSet hT hxw0⟩, fun h => huw (congrArg Subtype.val h).symm⟩ = t then 1 else 0) :=
            Finset.sum_congr rfl fun u _ => hterm u.1 u.2
        _ = (leaves ∩ sideSet T x w0).card * Multiset.count t rest + _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, smul_eq_mul]
    rw [hsum_eq, hcnt_br]; ring
  -- Rewrite the three remaining sums in terms of branches T x
  have hS1 : (∑ w0 ∈ T.neighborFinset x, (leaves ∩ sideSet T x w0).card) = leaves.card := by
    rw [← Finset.card_biUnion hpw, ← hpart]
  have hS2 : (∑ w0 ∈ (T.neighborFinset x).attach,
      (leaves ∩ sideSet T x w0.1).card *
        (if toRType (T.induce (sideSet T x w0.1 : Set α)) ⟨w0.1, self_mem_sideSet hT (mem_nb w0.2)⟩ = t then 1 else 0)) =
      branchLeafCountR t * Multiset.count t (branches T x) := by
    have h1 : ∀ w0 ∈ (T.neighborFinset x).attach,
        (leaves ∩ sideSet T x w0.1).card *
          (if toRType (T.induce (sideSet T x w0.1 : Set α)) ⟨w0.1, self_mem_sideSet hT (mem_nb w0.2)⟩ = t then 1 else 0) =
        branchLeafCountR t *
          (if toRType (T.induce (sideSet T x w0.1 : Set α)) ⟨w0.1, self_mem_sideSet hT (mem_nb w0.2)⟩ = t then 1 else 0) := by
      intro w0 _
      rw [leaves_inter_sideSet_card hT (mem_nb w0.2)]
      split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    rw [branches_eq_map hT, Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.card_filter]
    refine Finset.sum_congr rfl fun w0 _ => ?_
    by_cases h : toRType (T.induce (sideSet T x w0.1 : Set α)) ⟨w0.1, self_mem_sideSet hT (mem_nb w0.2)⟩ = t
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  have hS3 : (∑ w0 ∈ (T.neighborFinset x).attach,
      Multiset.count t (leafDelTypes (T.induce (sideSet T x w0.1 : Set α)) ⟨w0.1, self_mem_sideSet hT (mem_nb w0.2)⟩)) =
      ((branches T x).map fun b => Multiset.count t (leafDelTypesR b)).sum := by
    rw [branches_eq_map hT, Multiset.map_map]
    have haux : ∀ (S : Finset {w // w ∈ T.neighborFinset x}) (f : {w // w ∈ T.neighborFinset x} → ℕ),
        (S.val.map f).sum = ∑ a ∈ S, f a := fun _ _ => rfl
    rw [haux]
    refine Finset.sum_congr rfl fun w0 _ => ?_
    simp only [Function.comp_apply, leafDelTypesR_toRType]
  have hsum_all' : (∑ w0 ∈ (T.neighborFinset x).attach,
      ∑ u ∈ leaves ∩ sideSet T x w0.1,
        Multiset.count t (if hu : x ≠ u then branches (T.induce {u}ᶜ) ⟨x, hu⟩ else 0)) +
      (∑ w0 ∈ (T.neighborFinset x).attach, (leaves ∩ sideSet T x w0.1).card *
        (if toRType (T.induce (sideSet T x w0.1 : Set α)) ⟨w0.1, self_mem_sideSet hT (mem_nb w0.2)⟩ = t then 1 else 0)) =
      (∑ w0 ∈ (T.neighborFinset x).attach, (leaves ∩ sideSet T x w0.1).card * Multiset.count t (branches T x)) +
      (∑ w0 ∈ (T.neighborFinset x).attach,
        Multiset.count t (leafDelTypes (T.induce (sideSet T x w0.1 : Set α)) ⟨w0.1, self_mem_sideSet hT (mem_nb w0.2)⟩)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w0 _ => hbr_count w0.1 w0.2
  have hA1 : (∑ w0 ∈ (T.neighborFinset x).attach,
      ∑ u ∈ leaves ∩ sideSet T x w0.1,
        Multiset.count t (if hu : x ≠ u then branches (T.induce {u}ᶜ) ⟨x, hu⟩ else 0)) =
      ∑ w0 ∈ T.neighborFinset x,
      ∑ u ∈ leaves ∩ sideSet T x w0,
        Multiset.count t (if hu : x ≠ u then branches (T.induce {u}ᶜ) ⟨x, hu⟩ else 0) :=
    Finset.sum_attach (T.neighborFinset x) (fun w0 => ∑ u ∈ leaves ∩ sideSet T x w0,
      Multiset.count t (if hu : x ≠ u then branches (T.induce {u}ᶜ) ⟨x, hu⟩ else 0))
  have hA2 : (∑ w0 ∈ (T.neighborFinset x).attach, (leaves ∩ sideSet T x w0.1).card * Multiset.count t (branches T x)) =
      ∑ w0 ∈ T.neighborFinset x, (leaves ∩ sideSet T x w0).card * Multiset.count t (branches T x) :=
    Finset.sum_attach (T.neighborFinset x) (fun w0 => (leaves ∩ sideSet T x w0).card * Multiset.count t (branches T x))
  rw [hA1, hA2, ← Finset.sum_mul, hS1, hS2, hS3] at hsum_all'
  exact hsum_all'

private lemma count_branches_eq_zero_of_card_le {α : Type*} [Fintype α] {T : SimpleGraph α}
    (hT : T.IsTree) (x : α) {t : RType} (hlt : Fintype.card α ≤ t.1) :
    Multiset.count t (branches T x) = 0 := by
  rw [Multiset.count_eq_zero, branches_eq_map hT]
  intro hm
  obtain ⟨⟨w, hw⟩, _, heq⟩ := Multiset.mem_map.mp hm
  have hf : t.1 = (sideSet T x w).card := by
    have := congrArg Sigma.fst heq; simpa [toRType_fst] using this.symm
  have hlt' : (sideSet T x w).card < Fintype.card α := by
    have hnot := other_notMem_sideSet hT (mem_nb hw)
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun (he : sideSet T x w = univ) => hnot (by rw [he]; exact mem_univ x))
    rwa [card_univ] at this
  omega

private lemma branchLeafCountR_lt_leaves {α : Type*} [Fintype α] {T : SimpleGraph α}
    (hT : T.IsTree) (x : α) (hd : 2 ≤ T.degree x) {t : RType} (ht_mem : t ∈ branches T x) :
    branchLeafCountR t < (univ.filter fun u : α => T.degree u = 1).card := by
  rw [branches_eq_map hT, Multiset.mem_map] at ht_mem
  obtain ⟨⟨w, hw⟩, _, heq⟩ := ht_mem
  rw [← heq, ← leaves_inter_sideSet_card hT (mem_nb hw)]
  have hne_ex : ∃ w2 ∈ T.neighborFinset x, w2 ≠ w := by
    have hc2 : 1 < (T.neighborFinset x).card := by rw [card_neighborFinset_eq_degree]; omega
    exact Finset.exists_mem_ne hc2 w
  obtain ⟨w2, hw2, hw2ne⟩ := hne_ex
  obtain ⟨u2, hu2_in, hu2_deg⟩ := exists_leaf_in_sideSet hT (mem_nb hw2)
  have hu2_not : u2 ∉ (univ.filter fun u : α => T.degree u = 1) ∩ sideSet T x w := fun hm =>
    disjoint_left.mp (sideSet_disjoint_of_ne hT (mem_nb hw2) (mem_nb hw) hw2ne) hu2_in (mem_inter.mp hm).2
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨inter_subset_left, fun h => hu2_not (h.symm ▸ mem_filter.mpr ⟨mem_univ _, hu2_deg⟩)⟩)

private lemma strict_unicentroidal {V W : Type*} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (σ : V ≃ W)
    (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (c : V) (hstrict : ∀ w ∈ G.neighborFinset c, 2 * (sideSet G c w).card < Fintype.card V - 1) :
    Nonempty (G ≃g H) := by
  have hVW : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  let d := σ c
  obtain ⟨φc⟩ := cards c
  have hsizes := card_sizes_eq_of_deck hG hH φc
  have hstrictH : ∀ w ∈ H.neighborFinset d, 2 * (sideSet H d w).card < Fintype.card W - 1 := fun w hw => by
    have hmem : (sideSet H d w).card ∈ (G.neighborFinset c).val.map (fun x => (sideSet G c x).card) :=
      hsizes ▸ Multiset.mem_map.mpr ⟨w, hw, rfl⟩
    obtain ⟨x, hx, heq⟩ := Multiset.mem_map.mp hmem
    rw [← heq, ← hVW]; exact hstrict x hx
  have hdeg_ge3 : 3 ≤ G.degree c := by
    by_contra hlt; push Not at hlt
    have hsum := sum_sideSet_cards hG c
    have hle : ∑ w ∈ G.neighborFinset c, 2 * (sideSet G c w).card ≤ (G.neighborFinset c).card * (Fintype.card V - 2) :=
      (sum_le_sum (g := fun _ => Fintype.card V - 2) fun w hw => by have := hstrict w hw; omega).trans_eq
        (by rw [sum_const, smul_eq_mul])
    rw [← mul_sum, card_neighborFinset_eq_degree] at hle
    have h2 : G.degree c * (Fintype.card V - 2) ≤ 2 * (Fintype.card V - 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hdegH_ge3 : 3 ≤ H.degree d := by rw [← degree_eq_of_deck hV σ cards c]; exact hdeg_ge3
  let leavesG := univ.filter fun u : V => G.degree u = 1
  let leavesH := univ.filter fun u : W => H.degree u = 1
  have hmap_leaves : leavesH = leavesG.map σ.toEmbedding := by
    ext w; simp only [leavesG, leavesH, mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun hd => ⟨σ.symm w, by rw [degree_eq_of_deck hV σ cards, Equiv.apply_symm_apply]; exact hd, Equiv.apply_symm_apply _ _⟩,
      fun ⟨v, hd, hv⟩ => hv ▸ (degree_eq_of_deck hV σ cards v).symm.trans hd⟩
  have hL_eq : leavesG.card = leavesH.card := by rw [hmap_leaves, card_map]
  have hleaves_sum : (leavesG.val.map fun u =>
      if hu : c ≠ u then branches (G.induce {u}ᶜ) ⟨c, hu⟩ else 0).join =
    (leavesH.val.map fun u =>
      if hu : d ≠ u then branches (H.induce {u}ᶜ) ⟨d, hu⟩ else 0).join := by
    have hmap : leavesH.val = leavesG.val.map σ := by rw [hmap_leaves]; rfl
    rw [hmap, Multiset.map_map]
    congr 1; refine Multiset.map_congr rfl fun u hu => ?_
    obtain ⟨φ⟩ := cards u
    have hdu : G.degree u = 1 := (mem_filter.mp hu).2
    have hdu' : H.degree (σ u) = 1 := (degree_eq_of_deck hV σ cards u).symm.trans hdu
    obtain ⟨hcu, hc_cent, _⟩ := strict_cent_leaf hG c hstrict hdu
    obtain ⟨hdu_ne, _, hd_uniq⟩ := strict_cent_leaf hH d hstrictH hdu'
    simp only [Function.comp_apply, dif_pos hcu, dif_pos hdu_ne]
    have hG' : (G.induce {u}ᶜ).IsTree := ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hdu, hG.isAcyclic.induce _⟩
    have hφc : IsCentroid (H.induce {σ u}ᶜ) (φ ⟨c, hcu⟩) := fun w hw => by
      have hw' : φ.symm w ∈ (G.induce {u}ᶜ).neighborFinset ⟨c, hcu⟩ := by
        have hadj := φ.symm.map_rel_iff.mpr (mem_nb hw)
        rw [φ.symm_apply_apply] at hadj
        exact nb_mem hadj
      have hcard : (sideSet (H.induce {σ u}ᶜ) (φ ⟨c, hcu⟩) w).card =
          (sideSet (G.induce {u}ᶜ) ⟨c, hcu⟩ (φ.symm w)).card := by
        rw [← Finset.card_map φ.toEquiv.toEmbedding, sideSet_map_iso φ, φ.apply_symm_apply]
      rw [hcard, ← Fintype.card_congr φ.toEquiv]; exact hc_cent _ hw'
    rw [branches_congr_iso hG' φ ⟨c, hcu⟩, hd_uniq _ hφc]
  -- Downward induction on m = Fintype.card V - k
  have hcount_eq : ∀ k : ℕ, ∀ t : RType, Fintype.card V ≤ t.1 + k →
      Multiset.count t (branches G c) = Multiset.count t (branches H d) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      rw [count_branches_eq_zero_of_card_le hG c (by omega),
        count_branches_eq_zero_of_card_le hH d (by omega)]
    | succ k ih =>
      intro t ht
      by_cases hbig : Fintype.card V ≤ t.1 + k
      · exact ih t hbig
      · have hfilt_eq : (branches G c).filter (fun b => b.1 = t.1 + 1) =
            (branches H d).filter (fun b => b.1 = t.1 + 1) := by
          ext b; simp only [Multiset.count_filter]
          split_ifs with hb
          · exact ih b (by omega)
          · rfl
        have hsum_ld_eq : ((branches G c).map fun b => Multiset.count t (leafDelTypesR b)).sum =
            ((branches H d).map fun b => Multiset.count t (leafDelTypesR b)).sum := by
          have hfilt_sum : ∀ M : Multiset RType,
              (M.map fun b => Multiset.count t (leafDelTypesR b)).sum =
              ((M.filter fun b => b.1 = t.1 + 1).map fun b => Multiset.count t (leafDelTypesR b)).sum := fun M => by
            induction M using Multiset.induction_on with
            | empty => simp
            | cons a s ihs =>
              by_cases ha : a.1 = t.1 + 1
              · rw [Multiset.filter_cons_of_pos (s := s) ha, Multiset.map_cons, Multiset.map_cons,
                  Multiset.sum_cons, Multiset.sum_cons, ihs]
              · have h0 : Multiset.count t (leafDelTypesR a) = 0 :=
                  Multiset.count_eq_zero.mpr fun hm => ha (leafDelTypesR_mem_fst hm).symm
                rw [Multiset.filter_cons_of_neg (s := s) ha, Multiset.map_cons, Multiset.sum_cons, h0, zero_add, ihs]
          rw [hfilt_sum (branches G c), hfilt_sum (branches H d), hfilt_eq]
        have hG_f := strict_leaf_join_count hG c (by omega) t
        have hH_f := strict_leaf_join_count hH d (by omega) t
        dsimp only at hG_f hH_f
        have hjoin_c : Multiset.count t (leavesG.val.map fun u =>
            if hu : c ≠ u then branches (G.induce {u}ᶜ) ⟨c, hu⟩ else 0).join =
          Multiset.count t (leavesH.val.map fun u =>
            if hu : d ≠ u then branches (H.induce {u}ᶜ) ⟨d, hu⟩ else 0).join :=
          congrArg (Multiset.count t) hleaves_sum
        by_cases hboth0 : Multiset.count t (branches G c) = 0 ∧ Multiset.count t (branches H d) = 0
        · exact hboth0.1.trans hboth0.2.symm
        · have hblc_lt : branchLeafCountR t < leavesG.card := by
            by_cases h1 : 0 < Multiset.count t (branches G c)
            · exact branchLeafCountR_lt_leaves hG c (by omega) (Multiset.count_pos.mp h1)
            · have h2 : 0 < Multiset.count t (branches H d) := by omega
              rw [hL_eq]; exact branchLeafCountR_lt_leaves hH d (by omega) (Multiset.count_pos.mp h2)
          have hmul : (leavesG.card - branchLeafCountR t) * Multiset.count t (branches G c) =
              (leavesG.card - branchLeafCountR t) * Multiset.count t (branches H d) := by
            rw [Nat.sub_mul, Nat.sub_mul]
            have hleG : branchLeafCountR t * Multiset.count t (branches G c) ≤ leavesG.card * Multiset.count t (branches G c) :=
              Nat.mul_le_mul_right _ hblc_lt.le
            have hleH : branchLeafCountR t * Multiset.count t (branches H d) ≤ leavesG.card * Multiset.count t (branches H d) :=
              Nat.mul_le_mul_right _ hblc_lt.le
            have hH_f' : Multiset.count t (leavesH.val.map fun u =>
                if hu : d ≠ u then branches (H.induce {u}ᶜ) ⟨d, hu⟩ else 0).join +
                branchLeafCountR t * Multiset.count t (branches H d) =
              leavesG.card * Multiset.count t (branches H d) +
                ((branches H d).map fun b => Multiset.count t (leafDelTypesR b)).sum := by
              rw [hL_eq]; exact hH_f
            have hG_f' : Multiset.count t (leavesG.val.map fun u =>
                if hu : c ≠ u then branches (G.induce {u}ᶜ) ⟨c, hu⟩ else 0).join +
                branchLeafCountR t * Multiset.count t (branches G c) =
              leavesG.card * Multiset.count t (branches G c) +
                ((branches G c).map fun b => Multiset.count t (leafDelTypesR b)).sum := hG_f
            omega
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < leavesG.card - branchLeafCountR t) hmul
  have hbr_eq : branches G c = branches H d := Multiset.ext.mpr fun t => hcount_eq (Fintype.card V) t (by omega)
  exact ⟨(iso_of_branches_eq hG hH hbr_eq).choose⟩

/- ### Section 11: Bicenter invariance and Cases 2–4 -/

private lemma isCentroid_map_iso {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H) {c : α} (hc : IsCentroid G c) :
    IsCentroid H (φ c) := fun w hw => by
  have hw' : φ.symm w ∈ G.neighborFinset c := by
    have hadj := φ.symm.map_rel_iff.mpr (mem_nb hw)
    rw [φ.symm_apply_apply] at hadj; exact nb_mem hadj
  have hcard : (sideSet H (φ c) w).card = (sideSet G c (φ.symm w)).card := by
    rw [← Finset.card_map φ.toEquiv.toEmbedding, sideSet_map_iso φ, φ.apply_symm_apply]
  rw [hcard, ← Fintype.card_congr φ.toEquiv]; exact hc _ hw'

private lemma centroid_third_eq {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree)
    {a b z : α} (hab : a ≠ b) (ha : IsCentroid T a) (hb : IsCentroid T b) (hz : IsCentroid T z) :
    z = a ∨ z = b := by
  by_contra hnot; push Not at hnot
  obtain ⟨hab_adj, hab_eq⟩ := centroid_adj_or_eq hT ha hb hab
  obtain ⟨haz_adj, haz_eq⟩ := centroid_adj_or_eq hT ha hz (Ne.symm hnot.1)
  have hdisj := sideSet_disjoint_of_ne hT hab_adj haz_adj (Ne.symm hnot.2)
  have ha_not1 := other_notMem_sideSet hT hab_adj
  have ha_not2 := other_notMem_sideSet hT haz_adj
  have hsub : insert a (sideSet T a b ∪ sideSet T a z) ⊆ univ := subset_univ _
  have hle := card_le_card hsub
  rw [card_insert_of_notMem (by simp [ha_not1, ha_not2]), card_union_of_disjoint hdisj, card_univ] at hle
  omega

private lemma bicentroid_of_half_side {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree)
    {a b : α} (hab : T.Adj a b) (heq : 2 * (sideSet T a b).card = Fintype.card α) :
    IsCentroid T a ∧ IsCentroid T b := by
  have hadd := sideSet_card_add hT hab
  have hhalf : ∀ {x y : α} (hxy : T.Adj x y), 2 * (sideSet T x y).card = Fintype.card α →
      IsCentroid T x := fun {x y} hxy h2 w hw => by
    by_cases hwy : w = y
    · subst hwy; omega
    · have hdisj := sideSet_disjoint_of_ne hT hxy (mem_nb hw) (Ne.symm hwy)
      have hle := card_le_card (subset_univ (sideSet T x y ∪ sideSet T x w))
      rw [card_union_of_disjoint hdisj, card_univ] at hle
      omega
  exact ⟨hhalf hab heq, hhalf hab.symm (by omega)⟩

private lemma bicenter_halves_iso {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (hG : G.IsTree) (hH : H.IsTree) (φ : G ≃g H)
    {a1 a2 : α} (ha12 : G.Adj a1 a2) (ha1 : IsCentroid G a1) (ha2 : IsCentroid G a2)
    {b1 b2 : β} (hb12 : H.Adj b1 b2) (hb1 : IsCentroid H b1) (hb2 : IsCentroid H b2) :
    ({toRType (G.induce (sideSet G a2 a1 : Set α)) ⟨a1, self_mem_sideSet hG ha12.symm⟩,
      toRType (G.induce (sideSet G a1 a2 : Set α)) ⟨a2, self_mem_sideSet hG ha12⟩} : Multiset RType) =
    {toRType (H.induce (sideSet H b2 b1 : Set β)) ⟨b1, self_mem_sideSet hH hb12.symm⟩,
     toRType (H.induce (sideSet H b1 b2 : Set β)) ⟨b2, self_mem_sideSet hH hb12⟩} := by
  have h1 := centroid_third_eq hH hb12.ne hb1 hb2 (isCentroid_map_iso φ ha1)
  have h2 := centroid_third_eq hH hb12.ne hb1 hb2 (isCentroid_map_iso φ ha2)
  have hne : φ a1 ≠ φ a2 := fun h => ha12.ne (φ.injective h)
  have hside_iso : ∀ {u v : α} (huv : G.Adj u v),
      toRType (G.induce (sideSet G u v : Set α)) ⟨v, self_mem_sideSet hG huv⟩ =
      toRType (H.induce (sideSet H (φ u) (φ v) : Set β)) ⟨φ v, self_mem_sideSet hH (φ.map_rel_iff.mpr huv)⟩ := fun {u v} huv => by
    rw [toRType_eq_iff]
    have hset : (sideSet H (φ u) (φ v) : Set β) = φ '' (sideSet G u v : Set α) := by
      rw [← sideSet_map_iso φ u v, Finset.coe_map]; rfl
    obtain ⟨ψ, hψ⟩ := rIso_induce_of_iso φ (sideSet G u v : Set α) (self_mem_sideSet hG huv)
    refine ⟨ψ.trans ⟨Equiv.setCongr hset.symm, fun {_ _} => Iff.rfl⟩, ?_⟩
    apply Subtype.ext; change (ψ _).1 = φ v; exact congrArg Subtype.val hψ
  have hside_eq : ∀ {u1 v1 u2 v2 : β} (h1 : H.Adj u1 v1) (h2 : H.Adj u2 v2), u1 = u2 → v1 = v2 →
      toRType (H.induce (sideSet H u1 v1 : Set β)) ⟨v1, self_mem_sideSet hH h1⟩ =
      toRType (H.induce (sideSet H u2 v2 : Set β)) ⟨v2, self_mem_sideSet hH h2⟩ := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [hside_iso ha12.symm, hside_iso ha12,
      hside_eq (φ.map_rel_iff.mpr ha12.symm) hb12.symm h2 h1,
      hside_eq (φ.map_rel_iff.mpr ha12) hb12 h1 h2]
  · rw [hside_iso ha12.symm, hside_iso ha12, Multiset.pair_comm,
      hside_eq (φ.map_rel_iff.mpr ha12.symm) hb12 h2 h1,
      hside_eq (φ.map_rel_iff.mpr ha12) hb12.symm h1 h2]
  · exact absurd (h1.trans h2.symm) hne

private lemma all_branches_eq_of_const_leafDel {α : Type*} [Fintype α] {T : SimpleGraph α}
    (hT : T.IsTree) (r : α) (hdeg : 2 ≤ T.degree r) {k0 : RType}
    (hconst : ∀ t ∈ leafDelTypes T r, t = k0) :
    ∃ B : RType, branches T r = Multiset.replicate (T.degree r) B := by
  have hne : (T.neighborFinset r).Nonempty := by
    rw [← card_pos, card_neighborFinset_eq_degree]; omega
  obtain ⟨w0, hw0⟩ := hne
  let B := toRType (T.induce (sideSet T r w0 : Set α)) ⟨w0, self_mem_sideSet hT (mem_nb hw0)⟩
  have hpair : ∀ w1 (hw1 : w1 ∈ T.neighborFinset r) w2 (hw2 : w2 ∈ T.neighborFinset r),
      toRType (T.induce (sideSet T r w1 : Set α)) ⟨w1, self_mem_sideSet hT (mem_nb hw1)⟩ =
      toRType (T.induce (sideSet T r w2 : Set α)) ⟨w2, self_mem_sideSet hT (mem_nb hw2)⟩ := by
    intro w1 hw1 w2 hw2
    wlog hle : (sideSet T r w2).card ≤ (sideSet T r w1).card generalizing w1 w2
    · exact (this w2 hw2 w1 hw1 (by omega)).symm
    by_contra hdiff
    let b1 := toRType (T.induce (sideSet T r w1 : Set α)) ⟨w1, self_mem_sideSet hT (mem_nb hw1)⟩
    let b2 := toRType (T.induce (sideSet T r w2 : Set α)) ⟨w2, self_mem_sideSet hT (mem_nb hw2)⟩
    obtain ⟨u1, hu1_in, hu1_deg⟩ := exists_leaf_in_sideSet hT (mem_nb hw1)
    obtain ⟨u2, hu2_in, hu2_deg⟩ := exists_leaf_in_sideSet hT (mem_nb hw2)
    have hru1 : r ≠ u1 := fun h => other_notMem_sideSet hT (mem_nb hw1) (h ▸ hu1_in)
    have hru2 : r ≠ u2 := fun h => other_notMem_sideSet hT (mem_nb hw2) (h ▸ hu2_in)
    have hu1_nrl : u1 ∈ nonRootLeaves T r := by
      simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true]; exact ⟨hru1.symm, hu1_deg⟩
    have hu2_nrl : u2 ∈ nonRootLeaves T r := by
      simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true]; exact ⟨hru2.symm, hu2_deg⟩
    have ht1 : toRType (T.induce {u1}ᶜ) ⟨r, hru1⟩ = k0 :=
      hconst _ (Multiset.mem_map.mpr ⟨u1, hu1_nrl, by simp [dif_pos hru1]⟩)
    have ht2 : toRType (T.induce {u2}ᶜ) ⟨r, hru2⟩ = k0 :=
      hconst _ (Multiset.mem_map.mpr ⟨u2, hu2_nrl, by simp [dif_pos hru2]⟩)
    obtain ⟨φ, hφ⟩ := toRType_eq_iff.mp (ht1.trans ht2.symm)
    have hT1 : (T.induce {u1}ᶜ).IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hu1_deg, hT.isAcyclic.induce _⟩
    have hbr_eq : branches (T.induce {u1}ᶜ) ⟨r, hru1⟩ = branches (T.induce {u2}ᶜ) ⟨r, hru2⟩ := by
      rw [branches_congr_iso hT1 φ ⟨r, hru1⟩, hφ]
    have hcnt_eq := congrArg (Multiset.count b1) hbr_eq
    have hdel1 : Multiset.count b1 (branches (T.induce {u1}ᶜ) ⟨r, hru1⟩) + 1 = Multiset.count b1 (branches T r) := by
      rw [branches_leaf_del_eq hT hw1 hu1_deg hu1_in, branches_erase_eq hT hw1, Multiset.count_cons_self]
      by_cases hu1w : u1 = w1
      · rw [dif_pos hu1w]
      · rw [dif_neg hu1w, Multiset.count_cons_of_ne]
        intro heq
        have hf := congrArg Sigma.fst heq
        simp only [toRType_fst, b1] at hf
        rw [card_compl_singleton, card_coe_eq] at hf
        have hpos : 0 < (sideSet T r w1).card := card_pos.mpr ⟨u1, hu1_in⟩
        omega
    have hdel2 : Multiset.count b1 (branches (T.induce {u2}ᶜ) ⟨r, hru2⟩) = Multiset.count b1 (branches T r) := by
      rw [branches_leaf_del_eq hT hw2 hu2_deg hu2_in, branches_erase_eq hT hw2]
      have hne_b : b1 ≠ toRType (T.induce (sideSet T r w2 : Set α)) ⟨w2, self_mem_sideSet hT (mem_nb hw2)⟩ := hdiff
      rw [Multiset.count_cons_of_ne hne_b]
      by_cases hu2w : u2 = w2
      · rw [dif_pos hu2w]
      · rw [dif_neg hu2w, Multiset.count_cons_of_ne]
        intro heq
        have hf := congrArg Sigma.fst heq
        simp only [toRType_fst, b1] at hf
        rw [card_compl_singleton, card_coe_eq, card_coe_eq] at hf
        have hpos : 0 < (sideSet T r w2).card := card_pos.mpr ⟨u2, hu2_in⟩
        omega
    omega
  refine ⟨B, ?_⟩
  rw [branches_eq_map hT, ← card_neighborFinset_eq_degree]
  have hcongr : (T.neighborFinset r).attach.val.map
      (fun ⟨w, hw⟩ => toRType (T.induce (sideSet T r w : Set α)) ⟨w, self_mem_sideSet hT (mem_nb hw)⟩) =
      (T.neighborFinset r).attach.val.map (fun _ => B) :=
    Multiset.map_congr rfl fun ⟨w, hw⟩ _ => hpair w hw w0 hw0
  rw [hcongr, Multiset.map_const']
  congr 1; exact Finset.card_attach

private lemma half_leaf_class {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree) {x y : α}
    {m : ℕ} (hm : 2 ≤ m) (hy : y ∈ T.neighborFinset x) (hy_card : (sideSet T x y).card = m)
    (hcard : Fintype.card α = 2 * m + 1)
    (hother : ∀ w ∈ (T.neighborFinset x).erase y, (sideSet T x w).card < m)
    {u : α} (hdu : T.degree u = 1) :
    (u ∈ sideSet T x y →
      ∃ hxu : x ≠ u, IsCentroid (T.induce {u}ᶜ) ⟨x, hxu⟩ ∧
        ∀ z, IsCentroid (T.induce {u}ᶜ) z → z = ⟨x, hxu⟩) ∧
    (u ∈ sideSet T y x →
      ∃ (hxu : x ≠ u) (hyu : y ≠ u),
        IsCentroid (T.induce {u}ᶜ) ⟨x, hxu⟩ ∧ IsCentroid (T.induce {u}ᶜ) ⟨y, hyu⟩) := by
  have hxy : T.Adj x y := mem_nb hy
  have hT' : (T.induce {u}ᶜ).IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdu, hT.isAcyclic.induce _⟩
  have hcard' : Fintype.card ↑({u}ᶜ : Set α) = 2 * m := by
    rw [card_compl_singleton]; omega
  constructor
  · intro hu_in
    have hxu : x ≠ u := fun h => other_notMem_sideSet hT hxy (h ▸ hu_in)
    have hlt : ∀ w ∈ (T.induce {u}ᶜ).neighborFinset ⟨x, hxu⟩,
        2 * (sideSet (T.induce {u}ᶜ) ⟨x, hxu⟩ w).card < Fintype.card ↑({u}ᶜ : Set α) := fun w hw => by
      have hw_nb : w.1 ∈ T.neighborFinset x := nb_mem (mem_nb (G := T.induce {u}ᶜ) hw)
      by_cases hwy : w.1 = y
      · have hsub : ((sideSet (T.induce {u}ᶜ) ⟨x, hxu⟩ w).map ⟨Subtype.val, Subtype.val_injective⟩) ⊆ (sideSet T x y).erase u := by
          intro z hz
          obtain ⟨z', hz', rfl⟩ := mem_map.mp hz
          rw [sideSet_induce_leaf hT hdu] at hz'
          exact mem_erase.mpr ⟨z'.2, hwy ▸ (mem_filter.mp hz').2⟩
        have hc := card_le_card hsub
        rw [card_map, card_erase_of_mem hu_in] at hc; omega
      · have hsub : (sideSet (T.induce {u}ᶜ) ⟨x, hxu⟩ w).card ≤ (sideSet T x w.1).card := by
          rw [sideSet_induce_leaf hT hdu]
          exact Finset.card_le_card_of_injOn Subtype.val (fun _ hz => (mem_filter.mp hz).2) (fun _ _ _ _ h => Subtype.ext h)
        have := hother w.1 (mem_erase.mpr ⟨hwy, hw_nb⟩); omega
    refine ⟨hxu, fun w hw => (hlt w hw).le, fun z hz => ?_⟩
    by_contra hne
    have ⟨hadj, heq⟩ := centroid_adj_or_eq hT' (fun w hw => (hlt w hw).le) hz (Ne.symm hne)
    exact (hlt z (nb_mem hadj)).ne heq
  · intro hu_in
    have hxu : x ≠ u := fun h => by
      subst h
      have hdeg : (T.induce (sideSet T y x : Set α)).degree ⟨x, self_mem_sideSet hT hxy.symm⟩ + 1 = T.degree x :=
        degree_root_sideSet hT hxy.symm
      have hsum := sum_sideSet_cards hT x
      have hadd := sideSet_card_add hT hxy
      have hTs : (T.induce (sideSet T y x : Set α)).IsTree := sideSet_isTree hT hxy.symm
      have hpos_card : 2 ≤ (sideSet T y x).card := by omega
      obtain ⟨z, hz, hzx⟩ := Finset.exists_mem_ne (by omega : 1 < (sideSet T y x).card) x
      obtain ⟨p, _⟩ := hTs.connected.exists_isPath ⟨x, self_mem_sideSet hT hxy.symm⟩ ⟨z, hz⟩
      cases p with
      | nil => exact hzx rfl
      | @cons _ w _ hxw _ =>
        have hpos' : 0 < (T.induce (sideSet T y x : Set α)).degree ⟨x, self_mem_sideSet hT hxy.symm⟩ := by
          rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨w, nb_mem hxw⟩
        omega
    have hyu : y ≠ u := fun h => other_notMem_sideSet hT hxy.symm (h ▸ hu_in)
    have hside_card : (sideSet (T.induce {u}ᶜ) ⟨x, hxu⟩ ⟨y, hyu⟩).card = m := by
      rw [← hy_card]
      refine Finset.card_bij (fun z _ => z.1) (fun z hz => by rw [sideSet_induce_leaf hT hdu] at hz; exact (mem_filter.mp hz).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ?_)
      have hzu : z ≠ u := fun h => disjoint_left.mp (sideSet_disjoint T x y) hz (h ▸ hu_in)
      exact ⟨⟨z, hzu⟩, by rw [sideSet_induce_leaf hT hdu]; exact mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩
    have hbi := bicentroid_of_half_side hT' (show (T.induce {u}ᶜ).Adj ⟨x, hxu⟩ ⟨y, hyu⟩ from hxy) (by omega)
    exact ⟨hxu, hyu, hbi.1, hbi.2⟩

private lemma asymmetric_half {V W : Type*} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (σ : V ≃ W)
    (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (c w1 : V) (hw1 : w1 ∈ G.neighborFinset c)
    (hhalf : 2 * (sideSet G c w1).card = Fintype.card V - 1) (hdegc : 3 ≤ G.degree c) :
    Nonempty (G ≃g H) := by
  have hVW : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  let d := σ c
  let m := (sideSet G c w1).card
  have hVm : Fintype.card V = 2 * m + 1 := by omega
  have hWm : Fintype.card W = 2 * m + 1 := by omega
  have hdegd : 3 ≤ H.degree d := by rw [← degree_eq_of_deck hV σ cards c]; exact hdegc
  have hm_ge2 : 2 ≤ m := by
    have hsum := sum_sideSet_cards hG c
    have hsub := Finset.sum_erase_add (G.neighborFinset c) (fun w => (sideSet G c w).card) hw1
    have hother : 2 ≤ ∑ w ∈ (G.neighborFinset c).erase w1, (sideSet G c w).card := by
      have h1 : ∀ w ∈ (G.neighborFinset c).erase w1, 1 ≤ (sideSet G c w).card := fun w hw =>
        card_pos.mpr ⟨w, self_mem_sideSet hG (mem_nb (mem_erase.mp hw).2)⟩
      have h2 : ((G.neighborFinset c).erase w1).card ≤ ∑ w ∈ (G.neighborFinset c).erase w1, (sideSet G c w).card := by
        simpa using Finset.sum_le_sum h1
      rw [card_erase_of_mem hw1, card_neighborFinset_eq_degree] at h2; omega
    omega
  obtain ⟨φc⟩ := cards c
  have hsizes := card_sizes_eq_of_deck hG hH φc
  have hz1_ex : ∃ z1 ∈ H.neighborFinset d, (sideSet H d z1).card = m := by
    have hmem : m ∈ (H.neighborFinset d).val.map (fun w => (sideSet H d w).card) :=
      hsizes ▸ Multiset.mem_map.mpr ⟨w1, hw1, rfl⟩
    obtain ⟨z1, hz1, heq⟩ := Multiset.mem_map.mp hmem
    exact ⟨z1, hz1, heq⟩
  obtain ⟨z1, hz1, hz1_card⟩ := hz1_ex
  have hcw1 : G.Adj c w1 := mem_nb hw1
  have hdz1 : H.Adj d z1 := mem_nb hz1
  have hotherG_lt : ∀ w ∈ (G.neighborFinset c).erase w1, (sideSet G c w).card < m := fun w hw => by
    have hsum := sum_sideSet_cards hG c
    have hsub := Finset.sum_erase_add (G.neighborFinset c) (fun x => (sideSet G c x).card) hw1
    have h2 : 2 ≤ ((G.neighborFinset c).erase w1).card := by rw [card_erase_of_mem hw1, card_neighborFinset_eq_degree]; omega
    obtain ⟨w2, hw2, hw2ne⟩ := Finset.exists_mem_ne h2 w
    have hw2_pos : 1 ≤ (sideSet G c w2).card := card_pos.mpr ⟨w2, self_mem_sideSet hG (mem_nb (mem_erase.mp hw2).2)⟩
    have hsub2 : ({w, w2} : Finset V) ⊆ (G.neighborFinset c).erase w1 := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hw; exact hw2
    have hle := Finset.sum_le_sum_of_subset hsub2 (f := fun x => (sideSet G c x).card)
    rw [sum_pair hw2ne.symm] at hle; omega
  have hotherH_lt : ∀ w ∈ (H.neighborFinset d).erase z1, (sideSet H d w).card < m := fun w hw => by
    have hsum := sum_sideSet_cards hH d
    have hsub := Finset.sum_erase_add (H.neighborFinset d) (fun x => (sideSet H d x).card) hz1
    have h2 : 2 ≤ ((H.neighborFinset d).erase z1).card := by rw [card_erase_of_mem hz1, card_neighborFinset_eq_degree]; omega
    obtain ⟨w2, hw2, hw2ne⟩ := Finset.exists_mem_ne h2 w
    have hw2_pos : 1 ≤ (sideSet H d w2).card := card_pos.mpr ⟨w2, self_mem_sideSet hH (mem_nb (mem_erase.mp hw2).2)⟩
    have hsub2 : ({w, w2} : Finset W) ⊆ (H.neighborFinset d).erase z1 := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hw; exact hw2
    have hle := Finset.sum_le_sum_of_subset hsub2 (f := fun x => (sideSet H d x).card)
    rw [sum_pair hw2ne.symm] at hle; omega
  let kG := toRType (G.induce (sideSet G c w1 : Set V)) ⟨w1, self_mem_sideSet hG hcw1⟩
  let kH := toRType (H.induce (sideSet H d z1 : Set W)) ⟨z1, self_mem_sideSet hH hdz1⟩
  let leavesG := univ.filter fun u : V => G.degree u = 1
  let leavesH := univ.filter fun u : W => H.degree u = 1
  let uniG := leavesG ∩ sideSet G c w1
  let uniH := leavesH ∩ sideSet H d z1
  let biG := leavesG ∩ sideSet G w1 c
  let biH := leavesH ∩ sideSet H z1 d
  -- σ preserves uni vs bi leaves
  have hσ_uni : ∀ u : V, u ∈ uniG ↔ σ u ∈ uniH := fun u => by
    constructor
    · intro hu
      have hdu : G.degree u = 1 := (mem_filter.mp (mem_inter.mp hu).1).2
      have hdu' : H.degree (σ u) = 1 := (degree_eq_of_deck hV σ cards u).symm.trans hdu
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdu'⟩, ?_⟩
      by_contra hnot
      have hbi_in : σ u ∈ sideSet H z1 d := (mem_union.mp (sideSet_union hH hdz1 ▸ mem_univ (σ u))).resolve_left hnot
      obtain ⟨hcu, _, hc_uniq⟩ := (half_leaf_class hG hm_ge2 hw1 rfl hVm hotherG_lt hdu).1 (mem_inter.mp hu).2
      obtain ⟨hdu1, hzu1, hd_c, hz_c⟩ := (half_leaf_class hH hm_ge2 hz1 hz1_card hWm hotherH_lt hdu').2 hbi_in
      obtain ⟨φ⟩ := cards u
      have h1 := hc_uniq (φ.symm ⟨d, hdu1⟩) (isCentroid_map_iso φ.symm hd_c)
      have h2 := hc_uniq (φ.symm ⟨z1, hzu1⟩) (isCentroid_map_iso φ.symm hz_c)
      exact hdz1.ne (congrArg Subtype.val (φ.symm.injective (h1.trans h2.symm)))
    · intro hu
      have hdu' : H.degree (σ u) = 1 := (mem_filter.mp (mem_inter.mp hu).1).2
      have hdu : G.degree u = 1 := (degree_eq_of_deck hV σ cards u).trans hdu'
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdu⟩, ?_⟩
      by_contra hnot
      have hbi_in : u ∈ sideSet G w1 c := (mem_union.mp (sideSet_union hG hcw1 ▸ mem_univ u)).resolve_left hnot
      obtain ⟨hdu1, _, hd_uniq⟩ := (half_leaf_class hH hm_ge2 hz1 hz1_card hWm hotherH_lt hdu').1 (mem_inter.mp hu).2
      obtain ⟨hcu1, hwu1, hc_c, hw_c⟩ := (half_leaf_class hG hm_ge2 hw1 rfl hVm hotherG_lt hdu).2 hbi_in
      obtain ⟨φ⟩ := cards u
      have h1 := hd_uniq (φ ⟨c, hcu1⟩) (isCentroid_map_iso φ hc_c)
      have h2 := hd_uniq (φ ⟨w1, hwu1⟩) (isCentroid_map_iso φ hw_c)
      exact hcw1.ne (congrArg Subtype.val (φ.injective (h1.trans h2.symm)))
  have hσ_bi : ∀ u : V, u ∈ biG ↔ σ u ∈ biH := fun u => by
    have hG_part : u ∈ leavesG → (u ∈ biG ↔ u ∉ uniG) := fun hdu => by
      simp only [biG, uniG, mem_inter, hdu, true_and]
      exact ⟨fun h1 h2 => disjoint_left.mp (sideSet_disjoint G c w1) h2 h1,
        fun h => (mem_union.mp (sideSet_union hG hcw1 ▸ mem_univ u)).resolve_left h⟩
    have hH_part : σ u ∈ leavesH → (σ u ∈ biH ↔ σ u ∉ uniH) := fun hdu => by
      simp only [biH, uniH, mem_inter, hdu, true_and]
      exact ⟨fun h1 h2 => disjoint_left.mp (sideSet_disjoint H d z1) h2 h1,
        fun h => (mem_union.mp (sideSet_union hH hdz1 ▸ mem_univ (σ u))).resolve_left h⟩
    have hdeg_iff : u ∈ leavesG ↔ σ u ∈ leavesH := by
      simp only [leavesG, leavesH, mem_filter, mem_univ, true_and, degree_eq_of_deck hV σ cards u]
    constructor
    · intro hu; have hl : u ∈ leavesG := (mem_inter.mp hu).1
      exact (hH_part (hdeg_iff.mp hl)).mpr fun h => ((hG_part hl).mp hu) ((hσ_uni u).mpr h)
    · intro hu; have hl : σ u ∈ leavesH := (mem_inter.mp hu).1
      exact (hG_part (hdeg_iff.mpr hl)).mpr fun h => ((hH_part hl).mp hu) ((hσ_uni u).mp h)
  -- For any u ∈ uniG, branches (G - u) c = branches (H - σ u) d
  have huni_br_eq : ∀ u ∈ uniG,
      ∀ (hcu : c ≠ u) (hdu : d ≠ σ u),
      branches (G.induce {u}ᶜ) ⟨c, hcu⟩ = branches (H.induce {σ u}ᶜ) ⟨d, hdu⟩ := fun u hu hcu hdu => by
    have hduG : G.degree u = 1 := (mem_filter.mp (mem_inter.mp hu).1).2
    have hduH : H.degree (σ u) = 1 := (degree_eq_of_deck hV σ cards u).symm.trans hduG
    obtain ⟨_, hc_c, _⟩ := (half_leaf_class hG hm_ge2 hw1 rfl hVm hotherG_lt hduG).1 (mem_inter.mp hu).2
    obtain ⟨_, _, hd_uniq⟩ := (half_leaf_class hH hm_ge2 hz1 hz1_card hWm hotherH_lt hduH).1 (mem_inter.mp ((hσ_uni u).mp hu)).2
    obtain ⟨φ⟩ := cards u
    have hG' : (G.induce {u}ᶜ).IsTree := ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hduG, hG.isAcyclic.induce _⟩
    rw [branches_congr_iso hG' φ ⟨c, hcu⟩, hd_uniq _ (isCentroid_map_iso φ hc_c)]
  -- Rest of branches at c without w1, and at d without z1
  let restG := ((G.neighborFinset c).erase w1).val.map (fun w =>
    if _h : G.Adj c w then
      if hm : w ∈ sideSet G c w then toRType (G.induce (sideSet G c w : Set V)) ⟨w, hm⟩
      else toRType (⊥ : SimpleGraph (Fin 1)) 0
    else toRType (⊥ : SimpleGraph (Fin 1)) 0)
  let restH := ((H.neighborFinset d).erase z1).val.map (fun w =>
    if _h : H.Adj d w then
      if hm : w ∈ sideSet H d w then toRType (H.induce (sideSet H d w : Set W)) ⟨w, hm⟩
      else toRType (⊥ : SimpleGraph (Fin 1)) 0
    else toRType (⊥ : SimpleGraph (Fin 1)) 0)
  by_cases hk_eq : kG = kH
  · -- Subcase 2a: kG = kH. Sum branches over uniG = uniH, cancel leafDelTypes kG = leafDelTypes kH!
    have huni_join : (uniG.val.map fun u =>
        if hu : c ≠ u then branches (G.induce {u}ᶜ) ⟨c, hu⟩ else 0).join =
      (uniH.val.map fun u =>
        if hu : d ≠ u then branches (H.induce {u}ᶜ) ⟨d, hu⟩ else 0).join := by
      have hmap : uniH.val = uniG.val.map σ := by
        have : uniH = uniG.map σ.toEmbedding := by
          ext w; simp only [mem_map]; exact ⟨fun hw => ⟨σ.symm w, (hσ_uni _).mpr (by simpa using hw), σ.apply_symm_apply w⟩,
            fun ⟨v, hv, hvw⟩ => hvw ▸ (hσ_uni v).mp hv⟩
        rw [this]; rfl
      rw [hmap, Multiset.map_map]; congr 1
      refine Multiset.map_congr rfl fun u hu => ?_
      have hcu : c ≠ u := fun h => other_notMem_sideSet hG hcw1 (h ▸ (mem_inter.mp hu).2)
      have hdu : d ≠ σ u := fun h => other_notMem_sideSet hH hdz1 (h ▸ (mem_inter.mp ((hσ_uni u).mp hu)).2)
      simp only [Function.comp_apply, dif_pos hcu, dif_pos hdu]
      exact huni_br_eq u hu hcu hdu
    have hjoin_G : (uniG.val.map fun u =>
        if hu : c ≠ u then branches (G.induce {u}ᶜ) ⟨c, hu⟩ else 0).join =
        uniG.card • restG + leafDelTypes (G.induce (sideSet G c w1 : Set V)) ⟨w1, self_mem_sideSet hG hcw1⟩ := by
      have hne_w1 : ∀ u ∈ uniG, u ≠ w1 := fun u hu heq => by
        have hdu : G.degree u = 1 := (mem_filter.mp (mem_inter.mp hu).1).2
        have := (leaf_in_sideSet_iff hG hcw1 (mem_inter.mp hu).2).mp hdu
        rcases this with ⟨_, hc1⟩ | ⟨hneq, _⟩; omega; exact hneq heq
      have hsum_eq : (uniG.val.map fun u =>
          if hu : c ≠ u then branches (G.induce {u}ᶜ) ⟨c, hu⟩ else 0) =
          uniG.attach.val.map fun u =>
            toRType ((G.induce (sideSet G c w1 : Set V)).induce ({⟨u.1, (mem_inter.mp u.2).2⟩}ᶜ : Set _))
              ⟨⟨w1, self_mem_sideSet hG hcw1⟩, fun h => hne_w1 u.1 u.2 (congrArg Subtype.val h).symm⟩ ::ₘ restG := by
        have hv : uniG.val = uniG.attach.val.map Subtype.val :=
          (congrArg Finset.val (Finset.attach_map_val (s := uniG))).symm
        conv_lhs => rw [hv]
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun u _ => ?_
        have hdu : G.degree u.1 = 1 := (mem_filter.mp (mem_inter.mp u.2).1).2
        have hcu : c ≠ u.1 := fun h => other_notMem_sideSet hG hcw1 (h ▸ (mem_inter.mp u.2).2)
        simp only [Function.comp_apply, dif_pos hcu]
        rw [branches_leaf_del_eq hG hw1 hdu (mem_inter.mp u.2).2, dif_neg (hne_w1 u.1 u.2)]
      rw [hsum_eq]
      have hjoin_cons : ∀ (S : Multiset RType) (R : Multiset RType),
          (S.map fun x => x ::ₘ R).join = S.card • R + S := fun S R => by
        induction S using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.join_cons, ih, Multiset.card_cons, add_smul, one_smul,
            Multiset.cons_add, Multiset.add_cons]
          congr 1; abel
      have hmap_cons : (uniG.attach.val.map fun u =>
          toRType ((G.induce (sideSet G c w1 : Set V)).induce ({⟨u.1, (mem_inter.mp u.2).2⟩}ᶜ : Set _))
            ⟨⟨w1, self_mem_sideSet hG hcw1⟩, fun h => hne_w1 u.1 u.2 (congrArg Subtype.val h).symm⟩ ::ₘ restG) =
          (uniG.attach.val.map fun u =>
            toRType ((G.induce (sideSet G c w1 : Set V)).induce ({⟨u.1, (mem_inter.mp u.2).2⟩}ᶜ : Set _))
              ⟨⟨w1, self_mem_sideSet hG hcw1⟩, fun h => hne_w1 u.1 u.2 (congrArg Subtype.val h).symm⟩).map (fun x => x ::ₘ restG) := by
        rw [Multiset.map_map]; rfl
      rw [hmap_cons, hjoin_cons]
      simp only [Multiset.card_map, Finset.card_val, Finset.card_attach]
      congr 1
      -- Show the mapped multiset equals leafDelTypes
      rw [leafDelTypes]
      let Ts := G.induce (sideSet G c w1 : Set V)
      let r0 : ↑(sideSet G c w1 : Set V) := ⟨w1, self_mem_sideSet hG hcw1⟩
      have hnrl : (nonRootLeaves Ts r0).val = uniG.attach.val.map (fun u => (⟨u.1, (mem_inter.mp u.2).2⟩ : ↑(sideSet G c w1 : Set V))) := by
        let embU : {x // x ∈ uniG} ↪ ↑(sideSet G c w1 : Set V) :=
          ⟨fun u => ⟨u.1, (mem_inter.mp u.2).2⟩, fun _ _ h => Subtype.ext (congrArg (fun z : ↑(sideSet G c w1 : Set V) => z.1) h)⟩
        have : nonRootLeaves Ts r0 = uniG.attach.map embU := by
          ext y; simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true, mem_map, mem_attach,
            embU, true_and]
          constructor
          · rintro ⟨hyr, hds⟩
            have hyw : y.1 ≠ w1 := fun h => hyr (Subtype.ext h)
            have hdu : G.degree y.1 = 1 := (leaf_in_sideSet_iff hG hcw1 y.2).mpr (Or.inr ⟨hyw, hds⟩)
            exact ⟨⟨y.1, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdu⟩, y.2⟩⟩, rfl⟩
          · rintro ⟨u, rfl⟩
            have hdu : G.degree u.1 = 1 := (mem_filter.mp (mem_inter.mp u.2).1).2
            refine ⟨fun h => hne_w1 u.1 u.2 (congrArg Subtype.val h), ?_⟩
            change (G.induce (sideSet G c w1 : Set V)).degree ⟨u.1, (mem_inter.mp u.2).2⟩ = 1
            rw [degree_sideSet_eq hG hcw1 (mem_inter.mp u.2).2 (hne_w1 u.1 u.2)]; exact hdu
        rw [this]; rfl
      rw [hnrl, Multiset.map_map]
      refine Multiset.map_congr rfl fun u _ => ?_
      have hne : (⟨w1, self_mem_sideSet hG hcw1⟩ : ↑(sideSet G c w1 : Set V)) ≠ ⟨u.1, (mem_inter.mp u.2).2⟩ :=
        fun h => hne_w1 u.1 u.2 (congrArg Subtype.val h).symm
      dsimp only [Function.comp_apply]
      rw [dif_pos hne]; exact toRType_fintype_eq _ _
    have hjoin_H : (uniH.val.map fun u =>
        if hu : d ≠ u then branches (H.induce {u}ᶜ) ⟨d, hu⟩ else 0).join =
        uniH.card • restH + leafDelTypes (H.induce (sideSet H d z1 : Set W)) ⟨z1, self_mem_sideSet hH hdz1⟩ := by
      have hne_z1 : ∀ u ∈ uniH, u ≠ z1 := fun u hu heq => by
        have hdu : H.degree u = 1 := (mem_filter.mp (mem_inter.mp hu).1).2
        have := (leaf_in_sideSet_iff hH hdz1 (mem_inter.mp hu).2).mp hdu
        rcases this with ⟨_, hc1⟩ | ⟨hneq, _⟩; omega; exact hneq heq
      have hsum_eq : (uniH.val.map fun u =>
          if hu : d ≠ u then branches (H.induce {u}ᶜ) ⟨d, hu⟩ else 0) =
          uniH.attach.val.map fun u =>
            toRType ((H.induce (sideSet H d z1 : Set W)).induce ({⟨u.1, (mem_inter.mp u.2).2⟩}ᶜ : Set _))
              ⟨⟨z1, self_mem_sideSet hH hdz1⟩, fun h => hne_z1 u.1 u.2 (congrArg Subtype.val h).symm⟩ ::ₘ restH := by
        have hv : uniH.val = uniH.attach.val.map Subtype.val :=
          (congrArg Finset.val (Finset.attach_map_val (s := uniH))).symm
        conv_lhs => rw [hv]
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun u _ => ?_
        have hdu : H.degree u.1 = 1 := (mem_filter.mp (mem_inter.mp u.2).1).2
        have hdu' : d ≠ u.1 := fun h => other_notMem_sideSet hH hdz1 (h ▸ (mem_inter.mp u.2).2)
        simp only [Function.comp_apply, dif_pos hdu']
        rw [branches_leaf_del_eq hH hz1 hdu (mem_inter.mp u.2).2, dif_neg (hne_z1 u.1 u.2)]
      rw [hsum_eq]
      have hjoin_cons : ∀ (S : Multiset RType) (R : Multiset RType),
          (S.map fun x => x ::ₘ R).join = S.card • R + S := fun S R => by
        induction S using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.join_cons, ih, Multiset.card_cons, add_smul, one_smul,
            Multiset.cons_add, Multiset.add_cons]
          congr 1; abel
      have hmap_cons : (uniH.attach.val.map fun u =>
          toRType ((H.induce (sideSet H d z1 : Set W)).induce ({⟨u.1, (mem_inter.mp u.2).2⟩}ᶜ : Set _))
            ⟨⟨z1, self_mem_sideSet hH hdz1⟩, fun h => hne_z1 u.1 u.2 (congrArg Subtype.val h).symm⟩ ::ₘ restH) =
          (uniH.attach.val.map fun u =>
            toRType ((H.induce (sideSet H d z1 : Set W)).induce ({⟨u.1, (mem_inter.mp u.2).2⟩}ᶜ : Set _))
              ⟨⟨z1, self_mem_sideSet hH hdz1⟩, fun h => hne_z1 u.1 u.2 (congrArg Subtype.val h).symm⟩).map (fun x => x ::ₘ restH) := by
        rw [Multiset.map_map]; rfl
      rw [hmap_cons, hjoin_cons]
      simp only [Multiset.card_map, Finset.card_val, Finset.card_attach]
      congr 1
      rw [leafDelTypes]
      let Ts := H.induce (sideSet H d z1 : Set W)
      let r0 : ↑(sideSet H d z1 : Set W) := ⟨z1, self_mem_sideSet hH hdz1⟩
      have hnrl : (nonRootLeaves Ts r0).val = uniH.attach.val.map (fun u => (⟨u.1, (mem_inter.mp u.2).2⟩ : ↑(sideSet H d z1 : Set W))) := by
        let embU : {x // x ∈ uniH} ↪ ↑(sideSet H d z1 : Set W) :=
          ⟨fun u => ⟨u.1, (mem_inter.mp u.2).2⟩, fun _ _ h => Subtype.ext (congrArg (fun z : ↑(sideSet H d z1 : Set W) => z.1) h)⟩
        have : nonRootLeaves Ts r0 = uniH.attach.map embU := by
          ext y; simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true, mem_map, mem_attach,
            embU, true_and]
          constructor
          · rintro ⟨hyr, hds⟩
            have hyz : y.1 ≠ z1 := fun h => hyr (Subtype.ext h)
            have hdu : H.degree y.1 = 1 := (leaf_in_sideSet_iff hH hdz1 y.2).mpr (Or.inr ⟨hyz, hds⟩)
            exact ⟨⟨y.1, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdu⟩, y.2⟩⟩, rfl⟩
          · rintro ⟨u, rfl⟩
            have hdu : H.degree u.1 = 1 := (mem_filter.mp (mem_inter.mp u.2).1).2
            refine ⟨fun h => hne_z1 u.1 u.2 (congrArg Subtype.val h), ?_⟩
            change (H.induce (sideSet H d z1 : Set W)).degree ⟨u.1, (mem_inter.mp u.2).2⟩ = 1
            rw [degree_sideSet_eq hH hdz1 (mem_inter.mp u.2).2 (hne_z1 u.1 u.2)]; exact hdu
        rw [this]; rfl
      rw [hnrl, Multiset.map_map]
      refine Multiset.map_congr rfl fun u _ => ?_
      have hne : (⟨z1, self_mem_sideSet hH hdz1⟩ : ↑(sideSet H d z1 : Set W)) ≠ ⟨u.1, (mem_inter.mp u.2).2⟩ :=
        fun h => hne_z1 u.1 u.2 (congrArg Subtype.val h).symm
      dsimp only [Function.comp_apply]
      rw [dif_pos hne]; exact toRType_fintype_eq _ _
    rw [hjoin_G, hjoin_H] at huni_join
    have hld_eq : leafDelTypes (G.induce (sideSet G c w1 : Set V)) ⟨w1, self_mem_sideSet hG hcw1⟩ =
        leafDelTypes (H.induce (sideSet H d z1 : Set W)) ⟨z1, self_mem_sideSet hH hdz1⟩ :=
      leafDelTypes_congr (toRType_eq_iff.mp hk_eq)
    rw [hld_eq] at huni_join
    have hsmul := add_right_cancel huni_join
    have hcard_uni : uniG.card = uniH.card := by
      have : uniH = uniG.map σ.toEmbedding := by
        ext w; simp only [mem_map]; exact ⟨fun hw => ⟨σ.symm w, (hσ_uni _).mpr (by simpa using hw), σ.apply_symm_apply w⟩,
          fun ⟨v, hv, hvw⟩ => hvw ▸ (hσ_uni v).mp hv⟩
      rw [this, card_map]
    have hpos_uni : 0 < uniG.card := by
      obtain ⟨u, hu_in, hdu⟩ := exists_leaf_in_sideSet hG hcw1
      exact card_pos.mpr ⟨u, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdu⟩, hu_in⟩⟩
    have hrest_eq : restG = restH := Multiset.ext.mpr fun t => by
      have hc := congrArg (Multiset.count t) hsmul
      simp only [Multiset.count_nsmul, hcard_uni] at hc
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < uniH.card) hc
    have hbr_eq : branches G c = branches H d := by
      rw [branches_erase_eq hG hw1, branches_erase_eq hH hz1]
      change kG ::ₘ restG = kH ::ₘ restH
      rw [hk_eq, hrest_eq]
    exact ⟨(iso_of_branches_eq hG hH hbr_eq).choose⟩
  · -- Subcase 2b: kG ≠ kH. Every non-root leaf deletion of R2G is kH, and of R2H is kG!
    let R2G := G.induce (sideSet G w1 c : Set V)
    let R2H := H.induce (sideSet H z1 d : Set W)
    let rG : ↑(sideSet G w1 c : Set V) := ⟨c, self_mem_sideSet hG hcw1.symm⟩
    let rH : ↑(sideSet H z1 d : Set W) := ⟨d, self_mem_sideSet hH hdz1.symm⟩
    have hR2G : R2G.IsTree := sideSet_isTree hG hcw1.symm
    have hR2H : R2H.IsTree := sideSet_isTree hH hdz1.symm
    have hdeg_rG : R2G.degree rG + 1 = G.degree c := degree_root_sideSet hG hcw1.symm
    have hdeg_rH : R2H.degree rH + 1 = H.degree d := degree_root_sideSet hH hdz1.symm
    have hconstG : ∀ t ∈ leafDelTypes R2G rG, t = kH := fun t ht => by
      simp only [leafDelTypes, Multiset.mem_map] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      have hu' : u ∈ nonRootLeaves R2G rG := hu
      simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true] at hu'
      have hru : rG ≠ u := hu'.1.symm
      have huc : u.1 ≠ c := fun h => hru (Subtype.ext h.symm)
      have hdu : G.degree u.1 = 1 := (leaf_in_sideSet_iff hG hcw1.symm u.2).mpr (Or.inr ⟨huc, hu'.2⟩)
      have hu_bi : u.1 ∈ biG := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdu⟩, u.2⟩
      have hσu_bi := (hσ_bi u.1).mp hu_bi
      have hdu' : H.degree (σ u.1) = 1 := (degree_eq_of_deck hV σ cards u.1).symm.trans hdu
      obtain ⟨hcu, hwu, hc_c, hw_c⟩ := (half_leaf_class hG hm_ge2 hw1 rfl hVm hotherG_lt hdu).2 u.2
      obtain ⟨hdu1, hzu1, hd_c, hz_c⟩ := (half_leaf_class hH hm_ge2 hz1 hz1_card hWm hotherH_lt hdu').2 (mem_inter.mp hσu_bi).2
      obtain ⟨φ⟩ := cards u.1
      have hG' : (G.induce {u.1}ᶜ).IsTree := ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hdu, hG.isAcyclic.induce _⟩
      have hH' : (H.induce {σ u.1}ᶜ).IsTree := ⟨hH.connected.induce_compl_singleton_of_degree_eq_one hdu', hH.isAcyclic.induce _⟩
      have hpair := bicenter_halves_iso hG' hH' φ (show (G.induce {u.1}ᶜ).Adj ⟨c, hcu⟩ ⟨w1, hwu⟩ from hcw1) hc_c hw_c
        (show (H.induce {σ u.1}ᶜ).Adj ⟨d, hdu1⟩ ⟨z1, hzu1⟩ from hdz1) hd_c hz_c
      have hsideG1 : toRType ((G.induce {u.1}ᶜ).induce (sideSet (G.induce {u.1}ᶜ) ⟨c, hcu⟩ ⟨w1, hwu⟩ : Set _))
          ⟨⟨w1, hwu⟩, self_mem_sideSet hG' (show (G.induce {u.1}ᶜ).Adj ⟨c, hcu⟩ ⟨w1, hwu⟩ from hcw1)⟩ = kG :=
        rIso_sideSet_leaf_out hG hdu ⟨c, hcu⟩ ⟨w1, hwu⟩ hcw1 (disjoint_left.mp (sideSet_disjoint G c w1).symm u.2)
      have hsideH1 : toRType ((H.induce {σ u.1}ᶜ).induce (sideSet (H.induce {σ u.1}ᶜ) ⟨d, hdu1⟩ ⟨z1, hzu1⟩ : Set _))
          ⟨⟨z1, hzu1⟩, self_mem_sideSet hH' (show (H.induce {σ u.1}ᶜ).Adj ⟨d, hdu1⟩ ⟨z1, hzu1⟩ from hdz1)⟩ = kH :=
        rIso_sideSet_leaf_out hH hdu' ⟨d, hdu1⟩ ⟨z1, hzu1⟩ hdz1 (disjoint_left.mp (sideSet_disjoint H d z1).symm (mem_inter.mp hσu_bi).2)
      have hsideG2 : toRType ((G.induce {u.1}ᶜ).induce (sideSet (G.induce {u.1}ᶜ) ⟨w1, hwu⟩ ⟨c, hcu⟩ : Set _))
          ⟨⟨c, hcu⟩, self_mem_sideSet hG' (show (G.induce {u.1}ᶜ).Adj ⟨w1, hwu⟩ ⟨c, hcu⟩ from hcw1.symm)⟩ = toRType (R2G.induce {u}ᶜ) ⟨rG, hru⟩ :=
        rIso_sideSet_leaf_in hG hcw1.symm hdu u.2 huc
      rw [hsideG1, hsideH1, hsideG2] at hpair
      rw [dif_pos hru]
      have hkH_mem : kH ∈ ({toRType (R2G.induce {u}ᶜ) ⟨rG, hru⟩, kG} : Multiset RType) := by rw [hpair]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hkH_mem
      rcases hkH_mem with h | h
      · exact (toRType_fintype_eq _ _).trans h.symm
      · exact absurd h.symm hk_eq
    have hconstH : ∀ t ∈ leafDelTypes R2H rH, t = kG := fun t ht => by
      simp only [leafDelTypes, Multiset.mem_map] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      have hu' : u ∈ nonRootLeaves R2H rH := hu
      simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true] at hu'
      have hru : rH ≠ u := hu'.1.symm
      have hud : u.1 ≠ d := fun h => hru (Subtype.ext h.symm)
      have hdu' : H.degree u.1 = 1 := (leaf_in_sideSet_iff hH hdz1.symm u.2).mpr (Or.inr ⟨hud, hu'.2⟩)
      let v := σ.symm u.1
      have hσv : σ v = u.1 := σ.apply_symm_apply u.1
      have hv_bi : v ∈ biG := (hσ_bi v).mpr (hσv ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdu'⟩, u.2⟩)
      have hdv : G.degree v = 1 := (mem_filter.mp (mem_inter.mp hv_bi).1).2
      obtain ⟨hcv, hwv, hc_c, hw_c⟩ := (half_leaf_class hG hm_ge2 hw1 rfl hVm hotherG_lt hdv).2 (mem_inter.mp hv_bi).2
      obtain ⟨hdu1, hzu1, hd_c, hz_c⟩ := (half_leaf_class hH hm_ge2 hz1 hz1_card hWm hotherH_lt (hσv ▸ hdu')).2 (hσv ▸ u.2)
      obtain ⟨φ⟩ := cards v
      have hG' : (G.induce {v}ᶜ).IsTree := ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hdv, hG.isAcyclic.induce _⟩
      have hH' : (H.induce {σ v}ᶜ).IsTree := ⟨hH.connected.induce_compl_singleton_of_degree_eq_one (hσv ▸ hdu'), hH.isAcyclic.induce _⟩
      have hpair := bicenter_halves_iso hG' hH' φ (show (G.induce {v}ᶜ).Adj ⟨c, hcv⟩ ⟨w1, hwv⟩ from hcw1) hc_c hw_c
        (show (H.induce {σ v}ᶜ).Adj ⟨d, hdu1⟩ ⟨z1, hzu1⟩ from hdz1) hd_c hz_c
      have hsideG1 : toRType ((G.induce {v}ᶜ).induce (sideSet (G.induce {v}ᶜ) ⟨c, hcv⟩ ⟨w1, hwv⟩ : Set _))
          ⟨⟨w1, hwv⟩, self_mem_sideSet hG' (show (G.induce {v}ᶜ).Adj ⟨c, hcv⟩ ⟨w1, hwv⟩ from hcw1)⟩ = kG :=
        rIso_sideSet_leaf_out hG hdv ⟨c, hcv⟩ ⟨w1, hwv⟩ hcw1 (disjoint_left.mp (sideSet_disjoint G c w1).symm (mem_inter.mp hv_bi).2)
      have hsideH1 : toRType ((H.induce {σ v}ᶜ).induce (sideSet (H.induce {σ v}ᶜ) ⟨d, hdu1⟩ ⟨z1, hzu1⟩ : Set _))
          ⟨⟨z1, hzu1⟩, self_mem_sideSet hH' (show (H.induce {σ v}ᶜ).Adj ⟨d, hdu1⟩ ⟨z1, hzu1⟩ from hdz1)⟩ = kH :=
        rIso_sideSet_leaf_out hH (hσv ▸ hdu') ⟨d, hdu1⟩ ⟨z1, hzu1⟩ hdz1 (disjoint_left.mp (sideSet_disjoint H d z1).symm (hσv ▸ u.2))
      have hsideH2 : toRType ((H.induce {σ v}ᶜ).induce (sideSet (H.induce {σ v}ᶜ) ⟨z1, hzu1⟩ ⟨d, hdu1⟩ : Set _))
          ⟨⟨d, hdu1⟩, self_mem_sideSet hH' (show (H.induce {σ v}ᶜ).Adj ⟨z1, hzu1⟩ ⟨d, hdu1⟩ from hdz1.symm)⟩ = toRType (R2H.induce {u}ᶜ) ⟨rH, hru⟩ := by
        have h1 := rIso_sideSet_leaf_in hH hdz1.symm (hσv ▸ hdu') (hσv ▸ u.2) (hσv ▸ hud)
        rw [h1, toRType_eq_iff]
        refine ⟨⟨⟨fun x => ⟨x.1, fun h => x.2 (h.trans (Subtype.ext hσv.symm))⟩,
          fun x => ⟨x.1, fun h => x.2 (h.trans (Subtype.ext hσv))⟩,
          fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩, rfl⟩
      rw [hsideG1, hsideH1, hsideH2] at hpair
      rw [dif_pos hru]
      have hkG_mem : kG ∈ ({toRType (R2H.induce {u}ᶜ) ⟨rH, hru⟩, kH} : Multiset RType) := by rw [← hpair]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hkG_mem
      rcases hkG_mem with h | h
      · exact (toRType_fintype_eq _ _).trans h.symm
      · exact absurd h hk_eq
    obtain ⟨BG, hBG0⟩ := all_branches_eq_of_const_leafDel hR2G rG (by refine Nat.le_of_add_le_add_right (b := 1) ?_; rw [degree_root_sideSet hG hcw1.symm]; exact hdegc) hconstG
    obtain ⟨BH, hBH0⟩ := all_branches_eq_of_const_leafDel hR2H rH (by refine Nat.le_of_add_le_add_right (b := 1) ?_; rw [degree_root_sideSet hH hdz1.symm]; exact hdegd) hconstH
    have hBG : branches R2G rG = Multiset.replicate (G.degree c - 1) BG := by
      rw [hBG0]; congr 1; refine Nat.eq_sub_of_add_eq ?_; exact degree_root_sideSet hG hcw1.symm
    have hBH : branches R2H rH = Multiset.replicate (H.degree d - 1) BH := by
      rw [hBH0]; congr 1; refine Nat.eq_sub_of_add_eq ?_; exact degree_root_sideSet hH hdz1.symm
    -- Relate branches R2G rG to restG (and R2H rH to restH)!
    have hrestG_eq : restG = branches R2G rG := by
      dsimp only [restG]; rw [branches]
      have hnb : (R2G.neighborFinset rG).val.map Subtype.val = ((G.neighborFinset c).erase w1).val := by
        have : (R2G.neighborFinset rG).map ⟨Subtype.val, Subtype.val_injective⟩ = (G.neighborFinset c).erase w1 := by
          ext x; simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk, mem_erase]
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact ⟨fun h => by have hy' : y.1 ∈ sideSet G w1 c := Finset.mem_coe.mp y.2; rw [h] at hy'; exact other_notMem_sideSet hG hcw1.symm hy', hy⟩
          · rintro ⟨hxw, hcx⟩
            have hxin : x ∈ sideSet G w1 c := (mem_union.mp (sideSet_union hG hcw1 ▸ mem_univ x)).resolve_left fun h =>
              hxw (no_cross_edge hG hcw1 h (self_mem_sideSet hG hcw1.symm) hcx.symm).1
            exact ⟨⟨x, hxin⟩, hcx, rfl⟩
        rw [← this]; rfl
      rw [← hnb, Multiset.map_map]
      refine Multiset.map_congr rfl fun y hy => ?_
      have hcy : G.Adj c y.1 := mem_nb (G := R2G) hy
      have hyne : y.1 ≠ w1 := fun h => by have hy' : y.1 ∈ sideSet G w1 c := Finset.mem_coe.mp y.2; rw [h] at hy'; exact other_notMem_sideSet hG hcw1.symm hy'
      simp only [Function.comp_apply, dif_pos hcy, dif_pos (self_mem_sideSet hG hcy),
        dif_pos (show R2G.Adj rG y from hcy), dif_pos (self_mem_sideSet hR2G (show R2G.Adj rG y from hcy))]
      rw [toRType_eq_iff]
      -- sideSet R2G rG y = subtype of sideSet G c y.1
      have hss : ∀ z : ↑(sideSet G w1 c : Set V), z ∈ sideSet R2G rG y ↔ z.1 ∈ sideSet G c y.1 := fun z => by
        rw [mem_sideSet, mem_sideSet]
        have hdist : ∀ a b : ↑(sideSet G w1 c : Set V), R2G.dist a b = G.dist a.1 b.1 := fun a b => by
          obtain ⟨p, hp⟩ := hR2G.connected.exists_isPath a b
          have h1 := path_len_eq_dist hR2G hp
          let p' := p.map (Embedding.induce (G := G) (sideSet G w1 c : Set V)).toHom
          have h2 : p'.length = G.dist a.1 b.1 := path_len_eq_dist hG (hp.map (f := (Embedding.induce (G := G) (sideSet G w1 c : Set V)).toHom) (Embedding.induce (G := G) (sideSet G w1 c : Set V)).injective)
          rw [← h1, ← h2]; exact (Walk.length_map _ _).symm
        rw [hdist, hdist]
      refine ⟨⟨⟨fun x => ⟨⟨x.1, (mem_union.mp (sideSet_union hG hcw1 ▸ mem_univ x.1)).resolve_left fun h =>
            disjoint_left.mp (sideSet_disjoint_of_ne hG hcw1 hcy hyne.symm) h (Finset.mem_coe.mp x.2)⟩,
          (hss _).mpr (Finset.mem_coe.mp x.2)⟩,
        fun z => ⟨z.1.1, (hss z.1).mp (Finset.mem_coe.mp z.2)⟩,
        fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩, rfl⟩
    have hrestH_eq : restH = branches R2H rH := by
      dsimp only [restH]; rw [branches]
      have hnb : (R2H.neighborFinset rH).val.map Subtype.val = ((H.neighborFinset d).erase z1).val := by
        have : (R2H.neighborFinset rH).map ⟨Subtype.val, Subtype.val_injective⟩ = (H.neighborFinset d).erase z1 := by
          ext x; simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk, mem_erase]
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact ⟨fun h => by have hy' : y.1 ∈ sideSet H z1 d := Finset.mem_coe.mp y.2; rw [h] at hy'; exact other_notMem_sideSet hH hdz1.symm hy', hy⟩
          · rintro ⟨hxz, hdx⟩
            have hxin : x ∈ sideSet H z1 d := (mem_union.mp (sideSet_union hH hdz1 ▸ mem_univ x)).resolve_left fun h =>
              hxz (no_cross_edge hH hdz1 h (self_mem_sideSet hH hdz1.symm) hdx.symm).1
            exact ⟨⟨x, hxin⟩, hdx, rfl⟩
        rw [← this]; rfl
      rw [← hnb, Multiset.map_map]
      refine Multiset.map_congr rfl fun y hy => ?_
      have hdy : H.Adj d y.1 := mem_nb (G := R2H) hy
      have hyne : y.1 ≠ z1 := fun h => by have hy' : y.1 ∈ sideSet H z1 d := Finset.mem_coe.mp y.2; rw [h] at hy'; exact other_notMem_sideSet hH hdz1.symm hy'
      simp only [Function.comp_apply, dif_pos hdy, dif_pos (self_mem_sideSet hH hdy),
        dif_pos (show R2H.Adj rH y from hdy), dif_pos (self_mem_sideSet hR2H (show R2H.Adj rH y from hdy))]
      rw [toRType_eq_iff]
      have hss : ∀ z : ↑(sideSet H z1 d : Set W), z ∈ sideSet R2H rH y ↔ z.1 ∈ sideSet H d y.1 := fun z => by
        rw [mem_sideSet, mem_sideSet]
        have hdist : ∀ a b : ↑(sideSet H z1 d : Set W), R2H.dist a b = H.dist a.1 b.1 := fun a b => by
          obtain ⟨p, hp⟩ := hR2H.connected.exists_isPath a b
          have h1 := path_len_eq_dist hR2H hp
          let p' := p.map (Embedding.induce (G := H) (sideSet H z1 d : Set W)).toHom
          have h2 : p'.length = H.dist a.1 b.1 := path_len_eq_dist hH (hp.map (f := (Embedding.induce (G := H) (sideSet H z1 d : Set W)).toHom) (Embedding.induce (G := H) (sideSet H z1 d : Set W)).injective)
          rw [← h1, ← h2]; exact (Walk.length_map _ _).symm
        rw [hdist, hdist]
      refine ⟨⟨⟨fun x => ⟨⟨x.1, (mem_union.mp (sideSet_union hH hdz1 ▸ mem_univ x.1)).resolve_left fun h =>
            disjoint_left.mp (sideSet_disjoint_of_ne hH hdz1 hdy hyne.symm) h (Finset.mem_coe.mp x.2)⟩,
          (hss _).mpr (Finset.mem_coe.mp x.2)⟩,
        fun z => ⟨z.1.1, (hss z.1).mp (Finset.mem_coe.mp z.2)⟩,
        fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩, rfl⟩
    -- Pick any leaf u ∈ uniG: in G - u ≃g H - σ u, branches are replicate t BG + {kG - u} = replicate t BH + {kH - σ u}
    obtain ⟨u, hu_in, hdu⟩ := exists_leaf_in_sideSet hG hcw1
    have hu_uni : u ∈ uniG := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdu⟩, hu_in⟩
    have hσu_uni := (hσ_uni u).mp hu_uni
    have hdu' : H.degree (σ u) = 1 := (degree_eq_of_deck hV σ cards u).symm.trans hdu
    have hcu : c ≠ u := fun h => other_notMem_sideSet hG hcw1 (h ▸ hu_in)
    have hdu1 : d ≠ σ u := fun h => other_notMem_sideSet hH hdz1 (h ▸ (mem_inter.mp hσu_uni).2)
    have huw : u ≠ w1 := fun h => by
      have := (leaf_in_sideSet_iff hG hcw1 hu_in).mp hdu; rcases this with ⟨_, hc1⟩ | ⟨hne, _⟩; omega; exact hne h
    have hσuz : σ u ≠ z1 := fun h => by
      have := (leaf_in_sideSet_iff hH hdz1 (mem_inter.mp hσu_uni).2).mp hdu'; rcases this with ⟨_, hc1⟩ | ⟨hne, _⟩; omega; exact hne h
    have hbr_u := huni_br_eq u hu_uni hcu hdu1
    rw [branches_leaf_del_eq hG hw1 hdu hu_in, dif_neg huw,
      branches_leaf_del_eq hH hz1 hdu' (mem_inter.mp hσu_uni).2, dif_neg hσuz] at hbr_u
    change _ ::ₘ restG = _ ::ₘ restH at hbr_u
    rw [hrestG_eq, hrestH_eq, hBG, hBH] at hbr_u
    have hBG_eq_BH : BG = BH := by
      by_contra hne
      have hcnt := congrArg (Multiset.count BG) hbr_u
      simp only [Multiset.count_cons, Multiset.count_replicate, ↓reduceIte, Ne.symm hne] at hcnt
      split_ifs at hcnt <;> omega
    have hR2_br : branches R2G rG = branches R2H rH := by
      rw [hBG, hBH, hBG_eq_BH, degree_eq_of_deck hV σ cards c]
    have hR2_iso := iso_of_branches_eq hR2G hR2H hR2_br
    have hld_R2 : leafDelTypes R2G rG = leafDelTypes R2H rH := leafDelTypes_congr hR2_iso
    have hcard_R2G : Fintype.card ↑(sideSet G w1 c : Set V) = m + 1 := by
      have hadd := sideSet_card_add hG hcw1; simp [Fintype.card_coe]; omega
    obtain ⟨u0, hu0⟩ := exists_nonRootLeaf_of_two_le hR2G (by omega) rG
    have hru0 : rG ≠ u0 := by
      simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true] at hu0; exact hu0.1.symm
    let t0 := toRType (R2G.induce {u0}ᶜ) ⟨rG, hru0⟩
    have ht0_G : t0 ∈ leafDelTypes R2G rG := Multiset.mem_map.mpr ⟨u0, hu0, by dsimp only [t0]; rw [dif_pos hru0]; exact toRType_fintype_eq _ _⟩
    have ht0_H : t0 ∈ leafDelTypes R2H rH := hld_R2 ▸ ht0_G
    exact absurd ((hconstH t0 ht0_H).symm.trans (hconstG t0 ht0_G)) hk_eq

private lemma branches_sideSet_eq_erase {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {c w1 : V} (hw1 : w1 ∈ T.neighborFinset c) :
    branches (T.induce (sideSet T w1 c : Set V)) ⟨c, self_mem_sideSet hT (mem_nb hw1).symm⟩ =
    ((T.neighborFinset c).erase w1).val.map (fun w =>
      if _h : T.Adj c w then
        if hm : w ∈ sideSet T c w then toRType (T.induce (sideSet T c w : Set V)) ⟨w, hm⟩
        else toRType (⊥ : SimpleGraph (Fin 1)) 0
      else toRType (⊥ : SimpleGraph (Fin 1)) 0) := by
  have hcw1 : T.Adj c w1 := mem_nb hw1
  let R := T.induce (sideSet T w1 c : Set V)
  let r : ↑(sideSet T w1 c : Set V) := ⟨c, self_mem_sideSet hT hcw1.symm⟩
  have hR : R.IsTree := sideSet_isTree hT hcw1.symm
  rw [branches]
  have hnb : (R.neighborFinset r).val.map Subtype.val = ((T.neighborFinset c).erase w1).val := by
    have : (R.neighborFinset r).map ⟨Subtype.val, Subtype.val_injective⟩ = (T.neighborFinset c).erase w1 := by
      ext x; simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk, mem_erase]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨fun h => by have hy' : y.1 ∈ sideSet T w1 c := Finset.mem_coe.mp y.2; rw [h] at hy'; exact other_notMem_sideSet hT hcw1.symm hy', hy⟩
      · rintro ⟨hxw, hcx⟩
        have hxin : x ∈ sideSet T w1 c := (mem_union.mp (sideSet_union hT hcw1 ▸ mem_univ x)).resolve_left fun h =>
          hxw (no_cross_edge hT hcw1 h (self_mem_sideSet hT hcw1.symm) hcx.symm).1
        exact ⟨⟨x, hxin⟩, hcx, rfl⟩
    rw [← this]; rfl
  rw [← hnb, Multiset.map_map]
  refine Multiset.map_congr rfl fun y hy => ?_
  have hcy : T.Adj c y.1 := mem_nb (G := R) hy
  have hyne : y.1 ≠ w1 := fun h => by have hy' : y.1 ∈ sideSet T w1 c := Finset.mem_coe.mp y.2; rw [h] at hy'; exact other_notMem_sideSet hT hcw1.symm hy'
  dsimp only [Function.comp_apply]
  rw [dif_pos (show R.Adj r y from hcy), dif_pos (self_mem_sideSet hR (show R.Adj r y from hcy)),
    dif_pos hcy, dif_pos (self_mem_sideSet hT hcy), toRType_eq_iff]
  have hss : ∀ z : ↑(sideSet T w1 c : Set V), z ∈ sideSet R r y ↔ z.1 ∈ sideSet T c y.1 := fun z => by
    rw [mem_sideSet, mem_sideSet]
    have hdist : ∀ a b : ↑(sideSet T w1 c : Set V), R.dist a b = T.dist a.1 b.1 := fun a b => by
      obtain ⟨p, hp⟩ := hR.connected.exists_isPath a b
      have h1 := path_len_eq_dist hR hp
      let p' := p.map (Embedding.induce (G := T) (sideSet T w1 c : Set V)).toHom
      have h2 : p'.length = T.dist a.1 b.1 := path_len_eq_dist hT (hp.map (f := (Embedding.induce (G := T) (sideSet T w1 c : Set V)).toHom) (Embedding.induce (G := T) (sideSet T w1 c : Set V)).injective)
      rw [← h1, ← h2]; exact (Walk.length_map _ _).symm
    rw [hdist, hdist]
  refine ⟨⟨⟨fun z => ⟨z.1.1, (hss z.1).mp (Finset.mem_coe.mp z.2)⟩,
    fun x => ⟨⟨x.1, (mem_union.mp (sideSet_union hT hcw1 ▸ mem_univ x.1)).resolve_left fun h =>
        disjoint_left.mp (sideSet_disjoint_of_ne hT hcw1 hcy hyne.symm) h (Finset.mem_coe.mp x.2)⟩,
      (hss _).mpr (Finset.mem_coe.mp x.2)⟩,
    fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩, rfl⟩

private lemma branch_stem_lt_of_deg3 {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {c w v : V} (hcw : T.Adj c w) (hv : v ∈ sideSet T c w) (hdegv : 3 ≤ T.degree v) :
    stemR (toRType (T.induce (sideSet T c w : Set V)) ⟨w, self_mem_sideSet hT hcw⟩) < (sideSet T c w).card := by
  let Ts := T.induce (sideSet T c w : Set V)
  let r : ↑(sideSet T c w : Set V) := ⟨w, self_mem_sideSet hT hcw⟩
  have hTs : Ts.IsTree := sideSet_isTree hT hcw
  have hcard : Fintype.card ↑(sideSet T c w : Set V) = (sideSet T c w).card := by simp [Fintype.card_coe]
  rw [stemR_toRType]
  have hbr : (branchingSet Ts r).Nonempty := by
    refine ⟨⟨v, hv⟩, ?_⟩
    simp only [branchingSet, mem_filter, mem_univ, true_and]
    by_cases hvw : v = w
    · subst hvw
      left; refine ⟨rfl, ?_⟩
      refine Nat.le_of_add_le_add_right (b := 1) ?_
      rw [degree_root_sideSet hT hcw]; exact hdegv
    · right; refine ⟨fun h => hvw (congrArg Subtype.val h), ?_⟩
      dsimp only [Ts]; rw [degree_sideSet_eq hT hcw hv hvw]; exact hdegv
  have hlt := stemVal_lt_card_of_branching hTs r hbr
  rw [hcard] at hlt
  change stemVal Ts r < (sideSet T c w).card; omega

private lemma attachDelTypes_stem_gt {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree)
    (r : α) {k : ℕ} (hc : Fintype.card α = k) {t : RType} (ht : t ∈ attachDelTypes T r) :
    stemR (toRType T r) ≤ stemR t ∧ (stemR (toRType T r) < k → stemR (toRType T r) < stemR t) := by
  simp only [attachDelTypes, Multiset.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hu' : u ∈ nonRootLeaves T r := hu
  simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true] at hu'
  have hru : r ≠ u := hu'.1.symm
  rw [dif_pos hru, attachRoot, stemR_toRType, stemR_toRType, ← hc]
  exact stemVal_attach_leafDel hT r hu

private lemma symmetric_half_leaf_pair {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree)
    {c w1 w2 : α} {m : ℕ} (hm : 2 ≤ m) (hcard : Fintype.card α = 2 * m + 1)
    (hw1 : w1 ∈ T.neighborFinset c) (hw2 : w2 ∈ T.neighborFinset c) (hw21 : w2 ≠ w1)
    (hdegc : T.degree c = 2) (hw1_card : (sideSet T c w1).card = m) (hw2_card : (sideSet T c w2).card = m)
    {u : α} (hdu : T.degree u = 1) (hu_in : u ∈ sideSet T c w2) :
    let T' := T.induce {u}ᶜ
    let hT' : T'.IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdu, hT.isAcyclic.induce _⟩
    ∃ (hcu : c ≠ u) (hw1u : w1 ≠ u) (huw2 : u ≠ w2),
      IsCentroid T' ⟨c, hcu⟩ ∧ IsCentroid T' ⟨w1, hw1u⟩ ∧
      ({toRType (T'.induce (sideSet T' ⟨w1, hw1u⟩ ⟨c, hcu⟩ : Set _)) ⟨⟨c, hcu⟩, self_mem_sideSet hT' (show T'.Adj ⟨w1, hw1u⟩ ⟨c, hcu⟩ from (mem_nb (G := T) hw1).symm)⟩,
        toRType (T'.induce (sideSet T' ⟨c, hcu⟩ ⟨w1, hw1u⟩ : Set _)) ⟨⟨w1, hw1u⟩, self_mem_sideSet hT' (show T'.Adj ⟨c, hcu⟩ ⟨w1, hw1u⟩ from mem_nb (G := T) hw1)⟩} : Multiset RType) =
      {toRType (T.induce (sideSet T c w1 : Set α)) ⟨w1, self_mem_sideSet hT (mem_nb hw1)⟩,
       attachRoot ((T.induce (sideSet T c w2 : Set α)).induce ({⟨u, hu_in⟩}ᶜ : Set ↑(sideSet T c w2 : Set α)))
         ⟨⟨w2, self_mem_sideSet hT (mem_nb hw2)⟩, fun h => huw2 (congrArg Subtype.val h).symm⟩} := by
  intro T' hT'
  have hcw1 := mem_nb hw1; have hcw2 := mem_nb hw2
  have hcu : c ≠ u := fun h => other_notMem_sideSet hT hcw2 (h ▸ hu_in)
  have hw1u : w1 ≠ u := fun h => disjoint_left.mp (sideSet_disjoint_of_ne hT hcw1 hcw2 hw21.symm)
    (self_mem_sideSet hT hcw1) (h ▸ hu_in)
  have huw2 : u ≠ w2 := fun h => by
    have := (leaf_in_sideSet_iff hT hcw2 hu_in).mp hdu
    rcases this with ⟨_, hc1⟩ | ⟨hne, _⟩; omega; exact hne h
  have hcard' : Fintype.card ↑({u}ᶜ : Set α) = 2 * m := by
    rw [card_compl_singleton]; omega
  have hside_card : (sideSet T' ⟨c, hcu⟩ ⟨w1, hw1u⟩).card = m := by
    rw [← hw1_card]
    refine Finset.card_bij (fun z _ => z.1) (fun z hz => by rw [sideSet_induce_leaf hT hdu] at hz; exact (mem_filter.mp hz).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ?_)
    have hzu : z ≠ u := fun h => disjoint_left.mp (sideSet_disjoint_of_ne hT hcw1 hcw2 hw21.symm) hz (h ▸ hu_in)
    exact ⟨⟨z, hzu⟩, by rw [sideSet_induce_leaf hT hdu]; exact mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩
  have hbi := bicentroid_of_half_side hT' (show T'.Adj ⟨c, hcu⟩ ⟨w1, hw1u⟩ from hcw1) (by omega)
  refine ⟨hcu, hw1u, huw2, hbi.1, hbi.2, ?_⟩
  have h1 := rIso_sideSet_leaf_out hT hdu ⟨c, hcu⟩ ⟨w1, hw1u⟩ hcw1
    (disjoint_left.mp (sideSet_disjoint_of_ne hT hcw1 hcw2 hw21.symm).symm hu_in)
  have h2 := rIso_attach_side_leaf hT hcw1 hcw2 hw21.symm hdegc hdu hu_in huw2
  rw [h1, h2, Multiset.pair_comm]

private def leafBicenterPair {α : Type*} [Fintype α] (T : SimpleGraph α) (u : α) : Multiset RType :=
  if h : ∃ (a b : ↑({u}ᶜ : Set α)), (T.induce {u}ᶜ).Adj a b ∧ IsCentroid (T.induce {u}ᶜ) a ∧ IsCentroid (T.induce {u}ᶜ) b then
    let a := h.choose; let b := h.choose_spec.choose
    if hT' : (T.induce {u}ᶜ).IsTree then
      {toRType ((T.induce {u}ᶜ).induce (sideSet (T.induce {u}ᶜ) b a : Set _)) ⟨a, self_mem_sideSet hT' h.choose_spec.choose_spec.1.symm⟩,
       toRType ((T.induce {u}ᶜ).induce (sideSet (T.induce {u}ᶜ) a b : Set _)) ⟨b, self_mem_sideSet hT' h.choose_spec.choose_spec.1⟩}
    else 0
  else 0

private lemma symmetric_half_side_map {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree)
    {c w1 w2 : α} {m : ℕ} (hm : 2 ≤ m) (hcard : Fintype.card α = 2 * m + 1)
    (hw1 : w1 ∈ T.neighborFinset c) (hw2 : w2 ∈ T.neighborFinset c) (hw21 : w2 ≠ w1)
    (hdegc : T.degree c = 2) (hw1_card : (sideSet T c w1).card = m) (hw2_card : (sideSet T c w2).card = m) :
    (((univ.filter fun u : α => T.degree u = 1) ∩ sideSet T c w2).val.map (leafBicenterPair T)) =
    (attachDelTypes (T.induce (sideSet T c w2 : Set α)) ⟨w2, self_mem_sideSet hT (mem_nb hw2)⟩).map
      (fun t => ({toRType (T.induce (sideSet T c w1 : Set α)) ⟨w1, self_mem_sideSet hT (mem_nb hw1)⟩, t} : Multiset RType)) := by
  have hcw1 := mem_nb hw1; have hcw2 := mem_nb hw2
  let B2 := T.induce (sideSet T c w2 : Set α)
  let r2 : ↑(sideSet T c w2 : Set α) := ⟨w2, self_mem_sideSet hT hcw2⟩
  rw [attachDelTypes, Multiset.map_map]
  have hnrl : ((univ.filter fun u : α => T.degree u = 1) ∩ sideSet T c w2).val = (nonRootLeaves B2 r2).val.map Subtype.val := by
    have : (univ.filter fun u : α => T.degree u = 1) ∩ sideSet T c w2 = (nonRootLeaves B2 r2).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext u; simp only [mem_inter, mem_map, Function.Embedding.coeFn_mk, nonRootLeaves, mem_filter, mem_erase, mem_univ, true_and, and_true]
      constructor
      · rintro ⟨hdu, hu2⟩
        have huw : u ≠ w2 := fun h => by
          have := (leaf_in_sideSet_iff hT hcw2 hu2).mp hdu; rcases this with ⟨_, hc1⟩ | ⟨hne, _⟩; omega; exact hne h
        exact ⟨⟨u, hu2⟩, ⟨fun h => huw (congrArg Subtype.val h), by dsimp only [B2]; rw [degree_sideSet_eq hT hcw2 hu2 huw]; exact hdu⟩, rfl⟩
      · rintro ⟨y, ⟨hyr, hds⟩, rfl⟩
        have hyw : y.1 ≠ w2 := fun h => hyr (Subtype.ext h)
        exact ⟨(leaf_in_sideSet_iff hT hcw2 y.2).mpr (Or.inr ⟨hyw, hds⟩), y.2⟩
    rw [this]; rfl
  rw [hnrl, Multiset.map_map]
  refine Multiset.map_congr rfl fun y hy => ?_
  rcases y with ⟨y1, y2⟩
  have hy' : (⟨y1, y2⟩ : ↑(sideSet T c w2 : Set α)) ∈ nonRootLeaves B2 r2 := hy
  simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true] at hy'
  have hyw : y1 ≠ w2 := fun h => hy'.1 (Subtype.ext h)
  have hdu : T.degree y1 = 1 := (leaf_in_sideSet_iff hT hcw2 y2).mpr (Or.inr ⟨hyw, hy'.2⟩)
  have hT' : (T.induce {y1}ᶜ).IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdu, hT.isAcyclic.induce _⟩
  obtain ⟨hcu, hw1u, _, hc_c, hw1_c, hpeq⟩ := symmetric_half_leaf_pair hT hm hcard hw1 hw2 hw21 hdegc hw1_card hw2_card hdu y2
  have hex : ∃ (a b : ↑({y1}ᶜ : Set α)), (T.induce {y1}ᶜ).Adj a b ∧ IsCentroid (T.induce {y1}ᶜ) a ∧ IsCentroid (T.induce {y1}ᶜ) b :=
    ⟨⟨c, hcu⟩, ⟨w1, hw1u⟩, hcw1, hc_c, hw1_c⟩
  dsimp only [Function.comp_apply]
  rw [dif_pos hy'.1.symm]
  have hpv : leafBicenterPair T y1 =
      {toRType (T.induce (sideSet T c w1 : Set α)) ⟨w1, self_mem_sideSet hT hcw1⟩,
       attachRoot (B2.induce ({⟨y1, y2⟩}ᶜ : Set _)) ⟨r2, fun h => hyw (congrArg Subtype.val h).symm⟩} := by
    simp only [leafBicenterPair, dif_pos hex, dif_pos hT']
    exact (bicenter_halves_iso hT' hT' Iso.refl hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2.1 hex.choose_spec.choose_spec.2.2
      (show (T.induce {y1}ᶜ).Adj ⟨c, hcu⟩ ⟨w1, hw1u⟩ from hcw1) hc_c hw1_c).trans hpeq
  rw [hpv]; congr 1; congr 1; exact attachRoot_fintype_eq _ _

private lemma symmetric_half_leaves_map {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree)
    {c w1 w2 : α} {m : ℕ} (hm : 2 ≤ m) (hcard : Fintype.card α = 2 * m + 1)
    (hw1 : w1 ∈ T.neighborFinset c) (hw2 : w2 ∈ T.neighborFinset c) (hw21 : w2 ≠ w1)
    (hdegc : T.degree c = 2) (hnb : T.neighborFinset c = {w1, w2})
    (hw1_card : (sideSet T c w1).card = m) (hw2_card : (sideSet T c w2).card = m) :
    (univ.filter fun u : α => T.degree u = 1).val.map (leafBicenterPair T) =
    (attachDelTypes (T.induce (sideSet T c w2 : Set α)) ⟨w2, self_mem_sideSet hT (mem_nb hw2)⟩).map
      (fun t => ({toRType (T.induce (sideSet T c w1 : Set α)) ⟨w1, self_mem_sideSet hT (mem_nb hw1)⟩, t} : Multiset RType)) +
    (attachDelTypes (T.induce (sideSet T c w1 : Set α)) ⟨w1, self_mem_sideSet hT (mem_nb hw1)⟩).map
      (fun t => ({toRType (T.induce (sideSet T c w2 : Set α)) ⟨w2, self_mem_sideSet hT (mem_nb hw2)⟩, t} : Multiset RType)) := by
  let leaves := univ.filter fun u : α => T.degree u = 1
  have hpart : leaves = (leaves ∩ sideSet T c w2) ∪ (leaves ∩ sideSet T c w1) := by
    ext u; simp only [mem_union, mem_inter]
    constructor
    · intro hu
      have huc : u ≠ c := fun h => by subst h; have := (mem_filter.mp hu).2; omega
      have := sideSet_biUnion hT c ▸ mem_univ u
      rcases mem_insert.mp this with rfl | h'
      · exact absurd rfl huc
      · rw [hnb] at h'; obtain ⟨w, hw, huw⟩ := mem_biUnion.mp h'
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
        · exact Or.inr ⟨hu, huw⟩
        · exact Or.inl ⟨hu, huw⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hdisj : Disjoint (leaves ∩ sideSet T c w2) (leaves ∩ sideSet T c w1) :=
    Disjoint.mono inter_subset_right inter_subset_right (sideSet_disjoint_of_ne hT (mem_nb hw2) (mem_nb hw1) hw21)
  have hval : leaves.val = (leaves ∩ sideSet T c w2).val + (leaves ∩ sideSet T c w1).val := by
    conv_lhs => rw [hpart, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val]
  change leaves.val.map (leafBicenterPair T) = _
  rw [hval, Multiset.map_add,
    symmetric_half_side_map hT hm hcard hw1 hw2 hw21 hdegc hw1_card hw2_card,
    symmetric_half_side_map hT hm hcard hw2 hw1 hw21.symm hdegc hw2_card hw1_card]

private lemma symmetric_half {V W : Type*} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (σ : V ≃ W)
    (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (c w1 : V) (hw1 : w1 ∈ G.neighborFinset c)
    (hhalf : 2 * (sideSet G c w1).card = Fintype.card V - 1) (hdegc : G.degree c = 2)
    (hnotpath : ∃ v : V, 3 ≤ G.degree v) :
    Nonempty (G ≃g H) := by
  have hVW : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  let d := σ c
  let m := (sideSet G c w1).card
  have hVm : Fintype.card V = 2 * m + 1 := by omega
  have hWm : Fintype.card W = 2 * m + 1 := by omega
  have hdegd : H.degree d = 2 := by rw [← degree_eq_of_deck hV σ cards c]; exact hdegc
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt; push Not at hlt
    have hpos : 0 < m := card_pos.mpr ⟨w1, self_mem_sideSet hG (mem_nb hw1)⟩
    obtain ⟨v, hv⟩ := hnotpath
    have hle : G.degree v ≤ Fintype.card V - 1 := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset v ⊆ univ.erase v := fun x hx =>
        mem_erase.mpr ⟨(mem_nb hx).ne', mem_univ _⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ])
    omega
  -- Extract the second neighbor w2 of c in G, and the two neighbors z1, z2 of d in H
  have hw2_ex : ∃ w2 ∈ G.neighborFinset c, w2 ≠ w1 :=
    Finset.exists_mem_ne (by rw [card_neighborFinset_eq_degree]; omega) w1
  obtain ⟨w2, hw2, hw21⟩ := hw2_ex
  have hnbG : G.neighborFinset c = {w1, w2} := by
    have hsub : ({w1, w2} : Finset V) ⊆ G.neighborFinset c := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hw1; exact hw2
    exact (eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdegc, card_pair hw21.symm])).symm
  have hw2_card : (sideSet G c w2).card = m := by
    have hsum := sum_sideSet_cards hG c
    rw [hnbG, sum_pair hw21.symm] at hsum; omega
  obtain ⟨φc⟩ := cards c
  have hsizes := card_sizes_eq_of_deck hG hH φc
  have hz1_ex : ∃ z1 ∈ H.neighborFinset d, (sideSet H d z1).card = m := by
    have hmem : m ∈ (H.neighborFinset d).val.map (fun w => (sideSet H d w).card) :=
      hsizes ▸ Multiset.mem_map.mpr ⟨w1, hw1, rfl⟩
    obtain ⟨z1, hz1, heq⟩ := Multiset.mem_map.mp hmem; exact ⟨z1, hz1, heq⟩
  obtain ⟨z1, hz1, hz1_card⟩ := hz1_ex
  have hz2_ex : ∃ z2 ∈ H.neighborFinset d, z2 ≠ z1 :=
    Finset.exists_mem_ne (by rw [card_neighborFinset_eq_degree]; omega) z1
  obtain ⟨z2, hz2, hz21⟩ := hz2_ex
  have hnbH : H.neighborFinset d = {z1, z2} := by
    have hsub : ({z1, z2} : Finset W) ⊆ H.neighborFinset d := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hz1; exact hz2
    exact (eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdegd, card_pair hz21.symm])).symm
  have hz2_card : (sideSet H d z2).card = m := by
    have hsum := sum_sideSet_cards hH d
    rw [hnbH, sum_pair hz21.symm] at hsum; omega
  have hcw1 := mem_nb hw1; have hcw2 := mem_nb hw2
  have hdz1 := mem_nb hz1; have hdz2 := mem_nb hz2
  let B1G := G.induce (sideSet G c w1 : Set V); let B2G := G.induce (sideSet G c w2 : Set V)
  let B1H := H.induce (sideSet H d z1 : Set W); let B2H := H.induce (sideSet H d z2 : Set W)
  let r1G : ↑(sideSet G c w1 : Set V) := ⟨w1, self_mem_sideSet hG hcw1⟩
  let r2G : ↑(sideSet G c w2 : Set V) := ⟨w2, self_mem_sideSet hG hcw2⟩
  let r1H : ↑(sideSet H d z1 : Set W) := ⟨z1, self_mem_sideSet hH hdz1⟩
  let r2H : ↑(sideSet H d z2 : Set W) := ⟨z2, self_mem_sideSet hH hdz2⟩
  let a1 := toRType B1G r1G; let a2 := toRType B2G r2G
  let b1 := toRType B1H r1H; let b2 := toRType B2H r2H
  let D1 := attachDelTypes B1G r1G; let D2 := attachDelTypes B2G r2G
  let E1 := attachDelTypes B1H r1H; let E2 := attachDelTypes B2H r2H
  have ha1 : a1.1 = m := by simp [a1, toRType_fst, B1G, Fintype.card_coe, m]
  have ha2 : a2.1 = m := by simp [a2, toRType_fst, B2G, Fintype.card_coe, hw2_card]
  have hb1 : b1.1 = m := by simp [b1, toRType_fst, B1H, Fintype.card_coe, hz1_card]
  have hb2 : b2.1 = m := by simp [b2, toRType_fst, B2H, Fintype.card_coe, hz2_card]
  have hnot_all_path : stemR a1 < m ∨ stemR a2 < m := by
    obtain ⟨v, hv⟩ := hnotpath
    have hvc : v ≠ c := fun h => by subst h; omega
    have hv' := sideSet_biUnion hG c ▸ mem_univ v
    rcases mem_insert.mp hv' with rfl | hv''
    · exact absurd rfl hvc
    · rw [hnbG] at hv''
      obtain ⟨w, hw, hvw⟩ := mem_biUnion.mp hv''
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Or.inl (branch_stem_lt_of_deg3 hG hcw1 hvw hv)
      · exact Or.inr (hw2_card ▸ branch_stem_lt_of_deg3 hG hcw2 hvw hv)
  -- Helper for attachDelTypes properties on any m-tree
  have hD1_ne : 0 < D1.card := by
    dsimp only [D1]; rw [attachDelTypes, Multiset.card_map]
    exact card_pos.mpr (exists_nonRootLeaf_of_two_le (sideSet_isTree hG hcw1) (by simp [Fintype.card_coe]; omega) r1G)
  have hD2_ne : 0 < D2.card := by
    dsimp only [D2]; rw [attachDelTypes, Multiset.card_map]
    exact card_pos.mpr (exists_nonRootLeaf_of_two_le (sideSet_isTree hG hcw2) (by simp [Fintype.card_coe, hw2_card]; omega) r2G)
  have hE1_ne : 0 < E1.card := by
    dsimp only [E1]; rw [attachDelTypes, Multiset.card_map]
    exact card_pos.mpr (exists_nonRootLeaf_of_two_le (sideSet_isTree hH hdz1) (by simp [Fintype.card_coe, hz1_card]; omega) r1H)
  have hE2_ne : 0 < E2.card := by
    dsimp only [E2]; rw [attachDelTypes, Multiset.card_map]
    exact card_pos.mpr (exists_nonRootLeaf_of_two_le (sideSet_isTree hH hdz2) (by simp [Fintype.card_coe, hz2_card]; omega) r2H)
  have hD1_gt : ∀ t ∈ D1, stemR a1 ≤ stemR t ∧ (stemR a1 < m → stemR a1 < stemR t) := fun t ht =>
    attachDelTypes_stem_gt (sideSet_isTree hG hcw1) r1G (by simp [Fintype.card_coe]; rfl) ht
  have hD2_gt : ∀ t ∈ D2, stemR a2 ≤ stemR t ∧ (stemR a2 < m → stemR a2 < stemR t) := fun t ht =>
    attachDelTypes_stem_gt (sideSet_isTree hG hcw2) r2G (by simp [Fintype.card_coe, hw2_card]) ht
  have hE1_gt : ∀ t ∈ E1, stemR b1 ≤ stemR t ∧ (stemR b1 < m → stemR b1 < stemR t) := fun t ht =>
    attachDelTypes_stem_gt (sideSet_isTree hH hdz1) r1H (by simp [Fintype.card_coe, hz1_card]) ht
  have hE2_gt : ∀ t ∈ E2, stemR b2 ≤ stemR t ∧ (stemR b2 < m → stemR b2 < stemR t) := fun t ht =>
    attachDelTypes_stem_gt (sideSet_isTree hH hdz2) r2H (by simp [Fintype.card_coe, hz2_card]) ht
  have hD_eq : ∀ {x y : RType} {Dx Dy : Multiset RType},
      (x = a1 ∧ Dx = D1 ∨ x = a2 ∧ Dx = D2) →
      (y = b1 ∧ Dy = E1 ∨ y = b2 ∧ Dy = E2) → x = y → Dx = Dy := by
    rintro x y Dx Dy (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hxy <;>
      exact attachDelTypes_congr (toRType_eq_iff.mp hxy)
  -- Express bicenter-pair multiset across all leaves of G and H
  let leavesG := univ.filter fun u : V => G.degree u = 1
  let leavesH := univ.filter fun u : W => H.degree u = 1
  have hleaves_eq : leavesG.val.map (leafBicenterPair G) = leavesH.val.map (leafBicenterPair H) := by
    have hmap : leavesH.val = leavesG.val.map σ := by
      have : leavesH = leavesG.map σ.toEmbedding := by
        ext w; simp only [leavesG, leavesH, mem_filter, mem_univ, true_and, mem_map]
        exact ⟨fun hd => ⟨σ.symm w, by rw [degree_eq_of_deck hV σ cards, Equiv.apply_symm_apply]; exact hd, Equiv.apply_symm_apply _ _⟩,
          fun ⟨v, hd, hv⟩ => hv ▸ (degree_eq_of_deck hV σ cards v).symm.trans hd⟩
      rw [this]; rfl
    rw [hmap, Multiset.map_map]
    refine Multiset.map_congr rfl fun u hu => ?_
    have hdu : G.degree u = 1 := (mem_filter.mp hu).2
    have hdu' : H.degree (σ u) = 1 := (degree_eq_of_deck hV σ cards u).symm.trans hdu
    have hG' : (G.induce {u}ᶜ).IsTree := ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hdu, hG.isAcyclic.induce _⟩
    have hH' : (H.induce {σ u}ᶜ).IsTree := ⟨hH.connected.induce_compl_singleton_of_degree_eq_one hdu', hH.isAcyclic.induce _⟩
    have huc : u ≠ c := fun h => by subst h; omega
    have hu_side : u ∈ sideSet G c w1 ∨ u ∈ sideSet G c w2 := by
      have := sideSet_biUnion hG c ▸ mem_univ u
      rcases mem_insert.mp this with rfl | h'
      · exact absurd rfl huc
      · rw [hnbG] at h'; obtain ⟨w, hw, huw⟩ := mem_biUnion.mp h'
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact Or.inl huw; exact Or.inr huw
    have hexG : ∃ (a b : ↑({u}ᶜ : Set V)), (G.induce {u}ᶜ).Adj a b ∧ IsCentroid (G.induce {u}ᶜ) a ∧ IsCentroid (G.induce {u}ᶜ) b := by
      rcases hu_side with hu1 | hu2
      · obtain ⟨hcu, hw2u, _, hc_c, hw2_c, _⟩ := symmetric_half_leaf_pair hG hm_ge2 hVm hw2 hw1 hw21.symm hdegc hw2_card rfl hdu hu1
        exact ⟨⟨c, hcu⟩, ⟨w2, hw2u⟩, hcw2, hc_c, hw2_c⟩
      · obtain ⟨hcu, hw1u, _, hc_c, hw1_c, _⟩ := symmetric_half_leaf_pair hG hm_ge2 hVm hw1 hw2 hw21 hdegc rfl hw2_card hdu hu2
        exact ⟨⟨c, hcu⟩, ⟨w1, hw1u⟩, hcw1, hc_c, hw1_c⟩
    obtain ⟨φ⟩ := cards u
    have hexH : ∃ (a b : ↑({σ u}ᶜ : Set W)), (H.induce {σ u}ᶜ).Adj a b ∧ IsCentroid (H.induce {σ u}ᶜ) a ∧ IsCentroid (H.induce {σ u}ᶜ) b :=
      ⟨φ hexG.choose, φ hexG.choose_spec.choose, φ.map_rel_iff.mpr hexG.choose_spec.choose_spec.1,
        isCentroid_map_iso φ hexG.choose_spec.choose_spec.2.1, isCentroid_map_iso φ hexG.choose_spec.choose_spec.2.2⟩
    simp only [Function.comp_apply, leafBicenterPair, dif_pos hexG, dif_pos hexH, dif_pos hG', dif_pos hH']
    exact bicenter_halves_iso hG' hH' φ hexG.choose_spec.choose_spec.1 hexG.choose_spec.choose_spec.2.1 hexG.choose_spec.choose_spec.2.2
      hexH.choose_spec.choose_spec.1 hexH.choose_spec.choose_spec.2.1 hexH.choose_spec.choose_spec.2.2
  have hLHS : leavesG.val.map (leafBicenterPair G) = D2.map (fun t => ({a1, t} : Multiset RType)) + D1.map (fun t => ({a2, t} : Multiset RType)) :=
    symmetric_half_leaves_map hG hm_ge2 hVm hw1 hw2 hw21 hdegc hnbG rfl hw2_card
  have hRHS : leavesH.val.map (leafBicenterPair H) = E2.map (fun t => ({b1, t} : Multiset RType)) + E1.map (fun t => ({b2, t} : Multiset RType)) :=
    symmetric_half_leaves_map hH hm_ge2 hWm hz1 hz2 hz21 hdegd hnbH hz1_card hz2_card
  have hdeck : D2.map (fun t => ({a1, t} : Multiset RType)) + D1.map (fun t => ({a2, t} : Multiset RType)) =
      E2.map (fun t => ({b1, t} : Multiset RType)) + E1.map (fun t => ({b2, t} : Multiset RType)) :=
    hLHS.symm.trans (hleaves_eq.trans hRHS)
  have hpair_eq := reconstruct_pair_of_stem hm_ge2 ha1 ha2 hb1 hb2 hnot_all_path
    hD1_ne hD2_ne hE1_ne hE2_ne hD1_gt hD2_gt hE1_gt hE2_gt hD_eq hdeck
  have hbr_eq : branches G c = branches H d := by
    rw [branches, branches, hnbG, hnbH]
    have hvG : ({w1, w2} : Finset V).val = w1 ::ₘ {w2} := Finset.insert_val_of_notMem (by simp [hw21.symm])
    have hvH : ({z1, z2} : Finset W).val = z1 ::ₘ {z2} := Finset.insert_val_of_notMem (by simp [hz21.symm])
    rw [hvG, hvH]
    simp only [Multiset.map_cons, Multiset.map_singleton, dif_pos hcw1, dif_pos hcw2, dif_pos hdz1, dif_pos hdz2,
      dif_pos (self_mem_sideSet hG hcw1), dif_pos (self_mem_sideSet hG hcw2),
      dif_pos (self_mem_sideSet hH hdz1), dif_pos (self_mem_sideSet hH hdz2)]
    exact hpair_eq
  exact ⟨(iso_of_branches_eq hG hH hbr_eq).choose⟩

private lemma bicentroid_leaf_cent {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree)
    {a b : α} {m : ℕ} (hm : 3 ≤ m) (hab : T.Adj a b) (hside : (sideSet T a b).card = m)
    (hcard : Fintype.card α = 2 * m) {u : α} (hdu : T.degree u = 1) (hu_in : u ∈ sideSet T a b) :
    ∃ (hau : a ≠ u) (hbu : b ≠ u),
      IsCentroid (T.induce {u}ᶜ) ⟨a, hau⟩ ∧
      (∀ z, IsCentroid (T.induce {u}ᶜ) z → z = ⟨a, hau⟩) ∧
      branches (T.induce {u}ᶜ) ⟨a, hau⟩ =
        toRType ((T.induce (sideSet T a b : Set α)).induce ({⟨u, hu_in⟩}ᶜ : Set ↑(sideSet T a b : Set α)))
          ⟨⟨b, self_mem_sideSet hT hab⟩, fun h => hbu (congrArg Subtype.val h)⟩ ::ₘ
        branches (T.induce (sideSet T b a : Set α)) ⟨a, self_mem_sideSet hT hab.symm⟩ := by
  have hau : a ≠ u := fun h => other_notMem_sideSet hT hab (h ▸ hu_in)
  have hbu : b ≠ u := fun h => by
    have := (leaf_in_sideSet_iff hT hab hu_in).mp hdu
    rcases this with ⟨_, hc1⟩ | ⟨hne, _⟩; omega; exact hne h.symm
  have hT' : (T.induce {u}ᶜ).IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdu, hT.isAcyclic.induce _⟩
  have hcard' : Fintype.card ↑({u}ᶜ : Set α) = 2 * m - 1 := by
    rw [card_compl_singleton]; omega
  have hadd := sideSet_card_add hT hab
  have hlt : ∀ w ∈ (T.induce {u}ᶜ).neighborFinset ⟨a, hau⟩,
      2 * (sideSet (T.induce {u}ᶜ) ⟨a, hau⟩ w).card < Fintype.card ↑({u}ᶜ : Set α) := fun w hw => by
    have haw : T.Adj a w.1 := mem_nb (G := T.induce {u}ᶜ) hw
    by_cases hwb : w.1 = b
    · have hsub : ((sideSet (T.induce {u}ᶜ) ⟨a, hau⟩ w).map ⟨Subtype.val, Subtype.val_injective⟩) ⊆ (sideSet T a b).erase u := by
        intro z hz
        obtain ⟨z', hz', rfl⟩ := mem_map.mp hz
        rw [sideSet_induce_leaf hT hdu] at hz'
        exact mem_erase.mpr ⟨z'.2, hwb ▸ (mem_filter.mp hz').2⟩
      have hc := card_le_card hsub
      rw [card_map, card_erase_of_mem hu_in] at hc; omega
    · have hsub1 : (sideSet (T.induce {u}ᶜ) ⟨a, hau⟩ w).card ≤ (sideSet T a w.1).card := by
        rw [sideSet_induce_leaf hT hdu]
        exact Finset.card_le_card_of_injOn Subtype.val (fun _ hz => (mem_filter.mp hz).2) (fun _ _ _ _ h => Subtype.ext h)
      have hsub2 : sideSet T a w.1 ⊆ (sideSet T b a).erase a := fun z hz =>
        mem_erase.mpr ⟨fun h => other_notMem_sideSet hT haw (h ▸ hz),
          (mem_union.mp (sideSet_union hT hab ▸ mem_univ z)).resolve_left fun h =>
            disjoint_left.mp (sideSet_disjoint_of_ne hT hab haw (Ne.symm hwb)) h hz⟩
      have hc2 := card_le_card hsub2
      rw [card_erase_of_mem (self_mem_sideSet hT hab.symm)] at hc2; omega
  refine ⟨hau, hbu, fun w hw => (hlt w hw).le, fun z hz => ?_, ?_⟩
  · by_contra hne
    have ⟨hadj, heq⟩ := centroid_adj_or_eq hT' (fun w hw => (hlt w hw).le) hz (Ne.symm hne)
    exact (hlt z (nb_mem hadj)).ne heq
  · rw [branches_leaf_del_eq hT (nb_mem hab) hdu hu_in, dif_neg hbu.symm, ← branches_sideSet_eq_erase hT (nb_mem hab)]

private lemma bicentroid_deg2_nb {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree)
    {a b : α} {m : ℕ} (hm : 3 ≤ m) (hab : T.Adj a b) (hside : (sideSet T b a).card = m)
    (hdega : T.degree a = 2) :
    ∃ (a' : α) (ha' : a' ∈ T.neighborFinset a), a' ≠ b ∧ (sideSet T a a').card = m - 1 ∧
      branches (T.induce (sideSet T b a : Set α)) ⟨a, self_mem_sideSet hT hab.symm⟩ =
        {toRType (T.induce (sideSet T a a' : Set α)) ⟨a', self_mem_sideSet hT (mem_nb ha')⟩} := by
  have hb_nb : b ∈ T.neighborFinset a := nb_mem hab
  obtain ⟨a', ha', ha'b⟩ := Finset.exists_mem_ne (by rw [card_neighborFinset_eq_degree]; omega : 1 < (T.neighborFinset a).card) b
  have hnb : T.neighborFinset a = {b, a'} := by
    have hsub : ({b, a'} : Finset α) ⊆ T.neighborFinset a := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hb_nb; exact ha'
    exact (eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdega, card_pair ha'b.symm])).symm
  have herase : (T.neighborFinset a).erase b = {a'} := by rw [hnb, erase_insert (by simp [ha'b.symm])]
  have hcard' : (sideSet T a a').card = m - 1 := by
    have hsum := sum_sideSet_cards hT a
    have hadd := sideSet_card_add hT hab
    rw [hnb, sum_pair ha'b.symm] at hsum; omega
  refine ⟨a', ha', ha'b, hcard', ?_⟩
  rw [branches_sideSet_eq_erase hT hb_nb, herase, Finset.singleton_val, Multiset.map_singleton]
  have haa' := mem_nb ha'
  rw [dif_pos haa', dif_pos (self_mem_sideSet hT haa')]

private lemma degree_ge_two_of_side_ge_two {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree)
    {a b : α} (hab : T.Adj a b) (h2 : 2 ≤ (sideSet T b a).card) : 2 ≤ T.degree a := by
  by_contra hlt; push Not at hlt
  have hpos : 0 < T.degree a := by rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨b, nb_mem hab⟩
  have h1 : T.degree a = 1 := by omega
  have := (leaf_in_sideSet_iff hT hab.symm (self_mem_sideSet hT hab.symm)).mp h1
  rcases this with ⟨_, hc1⟩ | ⟨hne, _⟩; omega; exact hne rfl

private lemma filter_bicentroid_ge3 {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree)
    {a b : α} {m : ℕ} (hab : T.Adj a b) (hside_ab : (sideSet T a b).card = m)
    (hside_ba : (sideSet T b a).card = m) (hdega : 3 ≤ T.degree a)
    {u : α} (hu_in : u ∈ sideSet T a b) (hbu : b ≠ u) :
    (toRType ((T.induce (sideSet T a b : Set α)).induce ({⟨u, hu_in⟩}ᶜ : Set _))
        ⟨⟨b, self_mem_sideSet hT hab⟩, fun h => hbu (congrArg Subtype.val h)⟩ ::ₘ
      branches (T.induce (sideSet T b a : Set α)) ⟨a, self_mem_sideSet hT hab.symm⟩).filter (fun t => t.1 < m - 1) =
    branches (T.induce (sideSet T b a : Set α)) ⟨a, self_mem_sideSet hT hab.symm⟩ := by
  have hfst : (toRType ((T.induce (sideSet T a b : Set α)).induce ({⟨u, hu_in⟩}ᶜ : Set _))
      ⟨⟨b, self_mem_sideSet hT hab⟩, fun h => hbu (congrArg Subtype.val h)⟩).1 = m - 1 := by
    rw [toRType_fst, card_compl_singleton]
    have hcoe : Fintype.card ↑(sideSet T a b : Set α) = (sideSet T a b).card := by simp [Fintype.card_coe]
    rw [hcoe, hside_ab]
  rw [Multiset.filter_cons_of_neg (s := branches (T.induce (sideSet T b a : Set α)) ⟨a, self_mem_sideSet hT hab.symm⟩) (by rw [hfst]; omega)]
  refine Multiset.filter_eq_self.mpr fun t ht => ?_
  let Ta := T.induce (sideSet T b a : Set α)
  let ra : ↑(sideSet T b a : Set α) := ⟨a, self_mem_sideSet hT hab.symm⟩
  have hTa : Ta.IsTree := sideSet_isTree hT hab.symm
  rw [branches_eq_map hTa, Multiset.mem_map] at ht
  obtain ⟨⟨w, hw⟩, _, rfl⟩ := ht
  have hdeg_ra : Ta.degree ra + 1 = T.degree a := degree_root_sideSet hT hab.symm
  have h2 : 1 < (Ta.neighborFinset ra).card := by rw [card_neighborFinset_eq_degree]; omega
  obtain ⟨w2, hw2, hw2ne⟩ := Finset.exists_mem_ne h2 w
  have hsum := sum_sideSet_cards hTa ra
  rw [card_coe_eq, hside_ba] at hsum
  have hw2_pos : 1 ≤ (sideSet Ta ra w2).card := card_pos.mpr ⟨w2, self_mem_sideSet hTa (mem_nb hw2)⟩
  have hsub : ({w, w2} : Finset _) ⊆ Ta.neighborFinset ra := fun x hx => by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hw; exact hw2
  have hle := Finset.sum_le_sum_of_subset hsub (f := fun x => (sideSet Ta ra x).card)
  rw [sum_pair hw2ne.symm] at hle
  have hcard_t : (toRType (Ta.induce (sideSet Ta ra w : Set _)) ⟨w, self_mem_sideSet hTa (mem_nb hw)⟩).1 = (sideSet Ta ra w).card := by
    rw [toRType_fst, card_coe_eq]
  dsimp only
  change (toRType (Ta.induce (sideSet Ta ra w : Set _)) ⟨w, self_mem_sideSet hTa (mem_nb hw)⟩).1 < m - 1
  rw [hcard_t]
  have hle' : (sideSet Ta ra w).card + (sideSet Ta ra w2).card + 1 ≤ m := by
    calc (sideSet Ta ra w).card + (sideSet Ta ra w2).card + 1
        ≤ (∑ x ∈ Ta.neighborFinset ra, (sideSet Ta ra x).card) + 1 := Nat.add_le_add_right hle 1
      _ = m := by rw [add_comm]; exact hsum
  omega

private lemma sideSet_deg2_sub {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree)
    {x y z : α} (hxy : T.Adj x y) (hxz : T.Adj x z) (hzy : z ≠ y) (hdx : T.degree x = 2)
    {v : α} (hv : v ∈ sideSet T y x) : v = x ∨ v ∈ sideSet T x z := by
  have hnb : T.neighborFinset x = {y, z} := by
    have hsub : ({y, z} : Finset α) ⊆ T.neighborFinset x := fun t ht => by
      simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl; exact nb_mem hxy; exact nb_mem hxz
    exact (eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdx, card_pair hzy.symm])).symm
  have h1 := sideSet_biUnion hT x ▸ mem_univ v
  rcases mem_insert.mp h1 with rfl | h2
  · exact Or.inl rfl
  · rw [hnb] at h2; obtain ⟨w, hw, hvw⟩ := mem_biUnion.mp h2
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with hw | hw
    · rw [hw] at hvw; exact absurd hvw (disjoint_left.mp (sideSet_disjoint T x y).symm hv)
    · exact Or.inr (hw ▸ hvw)

private def uniCentBr {α : Type*} [Fintype α] (T : SimpleGraph α) (u : α) : Multiset RType :=
  if h : ∃ x : ↑({u}ᶜ : Set α), IsCentroid (T.induce {u}ᶜ) x then branches (T.induce {u}ᶜ) h.choose else 0

private lemma uniCentBr_side {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree)
    {a b : α} {m : ℕ} (hm : 3 ≤ m) (hab : T.Adj a b) (hside_ab : (sideSet T a b).card = m)
    (hcard : Fintype.card α = 2 * m) {u : α} (hdu : T.degree u = 1) (hu_in : u ∈ sideSet T a b) :
    ∃ hbu : b ≠ u,
      uniCentBr T u =
        toRType ((T.induce (sideSet T a b : Set α)).induce ({⟨u, hu_in⟩}ᶜ : Set ↑(sideSet T a b : Set α)))
          ⟨⟨b, self_mem_sideSet hT hab⟩, fun h => hbu (congrArg Subtype.val h)⟩ ::ₘ
        branches (T.induce (sideSet T b a : Set α)) ⟨a, self_mem_sideSet hT hab.symm⟩ ∧
      (uniCentBr T u).card = T.degree a := by
  obtain ⟨hau, hbu, ha_c, ha_uniq, hbr⟩ := bicentroid_leaf_cent hT hm hab hside_ab hcard hdu hu_in
  have hex : ∃ x : ↑({u}ᶜ : Set α), IsCentroid (T.induce {u}ᶜ) x := ⟨⟨a, hau⟩, ha_c⟩
  have hch : hex.choose = ⟨a, hau⟩ := ha_uniq _ hex.choose_spec
  have heq : uniCentBr T u =
      toRType ((T.induce (sideSet T a b : Set α)).induce ({⟨u, hu_in⟩}ᶜ : Set ↑(sideSet T a b : Set α)))
        ⟨⟨b, self_mem_sideSet hT hab⟩, fun h => hbu (congrArg Subtype.val h)⟩ ::ₘ
      branches (T.induce (sideSet T b a : Set α)) ⟨a, self_mem_sideSet hT hab.symm⟩ := by
    simp only [uniCentBr, dif_pos hex, hch]; exact hbr
  refine ⟨hbu, heq, ?_⟩
  rw [heq, Multiset.card_cons, branches, Multiset.card_map, Finset.card_val, card_neighborFinset_eq_degree]
  exact degree_root_sideSet hT hab.symm

private lemma uniCentBr_deck_eq {V W : Type*} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (σ : V ≃ W)
    (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    {c1 c2 : V} {d1 d2 : W} {m : ℕ} (hm : 3 ≤ m)
    (hc : G.Adj c1 c2) (hd : H.Adj d1 d2)
    (hG2 : (sideSet G c1 c2).card = m) (hH2 : (sideSet H d1 d2).card = m)
    (hVm : Fintype.card V = 2 * m) (hWm : Fintype.card W = 2 * m)
    {u : V} (hdu : G.degree u = 1) :
    uniCentBr G u = uniCentBr H (σ u) := by
  have hG1 : (sideSet G c2 c1).card = m := by have := sideSet_card_add hG hc; omega
  have hH1 : (sideSet H d2 d1).card = m := by have := sideSet_card_add hH hd; omega
  have hdu' : H.degree (σ u) = 1 := (degree_eq_of_deck hV σ cards u).symm.trans hdu
  have hG' : (G.induce {u}ᶜ).IsTree := ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hdu, hG.isAcyclic.induce _⟩
  have hexG : ∃ x : ↑({u}ᶜ : Set V), IsCentroid (G.induce {u}ᶜ) x := by
    rcases mem_union.mp (sideSet_union hG hc ▸ mem_univ u) with hu2 | hu1
    · obtain ⟨hcu, _, hc_c, _, _⟩ := bicentroid_leaf_cent hG hm hc hG2 hVm hdu hu2; exact ⟨⟨c1, hcu⟩, hc_c⟩
    · obtain ⟨hcu, _, hc_c, _, _⟩ := bicentroid_leaf_cent hG hm hc.symm hG1 hVm hdu hu1; exact ⟨⟨c2, hcu⟩, hc_c⟩
  have huniqH : ∃ x : ↑({σ u}ᶜ : Set W), IsCentroid (H.induce {σ u}ᶜ) x ∧ ∀ z, IsCentroid (H.induce {σ u}ᶜ) z → z = x := by
    rcases mem_union.mp (sideSet_union hH hd ▸ mem_univ (σ u)) with hu2 | hu1
    · obtain ⟨hdu1, _, hd_c, hd_u, _⟩ := bicentroid_leaf_cent hH hm hd hH2 hWm hdu' hu2; exact ⟨⟨d1, hdu1⟩, hd_c, hd_u⟩
    · obtain ⟨hdu1, _, hd_c, hd_u, _⟩ := bicentroid_leaf_cent hH hm hd.symm hH1 hWm hdu' hu1; exact ⟨⟨d2, hdu1⟩, hd_c, hd_u⟩
  obtain ⟨xH, hxH_c, hxH_u⟩ := huniqH
  have hexH : ∃ x : ↑({σ u}ᶜ : Set W), IsCentroid (H.induce {σ u}ᶜ) x := ⟨xH, hxH_c⟩
  obtain ⟨φ⟩ := cards u
  simp only [uniCentBr, dif_pos hexG, dif_pos hexH]
  rw [branches_congr_iso hG' φ hexG.choose, hxH_u _ (isCentroid_map_iso φ hexG.choose_spec), ← hxH_u _ hexH.choose_spec]

private lemma bicentroid_deg2_join {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree)
    {a b : α} {m : ℕ} (hm : 3 ≤ m) (hab : T.Adj a b)
    (hside_ba : (sideSet T b a).card = m) (hside_ab : (sideSet T a b).card = m)
    (hcard : Fintype.card α = 2 * m) (_hdegb : T.degree b = 2) {tB : RType}
    (hbrB : branches (T.induce (sideSet T a b : Set α)) ⟨b, self_mem_sideSet hT hab⟩ = {tB}) :
    let S := (univ.filter fun u : α => T.degree u = 1) ∩ sideSet T b a
    (S.val.map (uniCentBr T)).join =
      Multiset.replicate S.card tB + leafDelTypes (T.induce (sideSet T b a : Set α)) ⟨a, self_mem_sideSet hT hab.symm⟩ := by
  intro S
  let Ta := T.induce (sideSet T b a : Set α)
  let ra : ↑(sideSet T b a : Set α) := ⟨a, self_mem_sideSet hT hab.symm⟩
  have hdega : 2 ≤ T.degree a := degree_ge_two_of_side_ge_two hT hab (by omega)
  have hnrl : S.val = (nonRootLeaves Ta ra).val.map Subtype.val := by
    have : S = (nonRootLeaves Ta ra).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext u; simp only [S, mem_inter, mem_map, Function.Embedding.coeFn_mk, nonRootLeaves, mem_filter, mem_erase, mem_univ, true_and, and_true]
      constructor
      · rintro ⟨hdu, hu1⟩
        have hua : u ≠ a := fun h => by subst h; omega
        exact ⟨⟨u, hu1⟩, ⟨fun h => hua (congrArg Subtype.val h), by dsimp only [Ta]; rw [degree_sideSet_eq hT hab.symm hu1 hua]; exact hdu⟩, rfl⟩
      · rintro ⟨y, ⟨hyr, hds⟩, rfl⟩
        have hya : y.1 ≠ a := fun h => hyr (Subtype.ext h)
        exact ⟨(leaf_in_sideSet_iff hT hab.symm y.2).mpr (Or.inr ⟨hya, hds⟩), y.2⟩
    rw [this]; rfl
  have hcardS : S.card = (nonRootLeaves Ta ra).card := by
    have := congrArg Multiset.card hnrl; simpa using this
  rw [hcardS, hnrl, Multiset.map_map, leafDelTypes]
  have hstep : (nonRootLeaves Ta ra).val.map (uniCentBr T ∘ Subtype.val) =
      ((nonRootLeaves Ta ra).val.map fun y =>
        if h : ra ≠ y then toRType (Ta.induce {y}ᶜ) ⟨ra, h⟩ else toRType (⊥ : SimpleGraph (Fin 1)) 0).map
      (fun x => ({tB, x} : Multiset RType)) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun y hy => ?_
    rcases y with ⟨y1, y2⟩
    have hy' : (⟨y1, y2⟩ : ↑(sideSet T b a : Set α)) ∈ nonRootLeaves Ta ra := hy
    simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true] at hy'
    have hya : y1 ≠ a := fun h => hy'.1 (Subtype.ext h)
    have hdu : T.degree y1 = 1 := (leaf_in_sideSet_iff hT hab.symm y2).mpr (Or.inr ⟨hya, hy'.2⟩)
    obtain ⟨_, huni, _⟩ := uniCentBr_side hT hm hab.symm hside_ba hcard hdu y2
    dsimp only [Function.comp_apply]
    rw [dif_pos hy'.1.symm, huni, hbrB, Multiset.pair_comm]
    change toRType _ _ ::ₘ {tB} = toRType _ _ ::ₘ {tB}
    congr 1
  rw [hstep]
  have hjoin_pair : ∀ (M : Multiset RType), (M.map fun x => ({tB, x} : Multiset RType)).join = Multiset.replicate M.card tB + M := fun M => by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      simp only [Multiset.map_cons, Multiset.join_cons, ih, Multiset.card_cons, Multiset.replicate_succ]
      change tB ::ₘ (x ::ₘ 0) + (Multiset.replicate s.card tB + s) = tB ::ₘ Multiset.replicate s.card tB + (x ::ₘ s)
      simp only [Multiset.cons_add, Multiset.zero_add, Multiset.add_cons]; rw [Multiset.cons_swap]
  rw [hjoin_pair, Multiset.card_map]
  congr 1
  refine Multiset.map_congr rfl fun y _ => ?_
  split_ifs with h
  · exact toRType_fintype_eq _ _
  · rfl

private lemma bicentroid_deg2_half_map {α : Type*} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree)
    {a b b' : α} {m : ℕ} (hm : 3 ≤ m) (hab : T.Adj a b) (hbb' : b' ∈ T.neighborFinset b) (hb'a : b' ≠ a)
    (hside_ab : (sideSet T a b).card = m) (hcard : Fintype.card α = 2 * m)
    (hdegb : T.degree b = 2) (hb'_card : (sideSet T b b').card = m - 1) {tA : RType}
    (hbrA : branches (T.induce (sideSet T b a : Set α)) ⟨a, self_mem_sideSet hT hab.symm⟩ = {tA}) :
    ((univ.filter fun u : α => T.degree u = 1) ∩ sideSet T a b).val.map (uniCentBr T) =
    (attachDelTypes (T.induce (sideSet T b b' : Set α)) ⟨b', self_mem_sideSet hT (mem_nb hbb')⟩).map
      (fun t => ({tA, t} : Multiset RType)) := by
  let Bb := T.induce (sideSet T b b' : Set α)
  let rb : ↑(sideSet T b b' : Set α) := ⟨b', self_mem_sideSet hT (mem_nb hbb')⟩
  have hbb'_adj : T.Adj b b' := mem_nb hbb'
  rw [attachDelTypes, Multiset.map_map]
  have hnrl : ((univ.filter fun u : α => T.degree u = 1) ∩ sideSet T a b).val = (nonRootLeaves Bb rb).val.map Subtype.val := by
    have : (univ.filter fun u : α => T.degree u = 1) ∩ sideSet T a b = (nonRootLeaves Bb rb).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext u; simp only [mem_inter, mem_map, Function.Embedding.coeFn_mk, nonRootLeaves, mem_filter, mem_erase, mem_univ, true_and, and_true]
      constructor
      · rintro ⟨hdu, hu2⟩
        have hub : u ≠ b := fun h => by subst h; omega
        have hub'_in : u ∈ sideSet T b b' := (sideSet_deg2_sub hT hab.symm hbb'_adj hb'a hdegb hu2).resolve_left hub
        have hub' : u ≠ b' := fun h => by
          have := (leaf_in_sideSet_iff hT hbb'_adj hub'_in).mp hdu; rcases this with ⟨_, hc1⟩ | ⟨hne, _⟩; omega; exact hne h
        exact ⟨⟨u, hub'_in⟩, ⟨fun h => hub' (congrArg Subtype.val h), by dsimp only [Bb]; rw [degree_sideSet_eq hT hbb'_adj hub'_in hub']; exact hdu⟩, rfl⟩
      · rintro ⟨y, ⟨hyr, hds⟩, rfl⟩
        have hyb' : y.1 ≠ b' := fun h => hyr (Subtype.ext h)
        have hdu : T.degree y.1 = 1 := (leaf_in_sideSet_iff hT hbb'_adj y.2).mpr (Or.inr ⟨hyb', hds⟩)
        have hy2 : y.1 ∈ sideSet T a b := (mem_union.mp (sideSet_union hT hab ▸ mem_univ y.1)).resolve_right fun h =>
          disjoint_left.mp (sideSet_disjoint_of_ne hT hbb'_adj hab.symm hb'a) y.2 h
        exact ⟨hdu, hy2⟩
    rw [this]; rfl
  rw [hnrl, Multiset.map_map]
  refine Multiset.map_congr rfl fun y hy => ?_
  rcases y with ⟨y1, y2⟩
  have hy' : (⟨y1, y2⟩ : ↑(sideSet T b b' : Set α)) ∈ nonRootLeaves Bb rb := hy
  simp only [nonRootLeaves, mem_filter, mem_erase, mem_univ, and_true] at hy'
  have hyb' : y1 ≠ b' := fun h => hy'.1 (Subtype.ext h)
  have hdu : T.degree y1 = 1 := (leaf_in_sideSet_iff hT hbb'_adj y2).mpr (Or.inr ⟨hyb', hy'.2⟩)
  have hy2 : y1 ∈ sideSet T a b := (mem_union.mp (sideSet_union hT hab ▸ mem_univ y1)).resolve_right fun h =>
    disjoint_left.mp (sideSet_disjoint_of_ne hT hbb'_adj hab.symm hb'a) y2 h
  obtain ⟨hby, huni, _⟩ := uniCentBr_side hT hm hab hside_ab hcard hdu hy2
  dsimp only [Function.comp_apply]
  rw [huni, hbrA, Multiset.pair_comm, dif_pos (show (⟨b', self_mem_sideSet hT (mem_nb hbb')⟩ : ↑(sideSet T b b' : Set α)) ≠ ⟨y1, y2⟩ from hy'.1.symm)]
  congr 1
  have hatt := rIso_attach_side_leaf hT hab.symm hbb'_adj hb'a.symm hdegb hdu y2 hyb'
  have hside_in := rIso_sideSet_leaf_in hT hab hdu hy2 hby.symm
  rw [← hside_in, hatt]; exact attachRoot_fintype_eq _ _

private lemma bicentroidal_ge3 {V W : Type*} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (σ : V ≃ W)
    (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    {c1 c2 : V} {d1 d2 : W} {m : ℕ} (hm : 3 ≤ m)
    (hc : G.Adj c1 c2) (hd : H.Adj d1 d2)
    (hG1 : (sideSet G c2 c1).card = m) (hG2 : (sideSet G c1 c2).card = m)
    (hH1 : (sideSet H d2 d1).card = m) (hH2 : (sideSet H d1 d2).card = m)
    (hVm : Fintype.card V = 2 * m) (hWm : Fintype.card W = 2 * m)
    (hG1_3 : 3 ≤ G.degree c1) (hG2_3 : 3 ≤ G.degree c2) :
    Nonempty (G ≃g H) := by
  let G1 := G.induce (sideSet G c2 c1 : Set V); let G2 := G.induce (sideSet G c1 c2 : Set V)
  let H1 := H.induce (sideSet H d2 d1 : Set W); let H2 := H.induce (sideSet H d1 d2 : Set W)
  let rc1 : ↑(sideSet G c2 c1 : Set V) := ⟨c1, self_mem_sideSet hG hc.symm⟩
  let rc2 : ↑(sideSet G c1 c2 : Set V) := ⟨c2, self_mem_sideSet hG hc⟩
  let rd1 : ↑(sideSet H d2 d1 : Set W) := ⟨d1, self_mem_sideSet hH hd.symm⟩
  let rd2 : ↑(sideSet H d1 d2 : Set W) := ⟨d2, self_mem_sideSet hH hd⟩
  have hσ_br : ∀ u : V, G.degree u = 1 → uniCentBr G u = uniCentBr H (σ u) := fun u hdu =>
    uniCentBr_deck_eq hV hG hH σ cards hm hc hd hG2 hH2 hVm hWm hdu
  have hH_all3 : ∀ w : W, H.degree w = 1 → 3 ≤ (uniCentBr H w).card := fun w hdw => by
    let u := σ.symm w
    have hdu : G.degree u = 1 := by rw [degree_eq_of_deck hV σ cards u, σ.apply_symm_apply]; exact hdw
    rw [← σ.apply_symm_apply w, ← hσ_br u hdu]
    rcases mem_union.mp (sideSet_union hG hc ▸ mem_univ u) with hu2 | hu1
    · obtain ⟨_, _, hc'⟩ := uniCentBr_side hG hm hc hG2 hVm hdu hu2; omega
    · obtain ⟨_, _, hc'⟩ := uniCentBr_side hG hm hc.symm hG1 hVm hdu hu1; omega
  have hH1_3 : 3 ≤ H.degree d1 := by
    obtain ⟨w, hw2, hdw⟩ := exists_leaf_in_sideSet hH hd
    obtain ⟨_, _, hc'⟩ := uniCentBr_side hH hm hd hH2 hWm hdw hw2
    have := hH_all3 w hdw; omega
  have hH2_3 : 3 ≤ H.degree d2 := by
    obtain ⟨w, hw1, hdw⟩ := exists_leaf_in_sideSet hH hd.symm
    obtain ⟨_, _, hc'⟩ := uniCentBr_side hH hm hd.symm hH1 hWm hdw hw1
    have := hH_all3 w hdw; omega
  have hfiltG : ∀ u : V, G.degree u = 1 →
      (uniCentBr G u).filter (fun t => t.1 < m - 1) = branches G1 rc1 ∨
      (uniCentBr G u).filter (fun t => t.1 < m - 1) = branches G2 rc2 := fun u hdu => by
    rcases mem_union.mp (sideSet_union hG hc ▸ mem_univ u) with hu2 | hu1
    · left; obtain ⟨hbu, huni, _⟩ := uniCentBr_side hG hm hc hG2 hVm hdu hu2
      rw [huni]; exact filter_bicentroid_ge3 hG hc hG2 hG1 hG1_3 hu2 hbu
    · right; obtain ⟨hau, huni, _⟩ := uniCentBr_side hG hm hc.symm hG1 hVm hdu hu1
      rw [huni]; exact filter_bicentroid_ge3 hG hc.symm hG1 hG2 hG2_3 hu1 hau
  have hfiltH : ∀ w : W, H.degree w = 1 →
      (uniCentBr H w).filter (fun t => t.1 < m - 1) = branches H1 rd1 ∨
      (uniCentBr H w).filter (fun t => t.1 < m - 1) = branches H2 rd2 := fun w hdw => by
    rcases mem_union.mp (sideSet_union hH hd ▸ mem_univ w) with hw2 | hw1
    · left; obtain ⟨hbu, huni, _⟩ := uniCentBr_side hH hm hd hH2 hWm hdw hw2
      rw [huni]; exact filter_bicentroid_ge3 hH hd hH2 hH1 hH1_3 hw2 hbu
    · right; obtain ⟨hau, huni, _⟩ := uniCentBr_side hH hm hd.symm hH1 hWm hdw hw1
      rw [huni]; exact filter_bicentroid_ge3 hH hd.symm hH1 hH2 hH2_3 hw1 hau
  have hG1_in : branches G1 rc1 = branches H1 rd1 ∨ branches G1 rc1 = branches H2 rd2 := by
    obtain ⟨u, hu2, hdu⟩ := exists_leaf_in_sideSet hG hc
    obtain ⟨hbu, huni, _⟩ := uniCentBr_side hG hm hc hG2 hVm hdu hu2
    have h1 := filter_bicentroid_ge3 hG hc hG2 hG1 hG1_3 hu2 hbu
    rw [← h1, ← huni, hσ_br u hdu]
    exact hfiltH (σ u) ((degree_eq_of_deck hV σ cards u).symm.trans hdu)
  have hG2_in : branches G2 rc2 = branches H1 rd1 ∨ branches G2 rc2 = branches H2 rd2 := by
    obtain ⟨u, hu1, hdu⟩ := exists_leaf_in_sideSet hG hc.symm
    obtain ⟨hau, huni, _⟩ := uniCentBr_side hG hm hc.symm hG1 hVm hdu hu1
    have h1 := filter_bicentroid_ge3 hG hc.symm hG1 hG2 hG2_3 hu1 hau
    rw [← h1, ← huni, hσ_br u hdu]
    exact hfiltH (σ u) ((degree_eq_of_deck hV σ cards u).symm.trans hdu)
  have hH1_in : branches H1 rd1 = branches G1 rc1 ∨ branches H1 rd1 = branches G2 rc2 := by
    obtain ⟨w, hw2, hdw⟩ := exists_leaf_in_sideSet hH hd
    obtain ⟨hbu, huni, _⟩ := uniCentBr_side hH hm hd hH2 hWm hdw hw2
    have h1 := filter_bicentroid_ge3 hH hd hH2 hH1 hH1_3 hw2 hbu
    let u := σ.symm w
    have hdu : G.degree u = 1 := by rw [degree_eq_of_deck hV σ cards u, σ.apply_symm_apply]; exact hdw
    rw [← h1, ← huni, ← σ.apply_symm_apply w, ← hσ_br u hdu]
    exact hfiltG u hdu
  have hH2_in : branches H2 rd2 = branches G1 rc1 ∨ branches H2 rd2 = branches G2 rc2 := by
    obtain ⟨w, hw1, hdw⟩ := exists_leaf_in_sideSet hH hd.symm
    obtain ⟨hau, huni, _⟩ := uniCentBr_side hH hm hd.symm hH1 hWm hdw hw1
    have h1 := filter_bicentroid_ge3 hH hd.symm hH1 hH2 hH2_3 hw1 hau
    let u := σ.symm w
    have hdu : G.degree u = 1 := by rw [degree_eq_of_deck hV σ cards u, σ.apply_symm_apply]; exact hdw
    rw [← h1, ← huni, ← σ.apply_symm_apply w, ← hσ_br u hdu]
    exact hfiltG u hdu
  have hdone : (branches G1 rc1 = branches H1 rd1 ∧ branches G2 rc2 = branches H2 rd2) ∨
      (branches G1 rc1 = branches H2 rd2 ∧ branches G2 rc2 = branches H1 rd1) := by
    rcases hG1_in with h1 | h1 <;> rcases hG2_in with h2 | h2
    · rcases hH2_in with h3 | h3
      · exact Or.inl ⟨h1, h2.trans (h1.symm.trans h3.symm)⟩
      · exact Or.inl ⟨h1, h3.symm⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · rcases hH1_in with h3 | h3
      · exact Or.inr ⟨h1, h2.trans (h1.symm.trans h3.symm)⟩
      · exact Or.inr ⟨h1, h3.symm⟩
  rcases hdone with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact iso_of_bicenter_sides hG hH hc hd
      (toRType_eq_iff.mpr (iso_of_branches_eq (sideSet_isTree hG hc.symm) (sideSet_isTree hH hd.symm) h1))
      (toRType_eq_iff.mpr (iso_of_branches_eq (sideSet_isTree hG hc) (sideSet_isTree hH hd) h2))
  · exact iso_of_bicenter_sides hG hH hc hd.symm
      (toRType_eq_iff.mpr (iso_of_branches_eq (sideSet_isTree hG hc.symm) (sideSet_isTree hH hd) h1))
      (toRType_eq_iff.mpr (iso_of_branches_eq (sideSet_isTree hG hc) (sideSet_isTree hH hd.symm) h2))

private lemma bicentroidal_asym {V W : Type*} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (σ : V ≃ W)
    (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    {c1 c2 : V} {e1 e2 : W} {m : ℕ} (hm : 3 ≤ m)
    (hc : G.Adj c1 c2) (he : H.Adj e1 e2)
    (hG1 : (sideSet G c2 c1).card = m) (hG2 : (sideSet G c1 c2).card = m)
    (hE1 : (sideSet H e2 e1).card = m) (hE2 : (sideSet H e1 e2).card = m)
    (hVm : Fintype.card V = 2 * m) (hWm : Fintype.card W = 2 * m)
    (hG1_3 : 3 ≤ G.degree c1) (hG2_2 : G.degree c2 = 2)
    (hE1_3 : 3 ≤ H.degree e1) (hE2_2 : H.degree e2 = 2) :
    Nonempty (G ≃g H) := by
  let G1 := G.induce (sideSet G c2 c1 : Set V); let G2 := G.induce (sideSet G c1 c2 : Set V)
  let E1 := H.induce (sideSet H e2 e1 : Set W); let E2 := H.induce (sideSet H e1 e2 : Set W)
  let rc1 : ↑(sideSet G c2 c1 : Set V) := ⟨c1, self_mem_sideSet hG hc.symm⟩
  let rc2 : ↑(sideSet G c1 c2 : Set V) := ⟨c2, self_mem_sideSet hG hc⟩
  let re1 : ↑(sideSet H e2 e1 : Set W) := ⟨e1, self_mem_sideSet hH he.symm⟩
  let re2 : ↑(sideSet H e1 e2 : Set W) := ⟨e2, self_mem_sideSet hH he⟩
  have hσ_br : ∀ u : V, G.degree u = 1 → uniCentBr G u = uniCentBr H (σ u) := fun u hdu =>
    uniCentBr_deck_eq hV hG hH σ cards hm hc he hG2 hE2 hVm hWm hdu
  have hbr1 : branches G1 rc1 = branches E1 re1 := by
    obtain ⟨u, hu2, hdu⟩ := exists_leaf_in_sideSet hG hc
    obtain ⟨hbu, huniG, hcardG⟩ := uniCentBr_side hG hm hc hG2 hVm hdu hu2
    have hdu' : H.degree (σ u) = 1 := (degree_eq_of_deck hV σ cards u).symm.trans hdu
    have hσu2 : σ u ∈ sideSet H e1 e2 := by
      by_contra hnot
      have h1 := (mem_union.mp (sideSet_union hH he ▸ mem_univ (σ u))).resolve_left hnot
      obtain ⟨_, _, hcardH⟩ := uniCentBr_side hH hm he.symm hE1 hWm hdu' h1
      rw [← hσ_br u hdu] at hcardH; omega
    obtain ⟨hbu', huniH, _⟩ := uniCentBr_side hH hm he hE2 hWm hdu' hσu2
    have h1 := filter_bicentroid_ge3 hG hc hG2 hG1 hG1_3 hu2 hbu
    have h2 := filter_bicentroid_ge3 hH he hE2 hE1 hE1_3 hσu2 hbu'
    rw [← h1, ← h2, ← huniG, ← huniH, hσ_br u hdu]
  have hG1_iso_E1 : rIso G1 rc1 E1 re1 :=
    iso_of_branches_eq (sideSet_isTree hG hc.symm) (sideSet_isTree hH he.symm) hbr1
  let S_G := (univ.filter fun u : V => G.degree u = 1) ∩ sideSet G c2 c1
  let S_H := (univ.filter fun w : W => H.degree w = 1) ∩ sideSet H e2 e1
  have hS_map : S_H = S_G.map σ.toEmbedding := by
    ext w; simp only [S_G, S_H, mem_inter, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hdw, hw1⟩
      let u := σ.symm w
      have hdu : G.degree u = 1 := by rw [degree_eq_of_deck hV σ cards u, σ.apply_symm_apply]; exact hdw
      obtain ⟨_, _, hcardH⟩ := uniCentBr_side hH hm he.symm hE1 hWm hdw hw1
      have hu1 : u ∈ sideSet G c2 c1 := by
        by_contra hnot
        have hu2 := (mem_union.mp (sideSet_union hG hc ▸ mem_univ u)).resolve_right hnot
        obtain ⟨_, _, hcardG⟩ := uniCentBr_side hG hm hc hG2 hVm hdu hu2
        rw [hσ_br u hdu, σ.apply_symm_apply] at hcardG; omega
      exact ⟨u, ⟨hdu, hu1⟩, σ.apply_symm_apply w⟩
    · rintro ⟨u, ⟨hdu, hu1⟩, rfl⟩
      have hdu' : H.degree (σ u) = 1 := (degree_eq_of_deck hV σ cards u).symm.trans hdu
      obtain ⟨_, _, hcardG⟩ := uniCentBr_side hG hm hc.symm hG1 hVm hdu hu1
      have hσu1 : σ u ∈ sideSet H e2 e1 := by
        by_contra hnot
        have hw2 := (mem_union.mp (sideSet_union hH he ▸ mem_univ (σ u))).resolve_right hnot
        obtain ⟨_, _, hcardH⟩ := uniCentBr_side hH hm he hE2 hWm hdu' hw2
        rw [← hσ_br u hdu] at hcardH; omega
      exact ⟨hdu', hσu1⟩
  obtain ⟨b2, hb2_nb, _, _, hbrG2⟩ := bicentroid_deg2_nb hG hm hc.symm hG2 hG2_2
  obtain ⟨f2, hf2_nb, _, _, hbrE2⟩ := bicentroid_deg2_nb hH hm he.symm hE2 hE2_2
  let tG2 := toRType (G.induce (sideSet G c2 b2 : Set V)) ⟨b2, self_mem_sideSet hG (mem_nb hb2_nb)⟩
  let tE2 := toRType (H.induce (sideSet H e2 f2 : Set W)) ⟨f2, self_mem_sideSet hH (mem_nb hf2_nb)⟩
  have hjoin_eq : (S_G.val.map (uniCentBr G)).join = (S_H.val.map (uniCentBr H)).join := by
    have hv : S_H.val = S_G.val.map σ := by rw [hS_map]; rfl
    rw [hv, Multiset.map_map]; congr 1
    exact Multiset.map_congr rfl fun u hu => hσ_br u (mem_filter.mp (mem_inter.mp hu).1).2
  have hSG_join := bicentroid_deg2_join hG hm hc hG1 hG2 hVm hG2_2 hbrG2
  have hSH_join := bicentroid_deg2_join hH hm he hE1 hE2 hWm hE2_2 hbrE2
  have hcard_S : S_H.card = S_G.card := by rw [hS_map, card_map]
  rw [hSG_join, hSH_join] at hjoin_eq
  change Multiset.replicate S_G.card tG2 + leafDelTypes G1 rc1 = Multiset.replicate S_H.card tE2 + leafDelTypes E1 re1 at hjoin_eq
  rw [hcard_S, leafDelTypes_congr hG1_iso_E1] at hjoin_eq
  have hSG_pos : 0 < S_G.card := by
    obtain ⟨u, hu1, hdu⟩ := exists_leaf_in_sideSet hG hc.symm
    exact card_pos.mpr ⟨u, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdu⟩, hu1⟩⟩
  have ht_eq : tG2 = tE2 := multiset_pair_sum_cancel hSG_pos hjoin_eq
  have hbr2 : branches G2 rc2 = branches E2 re2 := by
    rw [hbrG2, hbrE2]; exact congrArg (fun x => ({x} : Multiset RType)) ht_eq
  exact iso_of_bicenter_sides hG hH hc he
    (toRType_eq_iff.mpr hG1_iso_E1)
    (toRType_eq_iff.mpr (iso_of_branches_eq (sideSet_isTree hG hc) (sideSet_isTree hH he) hbr2))

private lemma bicentroidal_deg2 {V W : Type*} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (σ : V ≃ W)
    (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    {c1 c2 : V} {d1 d2 : W} {m : ℕ} (hm : 3 ≤ m)
    (hc : G.Adj c1 c2) (hd : H.Adj d1 d2)
    (hG1 : (sideSet G c2 c1).card = m) (hG2 : (sideSet G c1 c2).card = m)
    (hH1 : (sideSet H d2 d1).card = m) (hH2 : (sideSet H d1 d2).card = m)
    (hVm : Fintype.card V = 2 * m) (hWm : Fintype.card W = 2 * m)
    (hG1_2 : G.degree c1 = 2) (hG2_2 : G.degree c2 = 2)
    (hnotpath : ∃ v : V, 3 ≤ G.degree v) :
    Nonempty (G ≃g H) := by
  have hσ_br : ∀ u : V, G.degree u = 1 → uniCentBr G u = uniCentBr H (σ u) := fun u hdu =>
    uniCentBr_deck_eq hV hG hH σ cards hm hc hd hG2 hH2 hVm hWm hdu
  have hH_all2 : ∀ w : W, H.degree w = 1 → (uniCentBr H w).card = 2 := fun w hdw => by
    let u := σ.symm w
    have hdu : G.degree u = 1 := by rw [degree_eq_of_deck hV σ cards u, σ.apply_symm_apply]; exact hdw
    rw [← σ.apply_symm_apply w, ← hσ_br u hdu]
    rcases mem_union.mp (sideSet_union hG hc ▸ mem_univ u) with hu2 | hu1
    · obtain ⟨_, _, hc'⟩ := uniCentBr_side hG hm hc hG2 hVm hdu hu2; omega
    · obtain ⟨_, _, hc'⟩ := uniCentBr_side hG hm hc.symm hG1 hVm hdu hu1; omega
  have hH1_2 : H.degree d1 = 2 := by
    obtain ⟨w, hw2, hdw⟩ := exists_leaf_in_sideSet hH hd
    obtain ⟨_, _, hc'⟩ := uniCentBr_side hH hm hd hH2 hWm hdw hw2
    have := hH_all2 w hdw; omega
  have hH2_2 : H.degree d2 = 2 := by
    obtain ⟨w, hw1, hdw⟩ := exists_leaf_in_sideSet hH hd.symm
    obtain ⟨_, _, hc'⟩ := uniCentBr_side hH hm hd.symm hH1 hWm hdw hw1
    have := hH_all2 w hdw; omega
  obtain ⟨b1, hb1_nb, hb1_ne, hb1_card, hbrG1⟩ := bicentroid_deg2_nb hG hm hc hG1 hG1_2
  obtain ⟨b2, hb2_nb, hb2_ne, hb2_card, hbrG2⟩ := bicentroid_deg2_nb hG hm hc.symm hG2 hG2_2
  obtain ⟨e1, he1_nb, he1_ne, he1_card, hbrH1⟩ := bicentroid_deg2_nb hH hm hd hH1 hH1_2
  obtain ⟨e2, he2_nb, he2_ne, he2_card, hbrH2⟩ := bicentroid_deg2_nb hH hm hd.symm hH2 hH2_2
  have hcb1 := mem_nb hb1_nb; have hcb2 := mem_nb hb2_nb
  have hde1 := mem_nb he1_nb; have hde2 := mem_nb he2_nb
  let B1G := G.induce (sideSet G c1 b1 : Set V); let B2G := G.induce (sideSet G c2 b2 : Set V)
  let B1H := H.induce (sideSet H d1 e1 : Set W); let B2H := H.induce (sideSet H d2 e2 : Set W)
  let rb1 : ↑(sideSet G c1 b1 : Set V) := ⟨b1, self_mem_sideSet hG hcb1⟩
  let rb2 : ↑(sideSet G c2 b2 : Set V) := ⟨b2, self_mem_sideSet hG hcb2⟩
  let re1 : ↑(sideSet H d1 e1 : Set W) := ⟨e1, self_mem_sideSet hH hde1⟩
  let re2 : ↑(sideSet H d2 e2 : Set W) := ⟨e2, self_mem_sideSet hH hde2⟩
  let a1 := toRType B1G rb1; let a2 := toRType B2G rb2
  let f1 := toRType B1H re1; let f2 := toRType B2H re2
  let D1 := attachDelTypes B1G rb1; let D2 := attachDelTypes B2G rb2
  let E1 := attachDelTypes B1H re1; let E2 := attachDelTypes B2H re2
  have ha1 : a1.1 = m - 1 := by simp [a1, toRType_fst, B1G, Fintype.card_coe, hb1_card]
  have ha2 : a2.1 = m - 1 := by simp [a2, toRType_fst, B2G, Fintype.card_coe, hb2_card]
  have hf1 : f1.1 = m - 1 := by simp [f1, toRType_fst, B1H, Fintype.card_coe, he1_card]
  have hf2 : f2.1 = m - 1 := by simp [f2, toRType_fst, B2H, Fintype.card_coe, he2_card]
  have hnot_all_path : stemR a1 < m - 1 ∨ stemR a2 < m - 1 := by
    obtain ⟨v, hv⟩ := hnotpath
    have hvc1 : v ≠ c1 := fun h => by subst h; omega
    have hvc2 : v ≠ c2 := fun h => by subst h; omega
    rcases mem_union.mp (sideSet_union hG hc ▸ mem_univ v) with hv2 | hv1
    · have hv_in : v ∈ sideSet G c2 b2 := (sideSet_deg2_sub hG hc.symm hcb2 hb2_ne hG2_2 hv2).resolve_left hvc2
      exact Or.inr (hb2_card ▸ branch_stem_lt_of_deg3 hG hcb2 hv_in hv)
    · have hv_in : v ∈ sideSet G c1 b1 := (sideSet_deg2_sub hG hc hcb1 hb1_ne hG1_2 hv1).resolve_left hvc1
      exact Or.inl (hb1_card ▸ branch_stem_lt_of_deg3 hG hcb1 hv_in hv)
  have hD1_ne : 0 < D1.card := by
    dsimp only [D1]; rw [attachDelTypes, Multiset.card_map]
    exact card_pos.mpr (exists_nonRootLeaf_of_two_le (sideSet_isTree hG hcb1) (by simp [Fintype.card_coe, hb1_card]; omega) rb1)
  have hD2_ne : 0 < D2.card := by
    dsimp only [D2]; rw [attachDelTypes, Multiset.card_map]
    exact card_pos.mpr (exists_nonRootLeaf_of_two_le (sideSet_isTree hG hcb2) (by simp [Fintype.card_coe, hb2_card]; omega) rb2)
  have hE1_ne : 0 < E1.card := by
    dsimp only [E1]; rw [attachDelTypes, Multiset.card_map]
    exact card_pos.mpr (exists_nonRootLeaf_of_two_le (sideSet_isTree hH hde1) (by simp [Fintype.card_coe, he1_card]; omega) re1)
  have hE2_ne : 0 < E2.card := by
    dsimp only [E2]; rw [attachDelTypes, Multiset.card_map]
    exact card_pos.mpr (exists_nonRootLeaf_of_two_le (sideSet_isTree hH hde2) (by simp [Fintype.card_coe, he2_card]; omega) re2)
  have hD1_gt : ∀ t ∈ D1, stemR a1 ≤ stemR t ∧ (stemR a1 < m - 1 → stemR a1 < stemR t) := fun t ht =>
    attachDelTypes_stem_gt (sideSet_isTree hG hcb1) rb1 (by simp [Fintype.card_coe, hb1_card]) ht
  have hD2_gt : ∀ t ∈ D2, stemR a2 ≤ stemR t ∧ (stemR a2 < m - 1 → stemR a2 < stemR t) := fun t ht =>
    attachDelTypes_stem_gt (sideSet_isTree hG hcb2) rb2 (by simp [Fintype.card_coe, hb2_card]) ht
  have hE1_gt : ∀ t ∈ E1, stemR f1 ≤ stemR t ∧ (stemR f1 < m - 1 → stemR f1 < stemR t) := fun t ht =>
    attachDelTypes_stem_gt (sideSet_isTree hH hde1) re1 (by simp [Fintype.card_coe, he1_card]) ht
  have hE2_gt : ∀ t ∈ E2, stemR f2 ≤ stemR t ∧ (stemR f2 < m - 1 → stemR f2 < stemR t) := fun t ht =>
    attachDelTypes_stem_gt (sideSet_isTree hH hde2) re2 (by simp [Fintype.card_coe, he2_card]) ht
  have hD_eq : ∀ {x y : RType} {Dx Dy : Multiset RType},
      (x = a1 ∧ Dx = D1 ∨ x = a2 ∧ Dx = D2) →
      (y = f1 ∧ Dy = E1 ∨ y = f2 ∧ Dy = E2) → x = y → Dx = Dy := by
    rintro x y Dx Dy (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hxy <;>
      exact attachDelTypes_congr (toRType_eq_iff.mp hxy)
  let leavesG := univ.filter fun u : V => G.degree u = 1
  let leavesH := univ.filter fun u : W => H.degree u = 1
  have hleaves_eq : leavesG.val.map (uniCentBr G) = leavesH.val.map (uniCentBr H) := by
    have hmap : leavesH.val = leavesG.val.map σ := by
      have : leavesH = leavesG.map σ.toEmbedding := by
        ext w; simp only [leavesG, leavesH, mem_filter, mem_univ, true_and, mem_map]
        exact ⟨fun hd => ⟨σ.symm w, by rw [degree_eq_of_deck hV σ cards, Equiv.apply_symm_apply]; exact hd, Equiv.apply_symm_apply _ _⟩,
          fun ⟨v, hd, hv⟩ => hv ▸ (degree_eq_of_deck hV σ cards v).symm.trans hd⟩
      rw [this]; rfl
    rw [hmap, Multiset.map_map]; exact Multiset.map_congr rfl fun u hu => hσ_br u (mem_filter.mp hu).2
  have hsplitG : leavesG.val = (leavesG ∩ sideSet G c1 c2).val + (leavesG ∩ sideSet G c2 c1).val := by
    have hp : leavesG = (leavesG ∩ sideSet G c1 c2) ∪ (leavesG ∩ sideSet G c2 c1) := by
      ext u; simp only [mem_union, mem_inter]
      exact ⟨fun hu => by rcases mem_union.mp (sideSet_union hG hc ▸ mem_univ u) with h | h; exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, h⟩,
        fun h => by rcases h with ⟨hu, _⟩ | ⟨hu, _⟩ <;> exact hu⟩
    have hd' : Disjoint (leavesG ∩ sideSet G c1 c2) (leavesG ∩ sideSet G c2 c1) :=
      Disjoint.mono inter_subset_right inter_subset_right (sideSet_disjoint G c1 c2)
    conv_lhs => rw [hp, ← Finset.disjUnion_eq_union _ _ hd', Finset.disjUnion_val]
  have hsplitH : leavesH.val = (leavesH ∩ sideSet H d1 d2).val + (leavesH ∩ sideSet H d2 d1).val := by
    have hp : leavesH = (leavesH ∩ sideSet H d1 d2) ∪ (leavesH ∩ sideSet H d2 d1) := by
      ext u; simp only [mem_union, mem_inter]
      exact ⟨fun hu => by rcases mem_union.mp (sideSet_union hH hd ▸ mem_univ u) with h | h; exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, h⟩,
        fun h => by rcases h with ⟨hu, _⟩ | ⟨hu, _⟩ <;> exact hu⟩
    have hd' : Disjoint (leavesH ∩ sideSet H d1 d2) (leavesH ∩ sideSet H d2 d1) :=
      Disjoint.mono inter_subset_right inter_subset_right (sideSet_disjoint H d1 d2)
    conv_lhs => rw [hp, ← Finset.disjUnion_eq_union _ _ hd', Finset.disjUnion_val]
  have hLHS : leavesG.val.map (uniCentBr G) = D2.map (fun t => ({a1, t} : Multiset RType)) + D1.map (fun t => ({a2, t} : Multiset RType)) := by
    rw [hsplitG, Multiset.map_add,
      bicentroid_deg2_half_map hG hm hc hb2_nb hb2_ne hG2 hVm hG2_2 hb2_card hbrG1,
      bicentroid_deg2_half_map hG hm hc.symm hb1_nb hb1_ne hG1 hVm hG1_2 hb1_card hbrG2]
  have hRHS : leavesH.val.map (uniCentBr H) = E2.map (fun t => ({f1, t} : Multiset RType)) + E1.map (fun t => ({f2, t} : Multiset RType)) := by
    rw [hsplitH, Multiset.map_add,
      bicentroid_deg2_half_map hH hm hd he2_nb he2_ne hH2 hWm hH2_2 he2_card hbrH1,
      bicentroid_deg2_half_map hH hm hd.symm he1_nb he1_ne hH1 hWm hH1_2 he1_card hbrH2]
  have hdeck : D2.map (fun t => ({a1, t} : Multiset RType)) + D1.map (fun t => ({a2, t} : Multiset RType)) =
      E2.map (fun t => ({f1, t} : Multiset RType)) + E1.map (fun t => ({f2, t} : Multiset RType)) :=
    hLHS.symm.trans (hleaves_eq.trans hRHS)
  have hpair_eq := reconstruct_pair_of_stem (by omega : 2 ≤ m - 1) ha1 ha2 hf1 hf2 hnot_all_path
    hD1_ne hD2_ne hE1_ne hE2_ne hD1_gt hD2_gt hE1_gt hE2_gt hD_eq hdeck
  have ha1_mem : a1 ∈ ({f1, f2} : Multiset RType) := by rw [← hpair_eq]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha1_mem
  rcases ha1_mem with ha1f1 | ha1f2
  · have ha2_eq : a2 = f2 := by
      rw [ha1f1] at hpair_eq
      exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right f1).mp hpair_eq)
    exact iso_of_bicenter_sides hG hH hc hd
      (toRType_eq_iff.mpr (iso_of_branches_eq (sideSet_isTree hG hc.symm) (sideSet_isTree hH hd.symm) (by rw [hbrG1, hbrH1]; exact congrArg (fun x => ({x} : Multiset RType)) ha1f1)))
      (toRType_eq_iff.mpr (iso_of_branches_eq (sideSet_isTree hG hc) (sideSet_isTree hH hd) (by rw [hbrG2, hbrH2]; exact congrArg (fun x => ({x} : Multiset RType)) ha2_eq)))
  · have ha2_eq : a2 = f1 := by
      rw [ha1f2, Multiset.pair_comm f1 f2] at hpair_eq
      exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right f2).mp hpair_eq)
    exact iso_of_bicenter_sides hG hH hc hd.symm
      (toRType_eq_iff.mpr (iso_of_branches_eq (sideSet_isTree hG hc.symm) (sideSet_isTree hH hd) (by rw [hbrG1, hbrH2]; exact congrArg (fun x => ({x} : Multiset RType)) ha1f2)))
      (toRType_eq_iff.mpr (iso_of_branches_eq (sideSet_isTree hG hc) (sideSet_isTree hH hd.symm) (by rw [hbrG2, hbrH1]; exact congrArg (fun x => ({x} : Multiset RType)) ha2_eq)))

private lemma bicentroidal_core {V W : Type*} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (σ : V ≃ W)
    (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (c1 c2 : V) (hc : G.Adj c1 c2) (hhalf : 2 * (sideSet G c1 c2).card = Fintype.card V)
    (hnotpath : ∃ v : V, 3 ≤ G.degree v) (hdeg_le : G.degree c2 ≤ G.degree c1) :
    Nonempty (G ≃g H) := by
  have hVW : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  let m := (sideSet G c1 c2).card
  have hVm : Fintype.card V = 2 * m := by omega
  have hWm : Fintype.card W = 2 * m := by omega
  have hG1 : (sideSet G c2 c1).card = m := by have := sideSet_card_add hG hc; omega
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt; push Not at hlt
    obtain ⟨v, hv⟩ := hnotpath
    have hle2 : ∀ {a b : V} (hab : G.Adj a b), (sideSet G a b).card ≤ 2 → ∀ x ∈ sideSet G a b, G.degree x ≤ 2 := fun {a b} hab h2 x hx => by
      by_cases hxb : x = b
      · subst hxb
        have h1 : (G.induce (sideSet G a x : Set V)).degree ⟨x, self_mem_sideSet hG hab⟩ + 1 = G.degree x :=
          degree_root_sideSet hG hab
        have h2' : (G.induce (sideSet G a x : Set V)).degree ⟨x, self_mem_sideSet hG hab⟩ ≤ (sideSet G a x).card - 1 := by
          rw [← card_neighborFinset_eq_degree]
          have hsub : (G.induce (sideSet G a x : Set V)).neighborFinset ⟨x, self_mem_sideSet hG hab⟩ ⊆ univ.erase ⟨x, self_mem_sideSet hG hab⟩ :=
            fun y hy => mem_erase.mpr ⟨(mem_nb hy).ne', mem_univ _⟩
          have hc' := card_le_card hsub
          rw [card_erase_of_mem (mem_univ _), card_univ] at hc'
          have hcoe : Fintype.card ↑(sideSet G a x : Set V) = (sideSet G a x).card := by simp [Fintype.card_coe]
          omega
        omega
      · rw [← degree_sideSet_eq hG hab hx hxb, ← card_neighborFinset_eq_degree]
        have hsub : (G.induce (sideSet G a b : Set V)).neighborFinset ⟨x, hx⟩ ⊆ univ.erase ⟨x, hx⟩ :=
          fun y hy => mem_erase.mpr ⟨(mem_nb hy).ne', mem_univ _⟩
        have hc' := card_le_card hsub
        rw [card_erase_of_mem (mem_univ _), card_univ] at hc'
        have hcoe : Fintype.card ↑(sideSet G a b : Set V) = (sideSet G a b).card := by simp [Fintype.card_coe]
        omega
    rcases mem_union.mp (sideSet_union hG hc ▸ mem_univ v) with hv2 | hv1
    · have := hle2 hc (by omega) v hv2; omega
    · have := hle2 hc.symm (by omega) v hv1; omega
  let d1 := σ c1
  obtain ⟨φc1⟩ := cards c1
  have hsizes := card_sizes_eq_of_deck hG hH φc1
  have hd2_ex : ∃ d2 ∈ H.neighborFinset d1, (sideSet H d1 d2).card = m := by
    have hmem : m ∈ (H.neighborFinset d1).val.map (fun w => (sideSet H d1 w).card) :=
      hsizes ▸ Multiset.mem_map.mpr ⟨c2, nb_mem hc, rfl⟩
    obtain ⟨d2, hd2, heq⟩ := Multiset.mem_map.mp hmem; exact ⟨d2, hd2, heq⟩
  obtain ⟨d2, hd2_nb, hH2⟩ := hd2_ex
  have hd : H.Adj d1 d2 := mem_nb hd2_nb
  have hH1 : (sideSet H d2 d1).card = m := by have := sideSet_card_add hH hd; omega
  have hdegc1 : 2 ≤ G.degree c1 := degree_ge_two_of_side_ge_two hG hc (by omega)
  have hdegc2 : 2 ≤ G.degree c2 := degree_ge_two_of_side_ge_two hG hc.symm (by omega)
  by_cases hG1_3 : 3 ≤ G.degree c1 <;> by_cases hG2_3 : 3 ≤ G.degree c2
  · exact bicentroidal_ge3 hV hG hH σ cards hm_ge3 hc hd hG1 rfl hH1 hH2 hVm hWm hG1_3 hG2_3
  · have hG2_2 : G.degree c2 = 2 := by omega
    have hσ_br : ∀ u : V, G.degree u = 1 → uniCentBr G u = uniCentBr H (σ u) := fun u hdu =>
      uniCentBr_deck_eq hV hG hH σ cards hm_ge3 hc hd rfl hH2 hVm hWm hdu
    have hH_ex3 : 3 ≤ H.degree d1 ∨ 3 ≤ H.degree d2 := by
      obtain ⟨u, hu2, hdu⟩ := exists_leaf_in_sideSet hG hc
      obtain ⟨_, _, hcardG⟩ := uniCentBr_side hG hm_ge3 hc rfl hVm hdu hu2
      have hdu' : H.degree (σ u) = 1 := (degree_eq_of_deck hV σ cards u).symm.trans hdu
      rcases mem_union.mp (sideSet_union hH hd ▸ mem_univ (σ u)) with hw2 | hw1
      · obtain ⟨_, _, hcardH⟩ := uniCentBr_side hH hm_ge3 hd hH2 hWm hdu' hw2
        rw [← hσ_br u hdu] at hcardH; exact Or.inl (by omega)
      · obtain ⟨_, _, hcardH⟩ := uniCentBr_side hH hm_ge3 hd.symm hH1 hWm hdu' hw1
        rw [← hσ_br u hdu] at hcardH; exact Or.inr (by omega)
    have hH_ex2 : H.degree d1 = 2 ∨ H.degree d2 = 2 := by
      obtain ⟨u, hu1, hdu⟩ := exists_leaf_in_sideSet hG hc.symm
      obtain ⟨_, _, hcardG⟩ := uniCentBr_side hG hm_ge3 hc.symm hG1 hVm hdu hu1
      have hdu' : H.degree (σ u) = 1 := (degree_eq_of_deck hV σ cards u).symm.trans hdu
      rcases mem_union.mp (sideSet_union hH hd ▸ mem_univ (σ u)) with hw2 | hw1
      · obtain ⟨_, _, hcardH⟩ := uniCentBr_side hH hm_ge3 hd hH2 hWm hdu' hw2
        rw [← hσ_br u hdu] at hcardH; exact Or.inl (by omega)
      · obtain ⟨_, _, hcardH⟩ := uniCentBr_side hH hm_ge3 hd.symm hH1 hWm hdu' hw1
        rw [← hσ_br u hdu] at hcardH; exact Or.inr (by omega)
    rcases hH_ex3 with h3 | h3 <;> rcases hH_ex2 with h2 | h2
    · omega
    · exact bicentroidal_asym hV hG hH σ cards hm_ge3 hc hd hG1 rfl hH1 hH2 hVm hWm hG1_3 hG2_2 h3 h2
    · exact bicentroidal_asym hV hG hH σ cards hm_ge3 hc hd.symm hG1 rfl hH2 hH1 hVm hWm hG1_3 hG2_2 h3 h2
    · omega
  · omega
  · exact bicentroidal_deg2 hV hG hH σ cards hm_ge3 hc hd hG1 rfl hH1 hH2 hVm hWm (by omega) (by omega) hnotpath

private lemma bicentroidal {V W : Type*} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (σ : V ≃ W)
    (cards : ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (c1 c2 : V) (hc : G.Adj c1 c2) (hhalf : 2 * (sideSet G c1 c2).card = Fintype.card V)
    (hnotpath : ∃ v : V, 3 ≤ G.degree v) :
    Nonempty (G ≃g H) := by
  by_cases h1 : G.degree c2 ≤ G.degree c1
  · exact bicentroidal_core hV hG hH σ cards c1 c2 hc hhalf hnotpath h1
  · have hadd := sideSet_card_add hG hc
    exact bicentroidal_core hV hG hH σ cards c2 c1 hc.symm (by omega) hnotpath (by omega)

end

end OMA_KellyTree

open Classical in
theorem OMA.solution :
    type_of% @ReconstructionConjecture.reconstruction_conjecture.variants.tree := by
  intro V W _ _ hV G H hc ha h
  have hG : G.IsTree := ⟨hc, ha⟩
  obtain ⟨σ, cards⟩ := h
  have hH : H.IsTree := OMA_KellyTree.isTree_of_deck hV hG σ cards
  have hVW : Fintype.card V = Fintype.card W := Fintype.card_congr σ
  by_cases hpath : ∀ v : V, G.degree v ≤ 2
  · have hpathH : ∀ w : W, H.degree w ≤ 2 := fun w => by
      have := OMA_KellyTree.degree_eq_of_deck hV σ cards (σ.symm w)
      rw [σ.apply_symm_apply] at this; rw [← this]; exact hpath (σ.symm w)
    exact OMA_KellyTree.path_of_max_deg_two (by omega) hVW hG hH hpath hpathH
  · push Not at hpath
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨c, hc_cent⟩ := OMA_KellyTree.exists_centroid hG
    by_cases hbi : ∃ w1 ∈ G.neighborFinset c, 2 * (OMA_KellyTree.sideSet G c w1).card = Fintype.card V
    · obtain ⟨w1, hw1, hhalf⟩ := hbi
      exact OMA_KellyTree.bicentroidal hV hG hH σ cards c w1 (OMA_KellyTree.mem_nb hw1) hhalf hpath
    · by_cases hhalf : ∃ w1 ∈ G.neighborFinset c, 2 * (OMA_KellyTree.sideSet G c w1).card = Fintype.card V - 1
      · obtain ⟨w1, hw1, hh⟩ := hhalf
        by_cases hd3 : 3 ≤ G.degree c
        · exact OMA_KellyTree.asymmetric_half hV hG hH σ cards c w1 hw1 hh hd3
        · have hd2 : G.degree c = 2 := by
            have hsum := OMA_KellyTree.sum_sideSet_cards hG c
            by_contra hne
            have hpos : 0 < G.degree c := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w1, hw1⟩
            have hd1 : G.degree c = 1 := by omega
            have hnb : G.neighborFinset c = {w1} := by
              have hcard : (G.neighborFinset c).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hd1
              exact (Finset.eq_singleton_iff_unique_mem.mpr ⟨hw1, fun x hx => Finset.card_le_one.mp hcard.le x hx w1 hw1⟩)
            rw [hnb, Finset.sum_singleton] at hsum; omega
          exact OMA_KellyTree.symmetric_half hV hG hH σ cards c w1 hw1 hh hd2 hpath
      · refine OMA_KellyTree.strict_unicentroidal hV hG hH σ cards c fun w hw => ?_
        have h1 := hc_cent w hw
        have h2 : 2 * (OMA_KellyTree.sideSet G c w).card ≠ Fintype.card V := fun heq => hbi ⟨w, hw, heq⟩
        have h3 : 2 * (OMA_KellyTree.sideSet G c w).card ≠ Fintype.card V - 1 := fun heq => hhalf ⟨w, hw, heq⟩
        omega
