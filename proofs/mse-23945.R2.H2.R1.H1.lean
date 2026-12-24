import OMAReductions.R_mse_23945_R2_H2_R1

open OMA.S_mse_23945 (SameDeck)

private def dirEdgeCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)).card

private def delDirEdgeCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v)).card

private lemma dirEdgeCard_eq_sum_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    dirEdgeCard G = ∑ v : V, G.degree v := by
  classical
  unfold dirEdgeCard
  rw [Finset.card_eq_sum_ones]
  have h : (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2) =
      (Finset.univ : Finset V).biUnion (fun v => (G.neighborFinset v).image (fun w => (v, w))) := by
    ext ⟨v, w⟩
    simp [SimpleGraph.mem_neighborFinset]
  rw [h, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_image (by intro a _ b _ hab; exact congrArg Prod.snd hab)]
    simp [SimpleGraph.card_neighborFinset_eq_degree]
  · intro u _ v _ huv
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨w1, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨w2, _, hEq⟩ := Finset.mem_image.mp hp2
    exact huv (congrArg Prod.fst hEq).symm

private lemma dirEdgeCard_sub_del {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dirEdgeCard G = delDirEdgeCard G v + 2 * G.degree v := by
  classical
  let all := (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)
  let keep := all.filter (fun p => p.1 ≠ v ∧ p.2 ≠ v)
  let hit := all.filter (fun p => ¬ (p.1 ≠ v ∧ p.2 ≠ v))
  have hsplit : all.card = keep.card + hit.card :=
    (Finset.card_filter_add_card_filter_not (s := all) (p := fun p => p.1 ≠ v ∧ p.2 ≠ v)).symm
  have hkeep : keep.card = delDirEdgeCard G v := by
    unfold delDirEdgeCard
    congr 1
    ext p
    simp [keep, all]
  let left := (G.neighborFinset v).image (fun w => (v, w))
  let right := (G.neighborFinset v).image (fun w => (w, v))
  have hhit_eq : hit = left ∪ right := by
    ext ⟨a, b⟩
    simp only [hit, all, left, right, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hab, hnot⟩
      by_cases ha : a = v
      · subst ha; exact Or.inl ⟨b, hab, rfl⟩
      · have hb : b = v := by tauto
        subst hb; exact Or.inr ⟨a, hab.symm, rfl⟩
    · rintro (⟨w, hw, hEq⟩ | ⟨w, hw, hEq⟩)
      · cases hEq; exact ⟨hw, by simp⟩
      · cases hEq; exact ⟨hw.symm, by simp⟩
  have hdisj : Disjoint left right := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨w2, hw2, hEq⟩ := Finset.mem_image.mp hp2
    have hvw : w1 = v := (congrArg Prod.snd hEq).symm
    exact G.loopless.irrefl v (hvw ▸ (SimpleGraph.mem_neighborFinset G v w1).mp hw1)
  have hleft : left.card = G.degree v := by
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hright : right.card = G.degree v := by
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hhit : hit.card = 2 * G.degree v := by
    rw [hhit_eq, Finset.card_union_of_disjoint hdisj, hleft, hright]
    ring
  change all.card = delDirEdgeCard G v + 2 * G.degree v
  omega

private lemma delDirEdgeCard_iso {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {v w : V} (φ : G.induce {u : V | u ≠ v} ≃g H.induce {u : V | u ≠ w}) :
    delDirEdgeCard G v = delDirEdgeCard H w := by
  classical
  unfold delDirEdgeCard
  refine Finset.card_bij
    (fun p hp => ((φ ⟨p.1, (Finset.mem_filter.mp hp).2.2.1⟩).val,
                  (φ ⟨p.2, (Finset.mem_filter.mp hp).2.2.2⟩).val)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨?_, (φ ⟨p.1, hp.2.1⟩).property, (φ ⟨p.2, hp.2.2⟩).property⟩
    exact φ.map_rel_iff.mpr hp.1
  · intro p1 hp1 p2 hp2 hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    have hp1' := (Finset.mem_filter.mp hp1).2
    have hp2' := (Finset.mem_filter.mp hp2).2
    have e1 : (⟨p1.1, hp1'.2.1⟩ : {u : V | u ≠ v}) = ⟨p2.1, hp2'.2.1⟩ :=
      φ.injective (Subtype.ext h1)
    have e2 : (⟨p1.2, hp1'.2.2⟩ : {u : V | u ≠ v}) = ⟨p2.2, hp2'.2.2⟩ :=
      φ.injective (Subtype.ext h2)
    exact Prod.ext (congrArg Subtype.val e1) (congrArg Subtype.val e2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    let a := φ.symm ⟨q.1, hq.2.1⟩
    let b := φ.symm ⟨q.2, hq.2.2⟩
    refine ⟨(a.val, b.val), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨φ.symm.map_rel_iff.mpr hq.1, a.property, b.property⟩
    · exact Prod.ext (congrArg Subtype.val (φ.apply_symm_apply ⟨q.1, hq.2.1⟩))
        (congrArg Subtype.val (φ.apply_symm_apply ⟨q.2, hq.2.2⟩))

private lemma degree_eq_of_sameDeck_card_four {V : Type} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 4)
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hD : SameDeck G H) :
    ∃ σ : V ≃ V, ∀ v : V, G.degree v = H.degree (σ v) := by
  classical
  obtain ⟨σ, hσ⟩ := hD
  have hdel : ∀ v : V, delDirEdgeCard G v = delDirEdgeCard H (σ v) := by
    intro v
    obtain ⟨φ⟩ := hσ v
    exact delDirEdgeCard_iso φ
  have hsumG : ∑ v : V, delDirEdgeCard G v = 2 * dirEdgeCard G := by
    have heq : ∀ v : V, delDirEdgeCard G v + 2 * G.degree v = dirEdgeCard G :=
      fun v => (dirEdgeCard_sub_del G v).symm
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun v _ => heq v)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← dirEdgeCard_eq_sum_deg,
      Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hs
    omega
  have hsumH : ∑ v : V, delDirEdgeCard H v = 2 * dirEdgeCard H := by
    have heq : ∀ v : V, delDirEdgeCard H v + 2 * H.degree v = dirEdgeCard H :=
      fun v => (dirEdgeCard_sub_del H v).symm
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun v _ => heq v)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← dirEdgeCard_eq_sum_deg,
      Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hs
    omega
  have hsumEq : ∑ v : V, delDirEdgeCard G v = ∑ v : V, delDirEdgeCard H v := by
    calc ∑ v : V, delDirEdgeCard G v
        = ∑ v : V, delDirEdgeCard H (σ v) := Finset.sum_congr rfl (fun v _ => hdel v)
      _ = ∑ v : V, delDirEdgeCard H v := Equiv.sum_comp σ (fun w => delDirEdgeCard H w)
  have hedge : dirEdgeCard G = dirEdgeCard H := by omega
  refine ⟨σ, fun v => ?_⟩
  have h1 := dirEdgeCard_sub_del G v
  have h2 := dirEdgeCard_sub_del H (σ v)
  have h3 := hdel v
  omega

private def P4 : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  symm := ⟨fun _ _ h => by rcases h with h | h; exact Or.inr h; exact Or.inl h⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> omega⟩

private lemma adj_of_deg_seq_P4 {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj]
    (h1 : ∀ v : Fin 4, G.degree v = 1 ∨ G.degree v = 2)
    (hc1 : (Finset.univ.filter (fun v : Fin 4 => G.degree v = 1)).card = 2)
    (hc2 : (Finset.univ.filter (fun v : Fin 4 => G.degree v = 2)).card = 2) :
    Nonempty (G ≃g P4) := by
  classical
  have hcard1 : (Finset.univ.filter (fun v : Fin 4 => G.degree v = 1)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hcard1
  have hda : G.degree a = 1 := (Finset.mem_filter.mp ha).2
  have hna : (G.neighborFinset a).card = 1 := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hna
  have hab : G.Adj a b := (SimpleGraph.mem_neighborFinset G a b).mp (by simp [hb_eq])
  have hne_ab : a ≠ b := G.ne_of_adj hab
  -- Case split on whether deg b = 1 (impossible since then deg sum forces other two vertices to form K2, contradiction!)
  have hdb2 : G.degree b = 2 := by
    rcases h1 b with hdb1 | hdb2
    · exfalso
      have hnb : (G.neighborFinset b).card = 1 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
      have ha_mem_b : a ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset G b a).mpr hab.symm
      have hnb_eq : G.neighborFinset b = {a} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨ha_mem_b, fun x hx =>
          Finset.card_le_one.mp hnb.le x hx a ha_mem_b⟩
      have hrem : (Finset.univ.filter (fun v : Fin 4 => G.degree v = 2)).card = 2 := hc2
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun v : Fin 4 => G.degree v = 2)).card by omega)
      have hdc : G.degree c = 2 := (Finset.mem_filter.mp hc).2
      have hca : c ≠ a := fun h => by subst h; omega
      have hcb : c ≠ b := fun h => by subst h; omega
      have hsub : G.neighborFinset c ⊆ (Finset.univ.erase a).erase b := by
        intro x hx
        have hcx : G.Adj c x := (SimpleGraph.mem_neighborFinset G c x).mp hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        · intro hxb
          rw [hxb] at hcx
          have : c ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset G b c).mpr hcx.symm
          rw [hnb_eq, Finset.mem_singleton] at this; exact hca this
        · intro hxa
          rw [hxa] at hcx
          have : c ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a c).mpr hcx.symm
          rw [hb_eq, Finset.mem_singleton] at this; exact hcb this
      have hsub2 : G.neighborFinset c ⊆ ((Finset.univ.erase a).erase b).erase c := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G c x).mp hx)).symm, hsub hx⟩
      have hcard_le := Finset.card_le_card hsub2
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdc,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ _⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ab.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard_le
      omega
    · exact hdb2
  have hnb_card : ((G.neighborFinset b).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G b a).mpr hab.symm),
      SimpleGraph.card_neighborFinset_eq_degree, hdb2]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hnb_card
  have hc_mem : c ∈ (G.neighborFinset b).erase a := by simp [hc_eq]
  have hca : c ≠ a := (Finset.mem_erase.mp hc_mem).1
  have hbc : G.Adj b c := (SimpleGraph.mem_neighborFinset G b c).mp (Finset.mem_erase.mp hc_mem).2
  have hcb : c ≠ b := (G.ne_of_adj hbc).symm
  -- The remaining vertex d is distinct from a, b, c
  have hrem_card : (((Finset.univ.erase a).erase b).erase c).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ab.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hd_mem : d ∈ ((Finset.univ.erase a).erase b).erase c := by simp [hd_eq]
  have hdc_ne : d ≠ c := (Finset.mem_erase.mp hd_mem).1
  have hdb_ne : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_mem).2).1
  have hda_ne : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd_mem).2).2).1
  -- Exhaustion: every vertex is a, b, c, or d
  have hcover : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x
    by_cases hxa : x = a; exact Or.inl hxa
    by_cases hxb : x = b; exact Or.inr (Or.inl hxb)
    by_cases hxc : x = c; exact Or.inr (Or.inr (Or.inl hxc))
    have hx : x ∈ ((Finset.univ.erase a).erase b).erase c :=
      Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ _⟩⟩⟩
    rw [hd_eq, Finset.mem_singleton] at hx
    exact Or.inr (Or.inr (Or.inr hx))
  -- Non-edges: ¬ adj a c, ¬ adj a d, ¬ adj b d
  have hnac : ¬ G.Adj a c := fun h => by
    have : c ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a c).mpr h
    rw [hb_eq, Finset.mem_singleton] at this; exact hcb this
  have hnad : ¬ G.Adj a d := fun h => by
    have : d ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a d).mpr h
    rw [hb_eq, Finset.mem_singleton] at this; exact hdb_ne this
  have hnbd : ¬ G.Adj b d := fun h => by
    have : d ∈ (G.neighborFinset b).erase a :=
      Finset.mem_erase.mpr ⟨hda_ne, (SimpleGraph.mem_neighborFinset G b d).mpr h⟩
    rw [hc_eq, Finset.mem_singleton] at this; exact hdc_ne this
  -- Vertex d has degree >= 1 and no edges to a or b, so it must be adjacent to c
  have hcd : G.Adj c d := by
    by_contra hncd
    have hsub : G.neighborFinset d ⊆ ∅ := by
      intro x hx
      have hdx : G.Adj d x := (SimpleGraph.mem_neighborFinset G d x).mp hx
      rcases hcover x with hxa | hxb | hxc | hxd
      · rw [hxa] at hdx; exact (hnad hdx.symm).elim
      · rw [hxb] at hdx; exact (hnbd hdx.symm).elim
      · rw [hxc] at hdx; exact (hncd hdx.symm).elim
      · rw [hxd] at hdx; exact (G.loopless.irrefl d hdx).elim
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_empty] at hle
    rcases h1 d with hd | hd <;> omega
  -- Explicit bijection Fin 4 ≃ Fin 4 sending 0→a, 1→b, 2→c, 3→d
  let f : Fin 4 → Fin 4 := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f, hne_ab, hne_ab.symm, hca, hca.symm, hcb, hcb.symm,
      hda_ne, hda_ne.symm, hdb_ne, hdb_ne.symm, hdc_ne, hdc_ne.symm] at hij ⊢
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective f ⟨hfinj, (Finite.injective_iff_surjective).mp hfinj⟩
  refine ⟨({ toEquiv := e, map_rel_iff' := ?_ } : P4 ≃g G).symm⟩
  intro i j
  change G.Adj (f i) (f j) ↔ P4.Adj i j
  have hnca : ¬ G.Adj c a := fun h => hnac h.symm
  have hnda : ¬ G.Adj d a := fun h => hnad h.symm
  have hndb : ¬ G.Adj d b := fun h => hnbd h.symm
  fin_cases i <;> fin_cases j <;>
    simp [f, P4, hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm,
      hnac, hnca, hnad, hnda, hnbd, hndb]

private lemma exists_adj_of_walk_ne {V : Type*} {K : SimpleGraph V} {x y : V}
    (p : K.Walk x y) (hxy : x ≠ y) : ∃ u : V, K.Adj x u := by
  cases p with
  | nil => exact (hxy rfl).elim
  | @cons _ u _ hxu _ => exact ⟨u, hxu⟩

private lemma deg_pos_of_connected {K : SimpleGraph (Fin 4)} [DecidableRel K.Adj]
    (hK : K.Connected) (v : Fin 4) : 1 ≤ K.degree v := by
  have hne : v ≠ v + 1 := by fin_cases v <;> decide
  obtain ⟨p⟩ := hK.preconnected v (v + 1)
  obtain ⟨u, hvu⟩ := exists_adj_of_walk_ne p hne
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset K v u).mpr hvu⟩

private lemma deg_seq_of_both_connected {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj]
    (hG : G.Connected) (hGc : Gᶜ.Connected) :
    (∀ v : Fin 4, G.degree v = 1 ∨ G.degree v = 2) ∧
    (Finset.univ.filter (fun v : Fin 4 => G.degree v = 1)).card = 2 ∧
    (Finset.univ.filter (fun v : Fin 4 => G.degree v = 2)).card = 2 := by
  classical
  have hpos : ∀ v : Fin 4, 1 ≤ G.degree v := deg_pos_of_connected hG
  have hpos_c : ∀ v : Fin 4, 1 ≤ Gᶜ.degree v := deg_pos_of_connected hGc
  have hpair : ∀ v : Fin 4, G.degree v + Gᶜ.degree v = 3 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      exact ((SimpleGraph.compl_adj _ _ _).mp ((SimpleGraph.mem_neighborFinset Gᶜ v u).mp hu2)).2
        ((SimpleGraph.mem_neighborFinset G v u).mp hu1)
    have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
      ext u
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj,
        Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro (h | ⟨h, _⟩); exact (G.ne_of_adj h).symm; exact h.symm
      · intro h; by_cases ha : G.Adj v u; exact Or.inl ha; exact Or.inr ⟨h.symm, ha⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h1 : ∀ v : Fin 4, G.degree v = 1 ∨ G.degree v = 2 := fun v => by
    have := hpos v; have := hpos_c v; have := hpair v; omega
  have hsum_deg_ge : ∀ (K : SimpleGraph (Fin 4)) [DecidableRel K.Adj],
      K.Connected → 6 ≤ ∑ v : Fin 4, K.degree v := by
    intro K _ hK
    have hdeg_pos : ∀ v : Fin 4, 1 ≤ K.degree v := deg_pos_of_connected hK
    -- Either some vertex has degree ≥ 3 (sum ≥ 3+1+1+1 = 6), or two vertices have degree 2 (sum ≥ 2+2+1+1 = 6),
    -- since 1 vertex of degree 2 and 3 of degree 1 has odd sum 5, impossible!
    have heven : Even (∑ v : Fin 4, K.degree v) := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
      exact even_two_mul _
    by_contra hlt
    have hsum_le : ∑ v : Fin 4, K.degree v = 4 := by
      have : 4 ≤ ∑ v : Fin 4, K.degree v := by
        calc 4 = ∑ _v : Fin 4, 1 := by simp
          _ ≤ ∑ v : Fin 4, K.degree v := Finset.sum_le_sum (fun v _ => hdeg_pos v)
      obtain ⟨m, hm⟩ := heven
      omega
    have hall1 : ∀ v : Fin 4, K.degree v = 1 := by
      intro v
      by_contra hne
      have hv2 : 2 ≤ K.degree v := by have := hdeg_pos v; omega
      have : 5 ≤ ∑ w : Fin 4, K.degree w := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
        have hr : 3 ≤ ∑ w ∈ Finset.univ.erase v, K.degree w := by
          calc 3 = ∑ _w ∈ Finset.univ.erase v, 1 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                simp
            _ ≤ ∑ w ∈ Finset.univ.erase v, K.degree w := Finset.sum_le_sum (fun w _ => hdeg_pos w)
        omega
      omega
    -- Connected graph on 4 vertices cannot be 1-regular: neighbor of 0 has only 0 as neighbor
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (K.neighborFinset 0).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hall1 0]; decide)
    have h0b : K.Adj 0 b := (SimpleGraph.mem_neighborFinset K 0 b).mp hb
    have hne0b : (0 : Fin 4) ≠ b := K.ne_of_adj h0b
    have h2 : (Finset.univ.erase (0 : Fin 4)).erase b |>.Nonempty :=
      Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne0b.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; decide)
    obtain ⟨c, hc⟩ := h2
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    obtain ⟨p⟩ := hK.preconnected 0 c
    have hreach : ∀ {x y : Fin 4}, K.Walk x y → (x = 0 ∨ x = b) → (y = 0 ∨ y = b) := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons x u y hxu _ ih =>
        intro hx
        apply ih
        rcases hx with hx0 | hxb
        · rw [hx0] at hxu
          right
          have hn : (K.neighborFinset 0).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hall1 0]
          exact Finset.card_le_one.mp hn.le u ((SimpleGraph.mem_neighborFinset K 0 u).mpr hxu) b hb
        · rw [hxb] at hxu
          left
          have hn : (K.neighborFinset b).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hall1 b]
          exact Finset.card_le_one.mp hn.le u
            ((SimpleGraph.mem_neighborFinset K b u).mpr hxu) 0
            ((SimpleGraph.mem_neighborFinset K b 0).mpr h0b.symm)
    rcases hreach p (Or.inl rfl) with h | h
    · exact hc0 h
    · exact hcb h
  have hsumG_ge : 6 ≤ ∑ v : Fin 4, G.degree v := hsum_deg_ge G hG
  have hsumGc_ge : 6 ≤ ∑ v : Fin 4, Gᶜ.degree v := hsum_deg_ge Gᶜ hGc
  have hsum_tot : ∑ v : Fin 4, G.degree v + ∑ v : Fin 4, Gᶜ.degree v = 12 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hpair]
    simp
  have hsumG : ∑ v : Fin 4, G.degree v = 6 := by omega
  let s1 := Finset.univ.filter (fun v : Fin 4 => G.degree v = 1)
  let s2 := Finset.univ.filter (fun v : Fin 4 => G.degree v = 2)
  have hunion : s1 ∪ s2 = Finset.univ := by ext v; simp [s1, s2, h1 v]
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have := (Finset.mem_filter.mp hv1).2; have := (Finset.mem_filter.mp hv2).2; omega
  have hcards : s1.card + s2.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hws : s1.card + 2 * s2.card = 6 := by
    rw [← hsumG, ← hunion, Finset.sum_union hdisj]
    have t1 : ∑ v ∈ s1, G.degree v = s1.card := by
      calc _ = ∑ _v ∈ s1, 1 := Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
        _ = s1.card := by simp
    have t2 : ∑ v ∈ s2, G.degree v = 2 * s2.card := by
      calc _ = ∑ _v ∈ s2, 2 := Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
        _ = 2 * s2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hs1 : s1.card = 2 := by omega
  have hs2 : s2.card = 2 := by omega
  exact ⟨h1, hs1, hs2⟩

theorem OMA.solution : OMA.R_mse_23945_R2_H2_R1.H1 := by
  classical
  intro V _ hV G H _ _ hD hG hGc _
  let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq hV
  let G' : SimpleGraph (Fin 4) := G.map e.toEmbedding
  let H' : SimpleGraph (Fin 4) := H.map e.toEmbedding
  let eG : G ≃g G' := {
    toEquiv := e
    map_rel_iff' := fun {a b} => by
      constructor
      · rintro ⟨_, u, v, huv, hu, hv⟩
        rwa [← e.injective hu, ← e.injective hv]
      · intro h
        exact ⟨e.injective.ne (G.ne_of_adj h), a, b, h, rfl, rfl⟩ }
  let eH : H ≃g H' := {
    toEquiv := e
    map_rel_iff' := fun {a b} => by
      constructor
      · rintro ⟨_, u, v, huv, hu, hv⟩
        rwa [← e.injective hu, ← e.injective hv]
      · intro h
        exact ⟨e.injective.ne (H.ne_of_adj h), a, b, h, rfl, rfl⟩ }
  have hG'c : G'.Connected := eG.connected_iff.mp hG
  have hG'cc : G'ᶜ.Connected := by
    have eGc : Gᶜ ≃g G'ᶜ := {
      toEquiv := e
      map_rel_iff' := fun {a b} => by
        show G'ᶜ.Adj (e a) (e b) ↔ Gᶜ.Adj a b
        rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj]
        exact and_congr e.injective.ne_iff (not_congr eG.map_rel_iff) }
    exact eGc.connected_iff.mp hGc
  have hD' : SameDeck G' H' := by
    obtain ⟨σ, hσ⟩ := hD
    refine ⟨(e.symm.trans σ).trans e, fun v => ?_⟩
    obtain ⟨φ⟩ := hσ (e.symm v)
    let g1 : G'.induce {u : Fin 4 | u ≠ v} ≃g G.induce {u : V | u ≠ e.symm v} := {
      toEquiv := {
        toFun := fun x => ⟨e.symm x.val, fun h => x.property (by simpa [h] using (e.apply_symm_apply x.val).symm)⟩
        invFun := fun x => ⟨e x.val, fun h => x.property (by simpa [h] using (e.symm_apply_apply x.val).symm)⟩
        left_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
        right_inv := fun x => Subtype.ext (e.symm_apply_apply x.val) }
      map_rel_iff' := fun {a b} => by
        show G.Adj (e.symm a.val) (e.symm b.val) ↔ G'.Adj a.val b.val
        exact eG.symm.map_rel_iff }
    let g2 : H.induce {u : V | u ≠ σ (e.symm v)} ≃g H'.induce {u : Fin 4 | u ≠ e (σ (e.symm v))} := {
      toEquiv := {
        toFun := fun x => ⟨e x.val, fun h => x.property (e.injective h)⟩
        invFun := fun x => ⟨e.symm x.val, fun h => x.property (by simpa [h] using (e.apply_symm_apply x.val).symm)⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
        right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val) }
      map_rel_iff' := fun {a b} => by
        show H'.Adj (e a.val) (e b.val) ↔ H.Adj a.val b.val
        exact eH.map_rel_iff }
    exact ⟨(g1.trans φ).trans g2⟩
  obtain ⟨h1G, hc1G, hc2G⟩ := deg_seq_of_both_connected hG'c hG'cc
  obtain ⟨σ, hdeg⟩ := degree_eq_of_sameDeck_card_four (Fintype.card_fin 4) hD'
  have h1H : ∀ w : Fin 4, H'.degree w = 1 ∨ H'.degree w = 2 := fun w => by
    have := hdeg (σ.symm w)
    rw [σ.apply_symm_apply] at this
    exact this ▸ h1G (σ.symm w)
  have hc1H : (Finset.univ.filter (fun w : Fin 4 => H'.degree w = 1)).card = 2 := by
    have heq : (Finset.univ.filter (fun v : Fin 4 => G'.degree v = 1)).image σ =
        Finset.univ.filter (fun w : Fin 4 => H'.degree w = 1) := by
      ext w
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact (hdeg v).symm.trans hv
      · intro hw; exact ⟨σ.symm w, by rw [hdeg, σ.apply_symm_apply]; exact hw, σ.apply_symm_apply w⟩
    rw [← heq, Finset.card_image_of_injective _ σ.injective, hc1G]
  have hc2H : (Finset.univ.filter (fun w : Fin 4 => H'.degree w = 2)).card = 2 := by
    have heq : (Finset.univ.filter (fun v : Fin 4 => G'.degree v = 2)).image σ =
        Finset.univ.filter (fun w : Fin 4 => H'.degree w = 2) := by
      ext w
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact (hdeg v).symm.trans hv
      · intro hw; exact ⟨σ.symm w, by rw [hdeg, σ.apply_symm_apply]; exact hw, σ.apply_symm_apply w⟩
    rw [← heq, Finset.card_image_of_injective _ σ.injective, hc2G]
  obtain ⟨isoG⟩ := adj_of_deg_seq_P4 h1G hc1G hc2G
  obtain ⟨isoH⟩ := adj_of_deg_seq_P4 h1H hc1H hc2H
  exact ⟨((eG.trans isoG).trans isoH.symm).trans eH.symm⟩
